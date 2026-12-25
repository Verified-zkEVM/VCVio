/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.Rewinding.FixedTape
public import VCVio.CryptoFoundations.Rewinding.Instances
public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
import VCVio.CryptoFoundations.Rewinding.Finder
import VCVio.CryptoFoundations.Rewinding.Laws
import VCVio.OracleComp.QueryTracking.RandomOracle.FiniteSupport
import VCVio.OracleComp.SimSemantics.StateT.Basic

/-!
# Frozen private tape and lazy random oracle, against complete tables

`Rewinding.TapeOracle.policy D R` is the reset policy of a run with a private tape
(`Rewinding.fixedTape`) and a lazy random oracle with domain `D` and range `R`
(`Rewinding.ResetPolicy.ofRandomOracle`), both frozen across reruns.

A run whose tape queries and oracle keys stay inside finite sets has, against this policy, the law
of a run against uniform complete tables on those sets that extend the current caches
(`Rewinding.TapeOracle.run_eager`). Every program over a finite answer space has such sets
(`Rewinding.TapeOracle.exists_box_keys`). `Rewinding.TapeOracle.evalOn` evaluates a run against
complete tables; `tapeTable` and `roTable` build them from the caches. Caching or overwriting one
oracle answer then updates the complete table at that key (`roTable_cacheQuery`), so a rerun after
reprogramming one key (`Rewinding.TapeOracle.reprogram`) is a run against the updated table.

An event of one run under the honest semantics has the probability of the same event of a run
against uniform tables (`Rewinding.TapeOracle.prEvent_run_eq_tables`). `queriedKeys` lists the
oracle keys a run against complete tables queries, read off the log of `QueryImpl.withLogging`.
The run depends only on the table entries at those keys
(`Rewinding.TapeOracle.evalOn_congr_queriedKeys`, `Rewinding.TapeOracle.evalOn_roTable_congr`),
and there are at most as many as the program's oracle queries
(`Rewinding.TapeOracle.length_queriedKeys_le`).

`Rewinding/Eager.lean` draws the outputs of all reruns of a frozen policy over a finite set of run
inputs. This file instead draws the tape and oracle tables of a single run, which is what an
overwritten answer changes.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Rewinding.TapeOracle

variable {D R : Type}

/-- Reruns freeze the private tape and the lazy random oracle with domain `D` and range `R`. -/
@[expose] def policy (D R : Type) [DecidableEq D] [SampleableType R] :=
  ResetPolicy.product fixedTape (ResetPolicy.ofRandomOracle (spec := D →ₒ R))

/-- Answer uniform queries from a complete private tape at the run's cursor, and hash queries from
a complete table. -/
@[expose] def tableImpl (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R) :
    QueryImpl (unifSpec + (D →ₒ R)) (StateT FixedTape.Cursor Id) :=
  (⟨fun q => StateT.mk fun c => pure (Tf (q, c q), FixedTape.advance c q)⟩ :
      QueryImpl unifSpec (StateT FixedTape.Cursor Id)) +
    (⟨fun t => pure (Gf t)⟩ : QueryImpl (D →ₒ R) (StateT FixedTape.Cursor Id))

/-- The output of a run against a complete tape and table, from a cursor. -/
@[expose] def evalOn (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R) {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) (c : FixedTape.Cursor) : α :=
  (simulateQ (tableImpl Tf Gf) oa).run' c

/-- A run against complete tables of a pure program returns its value. -/
theorem evalOn_pure (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R)
    {α : Type} (a : α) (c : FixedTape.Cursor) : evalOn Tf Gf (pure a) c = a := rfl

/-- A uniform query of size `q` reads the complete tape at the cursor's position for `q`, and
advances the cursor. -/
theorem tableImpl_inl_bind_run' (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R)
    {α : Type} (q : ℕ)
    (f : (unifSpec + (D →ₒ R)).Range (.inl q) → StateT FixedTape.Cursor Id α)
    (c : FixedTape.Cursor) :
    (tableImpl Tf Gf (.inl q) >>= f).run' c = (f (Tf (q, c q))).run' (FixedTape.advance c q) :=
  rfl

/-- An oracle query reads the complete table and leaves the cursor unchanged. -/
theorem tableImpl_inr_bind_run' (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R)
    {α : Type} (x : D)
    (f : (unifSpec + (D →ₒ R)).Range (.inr x) → StateT FixedTape.Cursor Id α)
    (c : FixedTape.Cursor) :
    (tableImpl Tf Gf (.inr x) >>= f).run' c = (f (Gf x)).run' c :=
  rfl

/-- Tape positions `(q, i)` with query size `q ≤ B` and index `i < B`. -/
@[expose] def boxKeys (B : ℕ) : Finset (ℕ × ℕ) := Finset.range (B + 1) ×ˢ Finset.range B

/-- Uniform eager tapes on the box. Instance search does not find a sampler for this dependent
function type. The instance is the definition `SampleableType.piOfFintype`, scoped to
`Rewinding.TapeOracle` (`open Rewinding.TapeOracle` brings it in) so that it never competes with
executable samplers. -/
noncomputable scoped instance (B : ℕ) : SampleableType ((p : boxKeys B) → Fin (p.val.1 + 1)) :=
  SampleableType.piOfFintype _

/-- Extend a tape on the box to every tape position. -/
@[expose] def boxTape (B : ℕ) (T : (p : boxKeys B) → Fin (p.val.1 + 1)) (p : ℕ × ℕ) :
    Fin (p.1 + 1) :=
  if h : p ∈ boxKeys B then T ⟨p, h⟩ else 0

private theorem boxTape_update (B : ℕ) (T : (p : boxKeys B) → Fin (p.val.1 + 1)) {p : ℕ × ℕ}
    (hp : p ∈ boxKeys B) (u : Fin (p.1 + 1)) :
    boxTape B (Function.update T ⟨p, hp⟩ u) = Function.update (boxTape B T) p u := by
  funext p'
  by_cases hp' : p' = p
  · subst hp'
    simp [boxTape, hp]
  · simp only [boxTape, Function.update_of_ne hp']
    split
    · next h' => rw [Function.update_of_ne (fun h => hp' (congrArg Subtype.val h))]
    · rfl

/-- Complete a private-tape cache with an eager tape on the box. -/
@[expose] def tapeTable (B : ℕ) (wt : FixedTape.tapeSpec.QueryCache)
    (T : (p : boxKeys B) → Fin (p.val.1 + 1)) (p : ℕ × ℕ) : Fin (p.1 + 1) :=
  completeTable wt (boxTape B T) p

private theorem tapeTable_of_some (B : ℕ) {wt : FixedTape.tapeSpec.QueryCache} {p : ℕ × ℕ}
    {u : Fin (p.1 + 1)} (h : wt p = some u) (T : (p : boxKeys B) → Fin (p.val.1 + 1)) :
    tapeTable B wt T p = u := by
  simp [tapeTable, completeTable, h]

private theorem tapeTable_cacheQuery (B : ℕ) {wt : FixedTape.tapeSpec.QueryCache} {p : ℕ × ℕ}
    (h : wt p = none) (hp : p ∈ boxKeys B) (u : Fin (p.1 + 1))
    (T : (p : boxKeys B) → Fin (p.val.1 + 1)) :
    tapeTable B (wt.cacheQuery p u) T = tapeTable B wt (Function.update T ⟨p, hp⟩ u) := by
  change completeTable (wt.cacheQuery p u) (boxTape B T) =
    completeTable wt (boxTape B (Function.update T ⟨p, hp⟩ u))
  rw [completeTable_cacheQuery, completeTable_update_of_none _ _ h, boxTape_update B T hp]

private theorem advance_add_le {B n : ℕ} {c : FixedTape.Cursor} (hc : ∀ q, c q + n ≤ B)
    (hn : 0 < n) (q : ℕ) : ∀ q', FixedTape.advance c q q' + (n - 1) ≤ B := by
  intro q'
  by_cases hq : q' = q
  · subst hq
    simp only [FixedTape.advance, Function.update_self]
    have := hc q'
    omega
  · simp only [FixedTape.advance, Function.update_of_ne hq]
    have := hc q'
    omega

/-- A program over a finite answer space has a bound on its number of queries and on the sizes of
its uniform queries. -/
theorem exists_box [Finite R] {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    ∃ B, IsTotalQueryBound oa B ∧ AllQueriesSatisfy oa (Sum.elim (· ≤ B) (fun _ => True)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨0, isTotalQueryBound_pure _ _, allQueriesSatisfy_pure _ _⟩
  | query_bind t k ih =>
      choose B hB using ih
      have : Finite ((unifSpec + (D →ₒ R)).Range t) := by
        rcases t with q | x
        · exact inferInstanceAs (Finite (Fin (q + 1)))
        · exact inferInstanceAs (Finite R)
      obtain ⟨N, hN⟩ := (Set.finite_range B).bddAbove
      have hN' : ∀ u, B u ≤ N := fun u => hN ⟨u, rfl⟩
      refine ⟨N + Sum.elim id (fun _ => 0) t + 1, ?_, ?_⟩
      · rw [isTotalQueryBound_query_bind_iff]
        exact ⟨by omega, fun u => (hB u).1.mono (by have := hN' u; omega)⟩
      · rw [allQueriesSatisfy_query_bind_iff]
        refine ⟨?_, fun u => (hB u).2.mono fun t' ht' => ?_⟩
        · rcases t with q | x
          · change q ≤ N + q + 1
            omega
          · trivial
        · rcases t' with q' | x'
          · have := hN' u
            change q' ≤ _
            exact (show q' ≤ B u from ht').trans (by omega)
          · trivial

/-- A program over a finite answer space has a bound on its queries and on the sizes of its
uniform queries, and a finite set containing every oracle key it can query. -/
theorem exists_box_keys [Finite R] {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    ∃ (B : ℕ) (KR : Finset D), IsTotalQueryBound oa B ∧
      AllQueriesSatisfy oa (Sum.elim (· ≤ B) (· ∈ KR)) := by
  classical
  obtain ⟨B, hB, hB'⟩ := exists_box oa
  refine ⟨B, possibleRandomOracleKeys oa, hB,
    (hB'.and (allQueriesSatisfy_possibleRandomOracleKeys _)).mono fun t ht => ?_⟩
  rcases t with q | x
  · exact ht.1
  · exact ht.2

/-- A run against complete tables returns a possible output of the program. -/
theorem evalOn_mem_support (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R)
    {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) (c : FixedTape.Cursor) :
    evalOn Tf Gf oa c ∈ support oa :=
  support_simulateQ_run'_subset (tableImpl Tf Gf) oa c (by simp [evalOn]; rfl)

/-- The run against complete tables with every query logged (`QueryImpl.withLogging`). -/
private def loggedRun (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R) {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) (c : FixedTape.Cursor) :
    (α × QueryLog (unifSpec + (D →ₒ R))) × FixedTape.Cursor :=
  ((simulateQ (tableImpl Tf Gf).withLogging oa).run).run c

/-- The oracle keys a run against complete tables queries, in order, read off the log of
`QueryImpl.withLogging`. -/
def queriedKeys (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R) {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) (c : FixedTape.Cursor) : List D :=
  (loggedRun Tf Gf oa c).1.2.filterMap fun e => e.1.getRight?

private theorem queriedKeys_pure (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R) {α : Type}
    (a : α) (c : FixedTape.Cursor) : queriedKeys Tf Gf (pure a) c = [] := rfl

private theorem queriedKeys_inl_bind (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R)
    {α : Type} (q : ℕ) (k : Fin (q + 1) → OracleComp (unifSpec + (D →ₒ R)) α)
    (c : FixedTape.Cursor) :
    queriedKeys Tf Gf (liftM ((unifSpec + (D →ₒ R)).query (.inl q)) >>= k) c =
      queriedKeys Tf Gf (k (Tf (q, c q))) (FixedTape.advance c q) := by
  have h : loggedRun Tf Gf (liftM ((unifSpec + (D →ₒ R)).query (.inl q)) >>= k) c =
      (((loggedRun Tf Gf (k (Tf (q, c q))) (FixedTape.advance c q)).1.1,
        ⟨.inl q, Tf (q, c q)⟩ :: (loggedRun Tf Gf (k (Tf (q, c q))) (FixedTape.advance c q)).1.2),
        (loggedRun Tf Gf (k (Tf (q, c q))) (FixedTape.advance c q)).2) := by
    simp [loggedRun, simulateQ_bind, QueryImpl.withLogging_apply, tableImpl]
    rfl
  simp only [queriedKeys, h, List.filterMap_cons, Sum.getRight?_inl]

private theorem queriedKeys_inr_bind (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R)
    {α : Type} (x : D) (k : R → OracleComp (unifSpec + (D →ₒ R)) α) (c : FixedTape.Cursor) :
    queriedKeys Tf Gf (liftM ((unifSpec + (D →ₒ R)).query (.inr x)) >>= k) c =
      x :: queriedKeys Tf Gf (k (Gf x)) c := by
  have h : loggedRun Tf Gf (liftM ((unifSpec + (D →ₒ R)).query (.inr x)) >>= k) c =
      (((loggedRun Tf Gf (k (Gf x)) c).1.1, ⟨.inr x, Gf x⟩ :: (loggedRun Tf Gf (k (Gf x)) c).1.2),
        (loggedRun Tf Gf (k (Gf x)) c).2) := by
    simp [loggedRun, simulateQ_bind, QueryImpl.withLogging_apply, tableImpl]
    rfl
  simp only [queriedKeys, h, List.filterMap_cons, Sum.getRight?_inr]

/-- Runs against tables that agree on the queried keys have the same output. -/
theorem evalOn_congr_queriedKeys (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf Gf' : D → R)
    {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    ∀ c, (∀ t ∈ queriedKeys Tf Gf oa c, Gf' t = Gf t) →
      evalOn Tf Gf' oa c = evalOn Tf Gf oa c := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro c _; rfl
  | query_bind t k ih =>
      intro c h
      simp only [evalOn, simulateQ_bind, simulateQ_spec_query]
      rcases t with q | x
      · rw [queriedKeys_inl_bind] at h
        rw [tableImpl_inl_bind_run', tableImpl_inl_bind_run']
        exact ih _ _ h
      · rw [queriedKeys_inr_bind] at h
        rw [tableImpl_inr_bind_run', tableImpl_inr_bind_run']
        have hx : Gf' x = Gf x := h x List.mem_cons_self
        rw [hx]
        exact ih _ _ fun t ht => h t (List.mem_cons_of_mem _ ht)

/-- The keys a run queries lie in every set containing the program's oracle keys. -/
theorem mem_queriedKeys (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R) {α : Type}
    (KR : Finset D) (oa : OracleComp (unifSpec + (D →ₒ R)) α)
    (h : AllQueriesSatisfy oa (Sum.elim (fun _ => True) (· ∈ KR))) :
    ∀ c, ∀ t ∈ queriedKeys Tf Gf oa c, t ∈ KR := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro c t ht; simp [queriedKeys_pure] at ht
  | query_bind t k ih =>
      intro c t' ht'
      have h' := (allQueriesSatisfy_query_bind_iff _ _ _).mp h
      rcases t with q | x
      · rw [queriedKeys_inl_bind] at ht'
        exact ih _ (h'.2 _) _ t' ht'
      · rw [queriedKeys_inr_bind] at ht'
        rcases List.mem_cons.mp ht' with rfl | h2
        · exact h'.1
        · exact ih _ (h'.2 _) _ t' h2

/-- A run queries at most as many oracle keys as the program's bound on oracle queries. -/
theorem length_queriedKeys_le (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R) {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    ∀ c n, IsQueryBoundP oa (· matches .inr _) n → (queriedKeys Tf Gf oa c).length ≤ n := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro c n _; simp [queriedKeys_pure]
  | query_bind t k ih =>
      intro c n hn
      rw [isQueryBoundP_query_bind_iff] at hn
      rcases t with q | x
      · rw [queriedKeys_inl_bind]
        exact ih _ _ n (by simpa using hn.2 (Tf (q, c q)))
      · rw [queriedKeys_inr_bind, List.length_cons]
        have h0 : 0 < n := by simpa using hn.1
        have := ih (Gf x) c (n - 1) (by simpa using hn.2 (Gf x))
        omega

/-- The keys of `KR` a run against complete tables queries. -/
@[expose] def queriedKeysIn [DecidableEq D] (KR : Finset D) (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1))
    (Gf : D → R) {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) (c : FixedTape.Cursor) :
    Finset KR :=
  (queriedKeys Tf Gf oa c).toFinset.subtype (· ∈ KR)

/-- A run queries at most as many keys of `KR` as the program's bound on oracle queries. -/
theorem card_queriedKeysIn_le [DecidableEq D] (KR : Finset D)
    (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → R) {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) (c : FixedTape.Cursor) {n : ℕ}
    (h : IsQueryBoundP oa (· matches .inr _) n) : (queriedKeysIn KR Tf Gf oa c).card ≤ n := by
  rw [queriedKeysIn, Finset.card_subtype]
  exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans
    (length_queriedKeys_le Tf Gf oa c n h))

/-- A computation has the law of itself after unused draws of the tables. -/
theorem eqd_bind_tables {γ : Type} (B : ℕ) (KR : Finset D)
    [SampleableType (KR → R)]
    (y : ProbComp γ) : y =ᵈ (do
      let _ ← $ᵗ ((p : boxKeys B) → Fin (p.val.1 + 1))
      let _ ← $ᵗ (KR → R)
      y) :=
  ((EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_const _ _).trans
    (OracleComp.EvalDistEq.bind_const _ _)).symm

section

variable [DecidableEq D] [Nonempty R]

/-- Extend a table on a finite key set to every key. -/
@[expose] noncomputable def keyTable (KR : Finset D) (g : KR → R) (t : D) : R :=
  if h : t ∈ KR then g ⟨t, h⟩ else Classical.arbitrary R

private theorem keyTable_update (KR : Finset D) (g : KR → R) {t : D}
    (ht : t ∈ KR) (u : R) :
    keyTable KR (Function.update g ⟨t, ht⟩ u) = Function.update (keyTable KR g) t u := by
  funext t'
  by_cases h : t' = t
  · subst h
    simp [keyTable, ht]
  · simp only [keyTable, Function.update_of_ne h]
    split
    · next h' => rw [Function.update_of_ne (fun e => h (congrArg Subtype.val e))]
    · rfl

/-- Complete a hash cache with an eager table on a finite key set. -/
@[expose] noncomputable def roTable (KR : Finset D) (wr : (D →ₒ R).QueryCache)
    (g : KR → R) (t : D) : R :=
  tableExtending wr (keyTable KR g) t

private theorem roTable_of_some (KR : Finset D) {wr : (D →ₒ R).QueryCache}
    {t : D} {u : R} (h : wr t = some u) (g : KR → R) :
    roTable KR wr g t = u := by
  simp [roTable, tableExtending, h]

/-- Caching an answer updates the complete oracle table at that key. -/
theorem roTable_cacheQuery (KR : Finset D)
    (wr : (D →ₒ R).QueryCache) (t : D) (u : R) (g : KR → R) :
    roTable KR (wr.cacheQuery t u) g = Function.update (roTable KR wr g) t u :=
  tableExtending_cacheQuery wr (keyTable KR g) t u

private theorem roTable_cacheQuery_of_none (KR : Finset D)
    {wr : (D →ₒ R).QueryCache} {t : D} (h : wr t = none) (ht : t ∈ KR)
    (u : R) (g : KR → R) :
    roTable KR (wr.cacheQuery t u) g = roTable KR wr (Function.update g ⟨t, ht⟩ u) := by
  rw [roTable_cacheQuery]
  change Function.update (tableExtending wr (keyTable KR g)) t u =
    tableExtending wr (keyTable KR (Function.update g ⟨t, ht⟩ u))
  rw [tableExtending_update_of_none _ _ h, keyTable_update KR g ht]

/-- With an empty cache, updating the key table at a key updates the complete oracle table there.
-/
theorem roTable_update_key (KR : Finset D) (j : KR → R) (t : D)
    (ht : t ∈ KR) (u : R) :
    roTable KR ∅ (Function.update j ⟨t, ht⟩ u) = Function.update (roTable KR ∅ j) t u := by
  change tableExtending ∅ (keyTable KR (Function.update j ⟨t, ht⟩ u)) =
    Function.update (tableExtending ∅ (keyTable KR j)) t u
  rw [tableExtending_empty, tableExtending_empty, keyTable_update KR j ht]

/-- A run against the complete oracle table on `KR` from an empty cache depends only on the table
entries at the keys it queries. -/
theorem evalOn_roTable_congr (KR : Finset D) (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α)
    (hq : AllQueriesSatisfy oa (Sum.elim (fun _ => True) (· ∈ KR))) (c : FixedTape.Cursor)
    (g g' : KR → R) (h : ∀ r ∈ queriedKeysIn KR Tf (roTable KR ∅ g) oa c, g' r = g r) :
    evalOn Tf (roTable KR ∅ g') oa c = evalOn Tf (roTable KR ∅ g) oa c := by
  refine evalOn_congr_queriedKeys _ _ _ _ c fun t ht => ?_
  have hKR := mem_queriedKeys Tf (roTable KR ∅ g) KR oa hq c t ht
  have hm : (⟨t, hKR⟩ : KR) ∈ queriedKeysIn KR Tf (roTable KR ∅ g) oa c := by
    simpa [queriedKeysIn, Finset.mem_subtype] using ht
  simp [roTable, tableExtending, keyTable, hKR, h _ hm]

end

section

variable [DecidableEq D] [SampleableType R]

/-- The private-tape cache of an attempt's world. -/
@[expose] def worldTape (w : (policy D R).World) :
    FixedTape.tapeSpec.QueryCache := w.1

/-- The hash cache of an attempt's world. -/
@[expose] def worldRO (w : (policy D R).World) :
    (D →ₒ R).QueryCache := w.2

/-- The world with a given private-tape cache and hash cache. -/
@[expose] def mkWorld (wt : FixedTape.tapeSpec.QueryCache)
    (wr : (D →ₒ R).QueryCache) : (policy D R).World := (wt, wr)

/-- The cursor of a run at a given position in the private tape. -/
@[expose] def cursorOf (c : FixedTape.Cursor) : (policy D R).Cursor :=
  (c, ())

/-- The tape cache of a world built from two caches. -/
theorem worldTape_mkWorld (wt : FixedTape.tapeSpec.QueryCache)
    (wr : (D →ₒ R).QueryCache) : worldTape (mkWorld wt wr) = wt := rfl

/-- The empty world has an empty tape cache. -/
theorem worldTape_empty :
    worldTape (policy D R).empty = ∅ := rfl

/-- The empty world has an empty oracle cache. -/
theorem worldRO_empty : worldRO (policy D R).empty = ∅ := rfl

/-- The oracle cache of a world built from two caches. -/
theorem worldRO_mkWorld (wt : FixedTape.tapeSpec.QueryCache)
    (wr : (D →ₒ R).QueryCache) : worldRO (mkWorld wt wr) = wr := rfl

private theorem answer_inl_run (q : ℕ) (w : (policy D R).World)
    (c : FixedTape.Cursor) :
    ((policy D R).answer (.inl q)).run (w, cursorOf c) =
      ((fun z => (z.1, (mkWorld z.2 (worldRO w), cursorOf (FixedTape.advance c q)))) <$>
          (FixedTape.tapeSpec.randomOracle (q, c q)).run (worldTape w) :
        ProbComp ((unifSpec + (D →ₒ R)).Range (.inl q) ×
          (policy D R).World ×
            (policy D R).Cursor)) := by
  change (fun z => (z.1, ((z.2.1, w.2), (z.2.2, ())))) <$>
      ((fun z => (z.1, (z.2, FixedTape.advance c q))) <$>
        (FixedTape.tapeSpec.randomOracle (q, c q)).run w.1) = _
  rw [Functor.map_map]
  rfl

private theorem answer_inr_run (x : D) (w : (policy D R).World)
    (c : FixedTape.Cursor) :
    ((policy D R).answer (.inr x)).run (w, cursorOf c) =
      ((fun z => (z.1, (mkWorld (worldTape w) z.2, cursorOf c))) <$>
          ((D →ₒ R).randomOracle x).run (worldRO w) :
        ProbComp ((unifSpec + (D →ₒ R)).Range (.inr x) ×
          (policy D R).World ×
            (policy D R).Cursor)) := by
  change (fun z => (z.1, ((w.1, z.2.1), (c, z.2.2)))) <$>
      ((fun z => (z.1, (z.2, ()))) <$> ((D →ₒ R).randomOracle x).run w.2) = _
  rw [Functor.map_map]
  rfl

/-- A complete run against the lazy tape and table, followed by a continuation whose law is that
of complete tables extending the final caches, has the law of one run against complete tables
extending the initial caches. -/
theorem run_eager {α γ : Type} (B : ℕ) (KR : Finset D)
    [SampleableType (KR → R)]
    (F : α → ((p : ℕ × ℕ) → Fin (p.1 + 1)) → (D → R) → ProbComp γ)
    (K : α → (policy D R).World → ProbComp γ)
    (hK : ∀ a w, K a w =ᵈ (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.val.1 + 1))
      let g ← $ᵗ (KR → R)
      F a (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g)))
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    ∀ (n : ℕ), IsTotalQueryBound oa n → AllQueriesSatisfy oa (Sum.elim (· ≤ B) (· ∈ KR)) →
    ∀ (c : FixedTape.Cursor), (∀ q, c q + n ≤ B) →
    ∀ w : (policy D R).World,
      ((simulateQ (policy D R).answer oa).run (w, cursorOf c) >>=
          fun z => K z.1 z.2.1) =ᵈ
        (do
          let T ← $ᵗ ((p : boxKeys B) → Fin (p.val.1 + 1))
          let g ← $ᵗ (KR → R)
          F (evalOn (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g) oa c)
            (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro n _ _ c _ w
      simpa [evalOn_pure] using hK a w
  | query_bind t k ih =>
      intro n hn hq c hc w
      rw [isTotalQueryBound_query_bind_iff] at hn
      rw [allQueriesSatisfy_query_bind_iff] at hq
      obtain ⟨hn0, hn⟩ := hn
      obtain ⟨ht, hq⟩ := hq
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
      rcases t with q | x
      · -- a private coin, read at the cursor
        have hc' := advance_add_le hc hn0 q
        have ht' : q ≤ B := ht
        have hp : (q, c q) ∈ boxKeys B := by
          simp only [boxKeys, Finset.mem_product, Finset.mem_range]
          have := hc q
          exact ⟨Nat.lt_succ_of_le ht', by omega⟩
        rw [answer_inl_run, randomOracle.run_eq]
        cases hw : worldTape w (q, c q) with
        | some u =>
            simp only [map_pure, pure_bind]
            refine (ih u (n - 1) (hn u) (hq u) _ hc' w).trans
              (EvalDistEq.bind_right _ fun T => EvalDistEq.bind_right _ fun g => ?_)
            simp only [evalOn, simulateQ_bind, simulateQ_spec_query]
            rw [tableImpl_inl_bind_run', tapeTable_of_some B hw]
        | none =>
            simp only [map_bind, map_pure, bind_assoc, pure_bind]
            let : MeasurableSpace γ := ⊤
            let Φ : ((p : boxKeys B) → Fin (p.val.1 + 1)) → ProbComp γ := fun T => do
              let g ← $ᵗ (KR → R)
              F (evalOn (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g) (k (tapeTable B
                (worldTape w) T (q, c q)))
                (FixedTape.advance c q)) (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g)
            have hupd := evalDist_bind_bind_update_dependent (m := ProbComp)
              (R := fun p : boxKeys B => Fin (p.val.1 + 1)) (⟨(q, c q), hp⟩ : boxKeys B)
              ($ᵗ (FixedTape.tapeSpec.Range (q, c q)))
              ($ᵗ ((p : boxKeys B) → Fin (p.val.1 + 1)))
              SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample Φ
            have hu : ∀ (u : Fin (q + 1)) (T : (p : boxKeys B) → Fin (p.val.1 + 1)),
                tapeTable B (worldTape w) (Function.update T ⟨(q, c q), hp⟩ u) (q, c q) = u := by
              intro u T
              simp [tapeTable, completeTable, boxTape, hw, hp]
            refine (EvalDistEq.bind_right _ fun u => ?_).trans
              ((EvalDistEq.of_evalDist_eq hupd).trans
                (EvalDistEq.bind_right _ fun T => ?_))
            · refine (ih u (n - 1) (hn u) (hq u) _ hc'
                (mkWorld ((worldTape w).cacheQuery (q, c q) u) (worldRO w))).trans
                (EvalDistEq.bind_right _ fun T => ?_)
              simp only [Φ, worldTape_mkWorld, worldRO_mkWorld, tapeTable_cacheQuery B hw hp, hu]
              exact EvalDistEq.refl _
            · refine EvalDistEq.bind_right _ fun g => ?_
              simp only [evalOn, simulateQ_bind, simulateQ_spec_query]
              rw [tableImpl_inl_bind_run']
      · -- a hash query
        have ht' : x ∈ KR := ht
        rw [answer_inr_run, randomOracle.run_eq]
        cases hw : worldRO w x with
        | some u =>
            simp only [map_pure, pure_bind]
            refine (ih u (n - 1) (hn u) (hq u) c (fun q' => by have := hc q'; omega) w).trans
              (EvalDistEq.bind_right _ fun T => EvalDistEq.bind_right _ fun g => ?_)
            simp only [evalOn, simulateQ_bind, simulateQ_spec_query]
            rw [tableImpl_inr_bind_run', roTable_of_some KR hw]
        | none =>
            simp only [map_bind, map_pure, bind_assoc, pure_bind]
            let : MeasurableSpace γ := ⊤
            let : MeasurableSpace R := ⊤
            let Ψ : ((p : boxKeys B) → Fin (p.val.1 + 1)) → (KR → R) → ProbComp γ := fun T g =>
              F (evalOn (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g) (k (roTable KR
                (worldRO w) g x)) c)
                (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g)
            have hu : ∀ (u : R) (g : KR → R),
                roTable KR (worldRO w) (Function.update g ⟨x, ht'⟩ u) x = u := by
              intro u g
              simp [roTable, tableExtending, keyTable, hw, ht']
            refine (EvalDistEq.bind_right _ fun u => ?_).trans
              ((OracleComp.EvalDistEq.bind_bind_swap ($ᵗ R)
                ($ᵗ ((p : boxKeys B) → Fin (p.val.1 + 1)))
                (fun u T => $ᵗ (KR → R) >>= fun g =>
                  Ψ T (Function.update g ⟨x, ht'⟩ u))).trans
                (EvalDistEq.bind_right _ fun T => ?_))
            · refine (ih u (n - 1) (hn u) (hq u) c (fun q' => by have := hc q'; omega)
                (mkWorld (worldTape w) ((worldRO w).cacheQuery x u))).trans
                (EvalDistEq.bind_right _ fun T => EvalDistEq.bind_right _ fun g => ?_)
              simp only
                [Ψ, worldTape_mkWorld, worldRO_mkWorld, roTable_cacheQuery_of_none KR hw ht', hu]
              exact EvalDistEq.refl _
            · refine (EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update_dependent
                (m := ProbComp) (R := fun _ : KR => R) (⟨x, ht'⟩ : KR) ($ᵗ R)
                ($ᵗ (KR → R)) SampleableType.evalDist_uniformSample
                SampleableType.evalDist_uniformSample (Ψ T))).trans
                (EvalDistEq.bind_right _ fun g => ?_)
              simp only [Ψ, evalOn, simulateQ_bind, simulateQ_spec_query]
              rw [tableImpl_inr_bind_run']

private def cursorTape (cur : (policy D R).Cursor) : FixedTape.Cursor :=
  cur.1

private theorem cursorOf_cursorTape (cur : (policy D R).Cursor) :
    cursorOf (cursorTape cur) = cur := rfl

/-- Set the attempt's oracle answer at `t` to `u`, leaving the private tape and the run count
unchanged. -/
@[expose] def reprogram (t : D) (u : R) : StateT ((policy D R).World × ℕ) ProbComp Unit :=
  modify fun s => (mkWorld (worldTape s.1) ((worldRO s.1).cacheQuery t u), s.2)

/-- Reprogramming changes only the oracle cache, at `t`. -/
theorem reprogram_run (t : D) (u : R) (s : (policy D R).World × ℕ) :
    (reprogram t u).run s =
      pure ((), mkWorld (worldTape s.1) ((worldRO s.1).cacheQuery t u), s.2) := rfl

/-- An event of one run under the honest semantics (fresh private coins, a lazy random oracle
from the empty cache) has the probability of the same event of a run against a uniform private
tape on the box and a uniform oracle table on `KR`. -/
theorem prEvent_run_eq_tables {α : Type} (B : ℕ) (KR : Finset D)
    [SampleableType (KR → R)]
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) (hB : IsTotalQueryBound oa B)
    (hq : AllQueriesSatisfy oa (Sum.elim (· ≤ B) (· ∈ KR))) (E : α → Prop) :
    Pr{let z ← (simulateQ (QueryImpl.parallelStateT (coins (S := Unit)) (D →ₒ R).randomOracle)
        oa).run' ((), ∅)}[E z] =
      prEvent (do
        let T ← $ᵗ ((p : boxKeys B) → Fin (p.val.1 + 1))
        let g ← $ᵗ (KR → R)
        pure (E (evalOn (tapeTable B ∅ T) (roTable KR ∅ g) oa (fun _ => 0)))) := by
  have hfirst := run_eager B KR (fun y _ _ => (pure (E y) : ProbComp Prop))
    (fun y _ => pure (E y)) (fun _ _ => eqd_bind_tables B KR _)
    oa B hB hq (fun _ => 0) (fun _ => by omega) (policy D R).empty
  have hfaith := (policy D R).faithful oa
  simp only [pure_bind] at hfaith
  have e1 : Pr{let z ← (simulateQ (QueryImpl.parallelStateT (coins (S := Unit))
      (D →ₒ R).randomOracle) oa).run' ((), ∅)}[E z] =
      prEvent ((simulateQ (policy D R).answer oa).run
        ((policy D R).empty, cursorOf fun _ => 0) >>= fun z =>
          (pure (E z.1) : ProbComp Prop)) := by
    rw [← hfaith.prEvent_eq, StateT.run'_eq, Functor.map_map, map_eq_bind_pure_comp]
    rfl
  have h2 := hfirst.prEvent_eq id
  simp only [id_map] at h2
  rw [e1, h2]
  simp only [worldTape_empty, worldRO_empty]

end

end Rewinding.TapeOracle
