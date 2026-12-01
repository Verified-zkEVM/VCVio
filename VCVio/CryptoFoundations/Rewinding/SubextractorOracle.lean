/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.Rewinding.Subextractor
public import VCVio.CryptoFoundations.Rewinding.TapeOracle
import VCVio.OracleComp.QueryTracking.QueryBound.FinMOfFn
import VCVio.OracleComp.QueryTracking.RandomOracle.FiniteSupport

/-!
# The Attema–Fehr–Klooß subextractor against a lazy random oracle

`Rewinding.afkRun prover index verdict` is AFK's algorithm `A`: it runs `prover`, which has a
private uniform tape and a random oracle `D →ₒ C`, queries the oracle at the index
`index p r` of each round `r : Fin μ` of the prover's output `p`, and applies the verdict to the
answers. `Rewinding.lazyExtractor prover index verdict n ix k` is the subextractor of AFK, Fig. 4,
with round `i : Fin n` reprogramming the oracle at the index of round `ix i`. All runs of `A`
share the frozen private tape and the lazy oracle (`Rewinding.TapeOracle.policy`). A child of a
step sets the entry at the step's index to its challenge (`Rewinding.TapeOracle.reprogram`) and
reruns `A`; it aborts unless the rerun has the same index. After the step, the entry is set back
to the challenge of the step's first run, the value that run read there.

For a finite key set `KR` containing every oracle key `A` can query, the lazy extractor has the
law of: draw a uniform private tape `T`, then run `Rewinding.subextractor` with `A`'s acceptance
test against `T` on a uniform oracle table over `KR`, with each table mapped to the run of `A`
against `T` and it (`Rewinding.lazyExtractor_eqd`). Hence:
* every success is a tree of runs of `A` whose oracle tables form a tree of accepted tables as in
  the table-level part of AFK, Proposition 1 (`Rewinding.lazyExtractor_sound`);
* for a prover making at most `Q` oracle queries and `1 ≤ k i ≤ N`, the acceptance probability
  `ε` of `A` satisfies `ε ≤ (Q + 1)·κ + (1 − κ)·Pr[success]` with `κ = 1 − ∏ᵢ (1 − (k i − 1)/N)`
  (`Rewinding.lazyExtractor_success`), and the expected number of runs of `A` is at most
  `K + Q·(K − 1)` for `K = ∏ᵢ k i` (`Rewinding.lazyExtractor_expectedCalls_le`), as in AFK,
  Proposition 2.

Oracle entries first sampled inside a child's own repeat loop stay in the shared cache, so later
siblings see them. In AFK's `E` (Fig. 4, Remark 6), each invocation of `E_{m+1}` answers its
loop's new queries from its own randomness, which later invocations do not see. So the extractor
here does not in general have the law of AFK's `E`. The statements bound success probability and
the expected number of runs of `A`, not running time.

## Implementation notes

The proofs replace the lazy tape and oracle by uniform tables on a finite set of tape positions
and oracle keys containing everything a run can query (`Rewinding.TapeOracle.run_eager`).
Reprogramming one entry is then an update of the oracle table at that key, and setting it back
after the step restores the table, because the first run read the table there. This gives the
law of `Rewinding.subextractor` over oracle tables on the whole domain, which equals the one over
tables on the key set (`Rewinding.subextractor_map`).

## References

* T. Attema, S. Fehr, M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive Proofs*,
  TCC 2022, ePrint 2021/1377, Section 6.1, Fig. 4 and Propositions 1 and 2.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Rewinding

/-! ### The counter of charged children -/

private theorem collectChildren_run_add_aux {X W : Type} (child : X → ProbComp (Option W × ℕ))
    (N : ℕ) : ∀ (r : ℕ) (pool : List X), pool.length = N → ∀ a b : ℕ,
      (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n)) (chargedChild child) r
          pool).run (a + b) =
        (fun z => (z.1, a + z.2)) <$>
          (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n)) (chargedChild child) r
            pool).run b := by
  induction N with
  | zero =>
      intro r pool hp a b
      obtain rfl := List.length_eq_zero_iff.mp hp
      simp
  | succ N ih =>
      intro r pool hp a b
      cases r with
      | zero => simp
      | succ r =>
          cases pool with
          | nil => simp
          | cons c cs =>
              have hlen : ∀ i : Fin (cs.length + 1), ((c :: cs).eraseIdx i).length = N := by
                intro i
                rw [List.length_eraseIdx_of_lt (by simpa using i.isLt)]
                simp only [List.length_cons] at hp ⊢
                omega
              simp only [collectChildren_cons_elim, StateT.run_bind, StateT.run_lift, bind_assoc,
                pure_bind, map_bind, chargedChild, StateT.run_mk, bind_map_left]
              refine bind_congr fun i => bind_congr fun z => ?_
              rcases z with ⟨_ | w, s⟩
              · simp only [Option.elim]
                rw [Nat.add_assoc, ih _ _ (hlen i)]
              · simp only [Option.elim, StateT.run_map]
                rw [Nat.add_assoc, ih _ _ (hlen i), Functor.map_map, Functor.map_map]

/-- With charged children, an initial counter offset is added to the final counter. -/
private theorem collectChildren_run_add {X W : Type} (child : X → ProbComp (Option W × ℕ))
    (r : ℕ) (pool : List X) (a b : ℕ) :
    (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n)) (chargedChild child) r
        pool).run (a + b) =
      (fun z => (z.1, a + z.2)) <$>
        (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n)) (chargedChild child) r
          pool).run b :=
  collectChildren_run_add_aux child _ r pool rfl a b

/-! ### Reprogramming the lazy oracle -/

namespace TapeOracle

variable {D C : Type} [DecidableEq D] [SampleableType C]

/-- Set the attempt's oracle answer at `t` to `u`, leaving the private tape and the run count
unchanged. -/
@[expose] def reprogram (t : D) (u : C) : StateT ((policy D C).World × ℕ) ProbComp Unit :=
  modify fun s => (mkWorld (worldTape s.1) ((worldRO s.1).cacheQuery t u), s.2)

/-- Reprogramming changes only the oracle cache, at `t`. -/
theorem reprogram_run (t : D) (u : C) (s : (policy D C).World × ℕ) :
    (reprogram t u).run s =
      pure ((), mkWorld (worldTape s.1) ((worldRO s.1).cacheQuery t u), s.2) := rfl

end TapeOracle

/-! ### AFK's algorithm `A` -/

open TapeOracle

section Run

variable {D C α : Type} {μ : ℕ}

/-- AFK's `A`: run the prover, query the random oracle at the index of each round of its output,
and apply the verdict to the answers. It returns the prover's output, the answers and the
verdict. -/
@[expose] def afkRun (prover : OracleComp (unifSpec + (D →ₒ C)) α) (index : α → Fin μ → D)
    (verdict : α → (Fin μ → C) → Bool) :
    OracleComp (unifSpec + (D →ₒ C)) (α × (Fin μ → C) × Bool) := do
  let p ← prover
  let cs ← Fin.mOfFn μ fun r =>
    (liftM ((unifSpec + (D →ₒ C)).query (.inr (index p r))) :
      OracleComp (unifSpec + (D →ₒ C)) C)
  pure (p, cs, verdict p cs)

private theorem tableImpl_run_mOfFn (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → C) :
    ∀ (L : ℕ) (d : Fin L → D) (c : FixedTape.Cursor),
      (simulateQ (tableImpl Tf Gf) (Fin.mOfFn L fun r =>
        (liftM ((unifSpec + (D →ₒ C)).query (.inr (d r))) :
          OracleComp (unifSpec + (D →ₒ C)) C))).run c = ((fun r => Gf (d r)), c) := by
  intro L
  induction L with
  | zero =>
      intro d c
      simp only [Fin.mOfFn, simulateQ_pure, StateT.run_pure]
      congr 2
      funext r
      exact r.elim0
  | succ L ih =>
      intro d c
      simp only [Fin.mOfFn, simulateQ_bind, simulateQ_pure, StateT.run_bind, ih]
      change ((Fin.cons (Gf (d 0)) fun r => Gf (d r.succ)), c) = ((fun r => Gf (d r)), c)
      congr 1
      funext r
      exact Fin.cases rfl (fun r => rfl) r

/-- A run of `A` against complete tables reads the table at the indices of the prover's
output. -/
theorem evalOn_afkRun (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → C)
    (prover : OracleComp (unifSpec + (D →ₒ C)) α) (index : α → Fin μ → D)
    (verdict : α → (Fin μ → C) → Bool) (c : FixedTape.Cursor) :
    evalOn Tf Gf (afkRun prover index verdict) c =
      (evalOn Tf Gf prover c, (fun r => Gf (index (evalOn Tf Gf prover c) r)),
        verdict (evalOn Tf Gf prover c) fun r => Gf (index (evalOn Tf Gf prover c) r)) := by
  simp only [evalOn, afkRun, simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind,
    tableImpl_run_mOfFn]
  rfl

end Run

section Keys

variable {D C α β : Type} {μ : ℕ}

/-- A computation has the law of itself after unused draws of the tables. -/
private theorem eqd_bind_tables {γ : Type} (B : ℕ) (KR : Finset D)
    [SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1))] [SampleableType (KR → C)]
    (y : ProbComp γ) : y =ᵈ (do
      let _ ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let _ ← $ᵗ (KR → C)
      y) :=
  ((EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_const _ _).trans
    (OracleComp.EvalDistEq.bind_const _ _)).symm

/-- A program over a finite answer space has a bound on its queries and its uniform-query sizes,
and a finite set containing every oracle key it can query. -/
theorem exists_box_keys [Finite C] (oa : OracleComp (unifSpec + (D →ₒ C)) β) :
    ∃ (B : ℕ) (KR : Finset D), IsTotalQueryBound oa B ∧
      AllQueriesSatisfy oa (Sum.elim (· ≤ B) (· ∈ KR)) := by
  classical
  obtain ⟨B, hB, hB'⟩ := exists_box oa
  refine ⟨B, possibleRandomOracleKeys oa, hB,
    (hB'.and (allQueriesSatisfy_possibleRandomOracleKeys _)).mono fun t ht => ?_⟩
  rcases t with q | x
  · exact ht.1
  · exact ht.2

/-- The index keys of a run of `A` against complete tables lie in every key set containing the
oracle keys `A` can query. -/
private theorem mem_keys [SampleableType C] (prover : OracleComp (unifSpec + (D →ₒ C)) α)
    (index : α → Fin μ → D) (verdict : α → (Fin μ → C) → Bool) (B : ℕ) (KR : Finset D)
    (hq : AllQueriesSatisfy (afkRun prover index verdict) (Sum.elim (· ≤ B) (· ∈ KR)))
    (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → C) (c : FixedTape.Cursor) (r : Fin μ) :
    index (evalOn Tf Gf prover c) r ∈ KR := by
  have : ∀ t, Nonempty ((unifSpec + (D →ₒ C)).Range t) := fun t => by
    rcases t with q | x
    · exact inferInstanceAs (Nonempty (Fin (q + 1)))
    · exact inferInstanceAs (Nonempty C)
  have h := AllQueriesSatisfy.of_bind_left
    (AllQueriesSatisfy.of_bind_right hq _ (evalOn_mem_support Tf Gf prover c))
  simpa using (allQueriesSatisfy_fin_mOfFn_iff.1 h) r

/-- A run against complete tables logs at most as many oracle keys as its oracle-query bound. -/
private theorem length_queriedKeys (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → C)
    (oa : OracleComp (unifSpec + (D →ₒ C)) β) :
    ∀ c l n, IsQueryBoundP oa (· matches .inr _) n →
      (queriedKeys Tf Gf oa c l).length ≤ l.length + n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro c l n _
      change l.length ≤ l.length + n
      omega
  | query_bind t k ih =>
      intro c l n hn
      rw [isQueryBoundP_query_bind_iff] at hn
      simp only [queriedKeys, simulateQ_bind, simulateQ_spec_query]
      rcases t with q | x
      · rw [keyLogImpl_inl_bind_run]
        exact ih _ (FixedTape.advance c q) l n (by simpa using hn.2 (Tf (q, c q)))
      · rw [keyLogImpl_inr_bind_run]
        have h0 : 0 < n := by simpa using hn.1
        have := ih (Gf x) c (x :: l) (n - 1) (by simpa using hn.2 (Gf x))
        simp only [List.length_cons] at this
        change (queriedKeys Tf Gf (k (Gf x)) c (x :: l)).length ≤ l.length + n
        omega

end Keys

/-! ### The lazy subextractor -/

section Lazy

variable {D C α : Type} {μ : ℕ} [DecidableEq D] [SampleableType C]
  (prover : OracleComp (unifSpec + (D →ₒ C)) α) (index : α → Fin μ → D)
  (verdict : α → (Fin μ → C) → Bool)

/-- The run of `A` against the private tape `T` on the box and the oracle table `g` on the key
set `KR`, both starting empty. -/
@[expose] noncomputable def tapeOut (B : ℕ) (KR : Finset D)
    (T : (p : boxKeys B) → Fin (p.1.1 + 1)) (g : KR → C) : α × (Fin μ → C) × Bool :=
  evalOn (tapeTable B ∅ T) (roTable KR ∅ g) (afkRun prover index verdict) (fun _ => 0)

/-- The verdict of `A` against the private tape `T` and the oracle table `g`. -/
@[expose] noncomputable def accOf (B : ℕ) (KR : Finset D)
    (T : (p : boxKeys B) → Fin (p.1.1 + 1)) (g : KR → C) : Bool :=
  (tapeOut prover index verdict B KR T g).2.2

/-- The index of round `ix i` of `A` against the private tape `T` and the oracle table `g`, as a
key of `KR` (`d` if it is not in `KR`, which does not happen when `KR` contains every key `A`
can query). -/
@[expose] noncomputable def idxOf (B : ℕ) (KR : Finset D) (d : KR) {n : ℕ} (ix : Fin n → Fin μ)
    (T : (p : boxKeys B) → Fin (p.1.1 + 1)) (i : Fin n) (g : KR → C) : KR :=
  if h : index (tapeOut prover index verdict B KR T g).1 (ix i) ∈ KR then ⟨_, h⟩ else d

private theorem rerun_run (s : (policy D C).World × ℕ) :
    ((policy D C).rerun (fun _ : Unit => afkRun prover index verdict) ()).run s =
      (fun z => (z.1, (z.2.1, s.2 + 1))) <$>
        (simulateQ (policy D C).answer (afkRun prover index verdict)).run
          (s.1, cursorOf fun _ => 0) := rfl

private theorem tapeOut_fst (B : ℕ) (KR : Finset D) (T : (p : boxKeys B) → Fin (p.1.1 + 1))
    (g : KR → C) :
    (tapeOut prover index verdict B KR T g).1 =
      evalOn (tapeTable B ∅ T) (roTable KR ∅ g) prover (fun _ => 0) := by
  simp only [tapeOut, evalOn_afkRun]

private theorem mem_tapeOut (B : ℕ) (KR : Finset D)
    (hq : AllQueriesSatisfy (afkRun prover index verdict) (Sum.elim (· ≤ B) (· ∈ KR)))
    (T : (p : boxKeys B) → Fin (p.1.1 + 1)) (g : KR → C) (r : Fin μ) :
    index (tapeOut prover index verdict B KR T g).1 r ∈ KR := by
  rw [tapeOut_fst]
  exact mem_keys prover index verdict B KR hq _ _ _ r

/-- When `KR` contains every oracle key `A` can query, `idxOf` is the index of round `ix i` of the
run of `A` against the private tape `T` and the oracle table `g`. -/
theorem val_idxOf (B : ℕ) (KR : Finset D)
    (hq : AllQueriesSatisfy (afkRun prover index verdict) (Sum.elim (· ≤ B) (· ∈ KR)))
    (d : KR) {n : ℕ} (ix : Fin n → Fin μ) (T : (p : boxKeys B) → Fin (p.1.1 + 1)) (i : Fin n)
    (g : KR → C) :
    (idxOf prover index verdict B KR d ix T i g : D) =
      index (tapeOut prover index verdict B KR T g).1 (ix i) := by
  simp only [idxOf, mem_tapeOut prover index verdict B KR hq T g (ix i), ↓reduceDIte]

/-- The index of round `ix i` as a key of `KR`, when `KR` contains every key `A` can query. -/
private noncomputable def idxK (B : ℕ) (KR : Finset D)
    (hq : AllQueriesSatisfy (afkRun prover index verdict) (Sum.elim (· ≤ B) (· ∈ KR)))
    {n : ℕ} (ix : Fin n → Fin μ) (T : (p : boxKeys B) → Fin (p.1.1 + 1)) (i : Fin n)
    (g : KR → C) : KR :=
  ⟨_, mem_tapeOut prover index verdict B KR hq T g (ix i)⟩

/-- One acceptance test of `A` against the tape `T` and the table `g`, with no output. -/
private noncomputable def baseU (B : ℕ) (KR : Finset D) (T : (p : boxKeys B) → Fin (p.1.1 + 1))
    (g : KR → C) : ProbComp (Option Unit × ℕ) :=
  pure (if accOf prover index verdict B KR T g then some () else none, 1)

/-- The keys of `KR` the prover queries against the tape `T` and the table `g`. -/
private noncomputable def keysOf (B : ℕ) (KR : Finset D) (T : (p : boxKeys B) → Fin (p.1.1 + 1))
    (g : KR → C) : Finset KR :=
  (queriedKeys (tapeTable B ∅ T) (roTable KR ∅ g) prover (fun _ => 0) []).toFinset.subtype
    (· ∈ KR)

private theorem card_keysOf (B : ℕ) (KR : Finset D) (Q : ℕ)
    (hQ : IsQueryBoundP prover (· matches .inr _) Q) (T : (p : boxKeys B) → Fin (p.1.1 + 1))
    (g : KR → C) : (keysOf prover B KR T g).card ≤ Q := by
  rw [keysOf, Finset.card_subtype]
  refine (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_)
  simpa using length_queriedKeys (tapeTable B ∅ T) (roTable KR ∅ g) prover _ [] Q hQ

/-- The prover's output depends only on the table entries at the keys it queries. -/
private theorem tapeOut_fst_congr (B : ℕ) (KR : Finset D)
    (hq : AllQueriesSatisfy (afkRun prover index verdict) (Sum.elim (· ≤ B) (· ∈ KR)))
    (T : (p : boxKeys B) → Fin (p.1.1 + 1)) (g g' : KR → C)
    (h : ∀ r ∈ keysOf prover B KR T g, g' r = g r) :
    (tapeOut prover index verdict B KR T g').1 = (tapeOut prover index verdict B KR T g).1 := by
  have hqP : AllQueriesSatisfy prover (Sum.elim (· ≤ B) (· ∈ KR)) :=
    AllQueriesSatisfy.of_bind_left hq
  rw [tapeOut_fst, tapeOut_fst]
  refine evalOn_congr_queriedKeys _ _ _ _ _ [] fun t ht => ?_
  rcases mem_queriedKeys _ _ KR B _ hqP _ [] t ht with h' | h'
  · simp at h'
  · have hm : (⟨t, h'⟩ : KR) ∈ keysOf prover B KR T g := by
      simpa [keysOf, Finset.mem_subtype] using ht
    simp [roTable, tableExtending, keyTable, h', h _ hm]

private theorem idxK_local (B : ℕ) (KR : Finset D)
    (hq : AllQueriesSatisfy (afkRun prover index verdict) (Sum.elim (· ≤ B) (· ∈ KR)))
    {n : ℕ} (ix : Fin n → Fin μ) (T : (p : boxKeys B) → Fin (p.1.1 + 1)) (i : Fin n)
    (g g' : KR → C) (h : ∀ r ∈ keysOf prover B KR T g, g' r = g r) :
    idxK prover index verdict B KR hq ix T i g' = idxK prover index verdict B KR hq ix T i g :=
  Subtype.ext (congrArg (fun p => index p (ix i))
    (tapeOut_fst_congr prover index verdict B KR hq T g g' h))

/-- The acceptance probability of `A` under the honest semantics is the average verdict of one
run against uniform tables. -/
private theorem acceptance_eager (B : ℕ) (KR : Finset D)
    [SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1))] [SampleableType (KR → C)]
    (hB : IsTotalQueryBound (afkRun prover index verdict) B)
    (hq : AllQueriesSatisfy (afkRun prover index verdict) (Sum.elim (· ≤ B) (· ∈ KR))) :
    Pr{let z ← (simulateQ (QueryImpl.parallelStateT (coins (S := Unit)) (D →ₒ C).randomOracle)
        (afkRun prover index verdict)).run' ((), ∅)}[z.2.2 = true] =
      prEvent (do
        let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
        let g ← $ᵗ (KR → C)
        pure (accOf prover index verdict B KR T g = true)) := by
  have hfirst := run_eager B KR (fun y _ _ => (pure (y.2.2 = true) : ProbComp Prop))
    (fun y _ => pure (y.2.2 = true)) (fun _ _ => eqd_bind_tables B KR _)
    (afkRun prover index verdict) B hB hq (fun _ => 0) (fun _ => by omega) (policy D C).empty
  have hfaith := (policy D C).faithful (afkRun prover index verdict)
  simp only [pure_bind] at hfaith
  have e1 : Pr{let z ← (simulateQ (QueryImpl.parallelStateT (coins (S := Unit))
      (D →ₒ C).randomOracle) (afkRun prover index verdict)).run' ((), ∅)}[z.2.2 = true] =
      prEvent ((simulateQ (policy D C).answer (afkRun prover index verdict)).run
        ((policy D C).empty, cursorOf fun _ => 0) >>= fun z =>
          (pure (z.1.2.2 = true) : ProbComp Prop)) := by
    rw [← hfaith.prEvent_eq, StateT.run'_eq, Functor.map_map, map_eq_bind_pure_comp]
    rfl
  have h2 := hfirst.prEvent_eq id
  simp only [id_map] at h2
  rw [e1, h2]
  simp only [worldTape_empty, worldRO_empty]
  rfl

variable [DecidableEq C]

/-- One child of a subextractor step at round `r` with index `i`: set the oracle answer at `i` to
`c` and rerun `A`; continue with `inner` if the rerun's index of round `r` is `i`, and abort
otherwise. -/
@[expose] def lazyChild
    (inner : α × (Fin μ → C) × Bool → StateT ((policy D C).World × ℕ) ProbComp
      (Option (TableTree (α × (Fin μ → C) × Bool))))
    (r : Fin μ) (i : D) (c : C) :
    StateT ((policy D C).World × ℕ) ProbComp (Option (TableTree (α × (Fin μ → C) × Bool))) := do
  reprogram i c
  let y ← (policy D C).rerun (fun _ : Unit => afkRun prover index verdict) ()
  if index y.1 r = i then inner y else pure none

/-- A subextractor step at round `r` with threshold `k` after its first run `y` and the first
subtree `z`: collect `k - 1` more subtrees from children with the other challenges at the
index of round `r`, then set the oracle answer there back to the first run's challenge. -/
@[expose] def lazyStep
    (inner : α × (Fin μ → C) × Bool → StateT ((policy D C).World × ℕ) ProbComp
      (Option (TableTree (α × (Fin μ → C) × Bool))))
    (r : Fin μ) (k : ℕ) (y : α × (Fin μ → C) × Bool) :
    Option (TableTree (α × (Fin μ → C) × Bool)) →
      StateT ((policy D C).World × ℕ) ProbComp (Option (TableTree (α × (Fin μ → C) × Bool)))
  | none => pure none
  | some t => do
      let ws ← collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
        (lazyChild prover index verdict inner r (index y.1 r)) (k - 1)
        ((challengePool C).erase (y.2.1 r))
      reprogram (index y.1 r) (y.2.1 r)
      pure (if ws.length = k - 1 then some (.node y (t :: ws)) else none)

/-- The subextractor for the rounds `Fin n` after its first run `y` of `A`. Round `i` reprograms
the oracle at the index of round `ix i` with threshold `k i`; round `0` is the outermost step. -/
@[expose] def lazyNode : (n : ℕ) → (Fin n → Fin μ) → (Fin n → ℕ) →
    α × (Fin μ → C) × Bool →
      StateT ((policy D C).World × ℕ) ProbComp (Option (TableTree (α × (Fin μ → C) × Bool)))
  | 0, _, _, y => pure (if y.2.2 then some (.leaf y) else none)
  | n + 1, ix, k, y =>
      lazyNode n (fun i => ix i.succ) (fun i => k i.succ) y >>=
        lazyStep prover index verdict (lazyNode n (fun i => ix i.succ) (fun i => k i.succ))
          (ix 0) (k 0) y

/-- The subextractor for the rounds `Fin n` against the frozen tape and the lazy oracle (AFK,
Fig. 4): one run of `A`, then `Rewinding.lazyNode`. -/
@[expose] def lazySubextractor (n : ℕ) (ix : Fin n → Fin μ) (k : Fin n → ℕ) :
    StateT ((policy D C).World × ℕ) ProbComp (Option (TableTree (α × (Fin μ → C) × Bool))) :=
  (policy D C).rerun (fun _ : Unit => afkRun prover index verdict) () >>=
    lazyNode prover index verdict n ix k

/-- The lazy subextractor from an empty tape and oracle. It returns the tree of runs of `A` found
and the number of runs of `A`. -/
@[expose] def lazyExtractor (n : ℕ) (ix : Fin n → Fin μ) (k : Fin n → ℕ) :
    ProbComp (Option (TableTree (α × (Fin μ → C) × Bool)) × ℕ) :=
  (fun z => (z.1, z.2.2)) <$>
    (lazySubextractor prover index verdict n ix k).run ((policy D C).empty, 0)

/-! ### Against complete tables -/

/-- The run of `A` against complete tables, from the start of the tape. -/
private def outD (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : D → C) : α × (Fin μ → C) × Bool :=
  evalOn Tf Gf (afkRun prover index verdict) (fun _ => 0)

/-- The subextractor over complete oracle tables with the private tape `Tf`. -/
private def subD (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (n : ℕ) (ix : Fin n → Fin μ)
    (k : Fin n → ℕ) : (D → C) → ProbComp (Option (TableTree (α × (Fin μ → C) × Bool)) × ℕ) :=
  subextractor
    (fun Gf => pure (if (outD prover index verdict Tf Gf).2.2 then
      some (.leaf (outD prover index verdict Tf Gf)) else none, 1))
    (fun Gf ws => .node (outD prover index verdict Tf Gf) ws) n
    (fun i Gf => index (outD prover index verdict Tf Gf).1 (ix i)) k

/-- The subextractor's law after a guarded first run, against complete tables: the lazy
subextractor for the rounds `Fin n` whose first run is continued only if it passes `G`, followed
by a continuation with the law `F` against complete tables, has the law of the subextractor over
complete tables followed by `F`. -/
private def NodeEager (B : ℕ) (KR : Finset D)
    [SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1))] [SampleableType (KR → C)]
    (n : ℕ) (ix : Fin n → Fin μ) (k : Fin n → ℕ) : Prop :=
  ∀ (γ : Type) (G : α × (Fin μ → C) × Bool → Bool)
    (K : α × (Fin μ → C) × Bool → Option (TableTree (α × (Fin μ → C) × Bool)) →
      (policy D C).World × ℕ → ProbComp γ)
    (F : α × (Fin μ → C) × Bool → Option (TableTree (α × (Fin μ → C) × Bool)) →
      ((p : ℕ × ℕ) → Fin (p.1 + 1)) → (D → C) → ℕ → ProbComp γ),
    (∀ y z w m, K y z (w, m) =ᵈ (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let g ← $ᵗ (KR → C)
      F y z (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g) m)) →
    ∀ w m, ((((policy D C).rerun (fun _ : Unit => afkRun prover index verdict) ()).run
        (w, m)) >>= fun p =>
          (if G p.1 then lazyNode prover index verdict n ix k p.1 else pure none).run p.2 >>=
            fun q => K p.1 q.1 q.2) =ᵈ (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let g ← $ᵗ (KR → C)
      (if G (outD prover index verdict (tapeTable B (worldTape w) T)
          (roTable KR (worldRO w) g)) then
        subD prover index verdict (tapeTable B (worldTape w) T) n ix k
          (roTable KR (worldRO w) g)
      else pure (none, 1)) >>= fun z =>
        F (outD prover index verdict (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g))
          z.1 (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g) (m + z.2))

section Eager

variable (B : ℕ) (KR : Finset D)
  [SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1))] [SampleableType (KR → C)]

private theorem nodeEager_zero (hB : IsTotalQueryBound (afkRun prover index verdict) B)
    (hq : AllQueriesSatisfy (afkRun prover index verdict) (Sum.elim (· ≤ B) (· ∈ KR)))
    (ix : Fin 0 → Fin μ) (k : Fin 0 → ℕ) :
    NodeEager prover index verdict B KR 0 ix k := by
  intro γ G K F hK w m
  simp only [rerun_run, bind_map_left]
  refine (run_eager B KR
    (fun y Tf Gf => F y (if G y then (if y.2.2 then some (.leaf y) else none) else none) Tf Gf
      (m + 1))
    (fun y w' => (if G y then lazyNode prover index verdict 0 ix k y else pure none).run
      (w', m + 1) >>= fun q => K y q.1 q.2)
    (fun y w' => ?_) _ B hB hq (fun _ => 0) (fun _ => by omega) w).trans
      (EvalDistEq.bind_right _ fun T => EvalDistEq.bind_right _ fun g => ?_)
  · by_cases hG : G y = true
    · simp only [hG, ↓reduceIte, lazyNode, StateT.run_pure, pure_bind]
      exact hK _ _ _ _
    · simp only [hG, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
      exact hK _ _ _ _
  · by_cases hG : G (outD prover index verdict (tapeTable B (worldTape w) T)
        (roTable KR (worldRO w) g)) = true
    · simp only [outD] at hG
      simp only [outD, hG, ↓reduceIte, subD, subextractor, pure_bind]
      exact EvalDistEq.refl _
    · simp only [outD] at hG
      simp only [outD, hG, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact EvalDistEq.refl _

/-- One child of a step, against complete tables. -/
private theorem child_eager {n : ℕ} {ix : Fin n → Fin μ} {k : Fin n → ℕ}
    (hIH : NodeEager prover index verdict B KR n ix k) (r : Fin μ) (i : D) (c : C) {γ : Type}
    (Kc : Option (TableTree (α × (Fin μ → C) × Bool)) → (policy D C).World × ℕ → ProbComp γ)
    (Fc : Option (TableTree (α × (Fin μ → C) × Bool)) → ((p : ℕ × ℕ) → Fin (p.1 + 1)) →
      (D → C) → ℕ → ProbComp γ)
    (hKc : ∀ o w m, Kc o (w, m) =ᵈ (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let g ← $ᵗ (KR → C)
      Fc o (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g) m))
    (hFc : ∀ o Tf Gf x, Fc o Tf (Function.update Gf i x) = Fc o Tf Gf)
    (w : (policy D C).World) (m : ℕ) :
    ((lazyChild prover index verdict (lazyNode prover index verdict n ix k) r i c).run (w, m) >>=
        fun p => Kc p.1 p.2) =ᵈ (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let g ← $ᵗ (KR → C)
      (chargedChild (fun c => stepChild (subD prover index verdict (tapeTable B (worldTape w) T)
          n ix k) (fun Gf => index (outD prover index verdict (tapeTable B (worldTape w) T) Gf).1 r)
          1 (Function.update (roTable KR (worldRO w) g) i c) i) c).run m >>= fun p =>
        Fc p.1 (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g) p.2) := by
  have h := hIH γ (fun y => decide (index y.1 r = i)) (fun _ z s => Kc z s)
    (fun _ z Tf Gf m => Fc z Tf Gf m) (fun _ z w m => hKc z w m)
    (mkWorld (worldTape w) ((worldRO w).cacheQuery i c)) m
  simp only [worldTape_mkWorld, worldRO_mkWorld, roTable_cacheQuery, hFc,
    decide_eq_true_eq] at h
  refine EvalDistEq.trans ?_ (h.trans ?_)
  · simp only [lazyChild, StateT.run_bind, reprogram_run, pure_bind, bind_assoc]
    exact EvalDistEq.refl _
  · refine EvalDistEq.bind_right _ fun T => EvalDistEq.bind_right _ fun g => ?_
    simp only [chargedChild, StateT.run_mk, bind_map_left, stepChild]
    exact EvalDistEq.refl _

/-- The children of a step, against complete tables. -/
private theorem collect_eager {n : ℕ} {ix : Fin n → Fin μ} {k : Fin n → ℕ}
    (hIH : NodeEager prover index verdict B KR n ix k) (r : Fin μ) (i : D) {γ : Type}
    (len : ℕ) : ∀ (r' : ℕ) (pool : List C), pool.length = len →
    ∀ (Kc : List (TableTree (α × (Fin μ → C) × Bool)) → (policy D C).World × ℕ → ProbComp γ)
      (Fc : List (TableTree (α × (Fin μ → C) × Bool)) → ((p : ℕ × ℕ) → Fin (p.1 + 1)) →
        (D → C) → ℕ → ProbComp γ),
    (∀ l w m, Kc l (w, m) =ᵈ (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let g ← $ᵗ (KR → C)
      Fc l (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g) m)) →
    (∀ l Tf Gf x, Fc l Tf (Function.update Gf i x) = Fc l Tf Gf) →
    ∀ w m, ((collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
        (lazyChild prover index verdict (lazyNode prover index verdict n ix k) r i) r' pool).run
          (w, m) >>= fun q => Kc q.1 q.2) =ᵈ (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let g ← $ᵗ (KR → C)
      (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
        (chargedChild fun c => stepChild (subD prover index verdict (tapeTable B (worldTape w) T)
          n ix k) (fun Gf => index (outD prover index verdict (tapeTable B (worldTape w) T) Gf).1 r)
          1 (Function.update (roTable KR (worldRO w) g) i c) i) r' pool).run m >>= fun q =>
        Fc q.1 (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g) q.2) := by
  induction len with
  | zero =>
      intro r' pool hp Kc Fc hKc _ w m
      obtain rfl := List.length_eq_zero_iff.mp hp
      simp only [collectChildren_nil, StateT.run_pure, pure_bind]
      exact hKc [] w m
  | succ len ih =>
      intro r' pool hp Kc Fc hKc hFc w m
      cases r' with
      | zero =>
          simp only [collectChildren_zero, StateT.run_pure, pure_bind]
          exact hKc [] w m
      | succ r' =>
          cases pool with
          | nil => simp at hp
          | cons c₀ cs =>
              simp only [collectChildren_cons_elim, StateT.run_bind, StateT.run_lift, bind_assoc,
                pure_bind]
              refine EvalDistEq.trans ?_ ((EvalDistEq.bind_right _ fun _ =>
                OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
                  (OracleComp.EvalDistEq.bind_bind_swap _ _ _)).symm
              refine EvalDistEq.bind_right _ fun j => ?_
              have hj : (j : ℕ) < (c₀ :: cs).length := by simpa using j.isLt
              have hlen : ((c₀ :: cs).eraseIdx j).length = len := by
                rw [List.length_eraseIdx_of_lt hj]
                simp only [List.length_cons] at hp ⊢
                omega
              refine child_eager prover index verdict B KR hIH r i _
                (fun o s => (Option.elim o
                  (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
                    (lazyChild prover index verdict (lazyNode prover index verdict n ix k) r i)
                    (r' + 1) ((c₀ :: cs).eraseIdx j))
                  fun x => (x :: ·) <$> collectChildren
                    (fun n => StateT.lift (ProbComp.uniformFin n))
                    (lazyChild prover index verdict (lazyNode prover index verdict n ix k) r i)
                    r' ((c₀ :: cs).eraseIdx j)).run s >>= fun q => Kc q.1 q.2)
                (fun o Tf Gf m' => (Option.elim o
                  (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
                    (chargedChild fun c => stepChild (subD prover index verdict Tf n ix k)
                      (fun Gf => index (outD prover index verdict Tf Gf).1 r) 1
                      (Function.update Gf i c) i) (r' + 1) ((c₀ :: cs).eraseIdx j))
                  fun x => (x :: ·) <$> collectChildren
                    (fun n => StateT.lift (ProbComp.uniformFin n))
                    (chargedChild fun c => stepChild (subD prover index verdict Tf n ix k)
                      (fun Gf => index (outD prover index verdict Tf Gf).1 r) 1
                      (Function.update Gf i c) i) r' ((c₀ :: cs).eraseIdx j)).run m' >>=
                  fun q => Fc q.1 Tf Gf q.2)
                (fun o w' m' => ?_) (fun o Tf Gf x => ?_) w m
              · cases o with
                | none => exact ih (r' + 1) _ hlen Kc Fc hKc hFc w' m'
                | some x =>
                    simp only [Option.elim, StateT.run_map, bind_map_left]
                    exact ih r' _ hlen (fun l => Kc (x :: l)) (fun l => Fc (x :: l))
                      (fun l => hKc (x :: l)) (fun l => hFc (x :: l)) w' m'
              · cases o <;> simp only [Option.elim, Function.update_idem, hFc]

private theorem nodeEager (hB : IsTotalQueryBound (afkRun prover index verdict) B)
    (hq : AllQueriesSatisfy (afkRun prover index verdict) (Sum.elim (· ≤ B) (· ∈ KR))) :
    ∀ (n : ℕ) (ix : Fin n → Fin μ) (k : Fin n → ℕ),
    NodeEager prover index verdict B KR n ix k := by
  intro n
  induction n with
  | zero => exact nodeEager_zero prover index verdict B KR hB hq
  | succ n ih =>
      intro ix k γ G K F hK w m
      have hIH := ih (fun i => ix i.succ) (fun i => k i.succ)
      let K1 : α × (Fin μ → C) × Bool → Option (TableTree (α × (Fin μ → C) × Bool)) →
          (policy D C).World × ℕ → ProbComp γ := fun y z s =>
        (lazyStep prover index verdict
          (lazyNode prover index verdict n (fun i => ix i.succ) (fun i => k i.succ)) (ix 0) (k 0)
          y z).run s >>= fun q => K y q.1 q.2
      let F1 : α × (Fin μ → C) × Bool → Option (TableTree (α × (Fin μ → C) × Bool)) →
          ((p : ℕ × ℕ) → Fin (p.1 + 1)) → (D → C) → ℕ → ProbComp γ := fun y z Tf Gf m' =>
        Option.elim z (F y none Tf Gf m') fun t =>
          (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
            (chargedChild fun c => stepChild
              (subD prover index verdict Tf n (fun i => ix i.succ) (fun i => k i.succ))
              (fun Gf => index (outD prover index verdict Tf Gf).1 (ix 0)) 1
              (Function.update Gf (index y.1 (ix 0)) c) (index y.1 (ix 0))) (k 0 - 1)
            ((challengePool C).erase (y.2.1 (ix 0)))).run m' >>= fun q =>
          F y (if q.1.length = k 0 - 1 then some (.node y (t :: q.1)) else none) Tf
            (Function.update Gf (index y.1 (ix 0)) (y.2.1 (ix 0))) q.2
      have hK1 : ∀ y z w m, K1 y z (w, m) =ᵈ (do
          let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
          let g ← $ᵗ (KR → C)
          F1 y z (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g) m) := by
        intro y z w' m'
        cases z with
        | none =>
            simp only [K1, F1, lazyStep, StateT.run_pure, pure_bind, Option.elim]
            exact hK y none w' m'
        | some t =>
            simp only [K1, F1, lazyStep, StateT.run_bind, bind_assoc, reprogram_run, pure_bind,
              StateT.run_pure, Option.elim]
            refine collect_eager prover index verdict B KR hIH (ix 0) (index y.1 (ix 0))
              _ (k 0 - 1) _ rfl
              (fun l s => K y (if l.length = k 0 - 1 then some (.node y (t :: l)) else none)
                (mkWorld (worldTape s.1) ((worldRO s.1).cacheQuery (index y.1 (ix 0))
                  (y.2.1 (ix 0))), s.2))
              (fun l Tf Gf m'' => F y (if l.length = k 0 - 1 then some (.node y (t :: l))
                else none) Tf (Function.update Gf (index y.1 (ix 0)) (y.2.1 (ix 0))) m'')
              (fun l w'' m'' => ?_) (fun l Tf Gf x => by simp only [Function.update_idem]) w' m'
            have := hK y (if l.length = k 0 - 1 then some (.node y (t :: l)) else none)
              (mkWorld (worldTape w'') ((worldRO w'').cacheQuery (index y.1 (ix 0))
                (y.2.1 (ix 0)))) m''
            simpa only [worldTape_mkWorld, worldRO_mkWorld, roTable_cacheQuery] using this
      have e1 : ((((policy D C).rerun (fun _ : Unit => afkRun prover index verdict) ()).run
          (w, m)) >>= fun p =>
            (if G p.1 then lazyNode prover index verdict (n + 1) ix k p.1 else pure none).run
              p.2 >>= fun q => K p.1 q.1 q.2) =
          ((((policy D C).rerun (fun _ : Unit => afkRun prover index verdict) ()).run
            (w, m)) >>= fun p =>
            (if G p.1 then lazyNode prover index verdict n (fun i => ix i.succ)
              (fun i => k i.succ) p.1 else pure none).run p.2 >>= fun q => K1 p.1 q.1 q.2) := by
        refine bind_congr fun p => ?_
        by_cases hG : G p.1 = true
        · simp only [hG, ↓reduceIte, lazyNode, StateT.run_bind, bind_assoc, K1]
        · simp only [hG, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, K1,
            lazyStep]
      rw [e1]
      refine (hIH γ G K1 F1 hK1 w m).trans
        (EvalDistEq.bind_right _ fun T => EvalDistEq.bind_right _ fun g => ?_)
      set Tf := tapeTable B (worldTape w) T
      set Gf := roTable KR (worldRO w) g
      have hy : (outD prover index verdict Tf Gf).2.1 (ix 0) =
          Gf (index (outD prover index verdict Tf Gf).1 (ix 0)) := by
        simp only [outD, evalOn_afkRun]
      by_cases hG : G (outD prover index verdict Tf Gf) = true
      · simp only [hG, ↓reduceIte]
        have key : (subD prover index verdict Tf n (fun i => ix i.succ) (fun i => k i.succ) Gf >>=
            fun z => F1 (outD prover index verdict Tf Gf) z.1 Tf Gf (m + z.2)) =
            (subD prover index verdict Tf (n + 1) ix k Gf >>= fun z =>
              F (outD prover index verdict Tf Gf) z.1 Tf Gf (m + z.2)) := by
          simp only [subD, subextractor, subextractorStep, bind_map_left, bind_assoc]
          refine bind_congr fun z => ?_
          rcases z with ⟨_ | t, s⟩
          · simp [F1]
          · simp only [F1, Option.elim, subD, bind_assoc, pure_bind]
            rw [hy]
            rw [Function.update_eq_self]
            rw [collectChildren_run_add, bind_map_left]
            refine bind_congr fun q => ?_
            simp only [Option.map]
            split_ifs <;> rfl
        rw [key]
      · simp only [hG, Bool.false_eq_true, ↓reduceIte]
        simp only [pure_bind, F1, Option.elim]
        exact EvalDistEq.refl _

/-- The lazy extractor, followed by any continuation, has the law of the subextractor over
uniform tables extending the empty caches. -/
private theorem lazyExtractor_eager_full
    (hB : IsTotalQueryBound (afkRun prover index verdict) B)
    (hq : AllQueriesSatisfy (afkRun prover index verdict) (Sum.elim (· ≤ B) (· ∈ KR)))
    (n : ℕ) (ix : Fin n → Fin μ) (k : Fin n → ℕ) {γ : Type}
    (K0 : Option (TableTree (α × (Fin μ → C) × Bool)) × ℕ → ProbComp γ) :
    (lazyExtractor prover index verdict n ix k >>= K0) =ᵈ (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let g ← $ᵗ (KR → C)
      subD prover index verdict (tapeTable B ∅ T) n ix k (roTable KR ∅ g) >>= K0) := by
  have h := nodeEager prover index verdict B KR hB hq n ix k γ (fun _ => true)
    (fun _ z s => K0 (z, s.2)) (fun _ z _ _ m => K0 (z, m))
    (fun _ _ _ _ => eqd_bind_tables B KR _) (policy D C).empty 0
  simp only [worldTape_empty, worldRO_empty, ↓reduceIte, zero_add] at h
  simp only [lazyExtractor, lazySubextractor, bind_map_left, StateT.run_bind, bind_assoc]
  exact h

end Eager

section Tables

variable (B : ℕ) (KR : Finset D)

/-- The subextractor over complete oracle tables extending the empty cache is the subextractor
over tables on the key set, with the tables mapped to runs of `A`. -/
private theorem subD_eq {n : ℕ} (ix : Fin n → Fin μ) (k : Fin n → ℕ)
    (T : (p : boxKeys B) → Fin (p.1.1 + 1)) (idx : Fin n → (KR → C) → KR)
    (hidx : ∀ i g, (idx i g : D) = index (tapeOut prover index verdict B KR T g).1 (ix i))
    (g : KR → C) :
    subD prover index verdict (tapeTable B ∅ T) n ix k (roTable KR ∅ g) =
      (fun z => (z.1.map (TableTree.map (tapeOut prover index verdict B KR T)), z.2)) <$>
        subextractor (acceptRun (accOf prover index verdict B KR T)) TableTree.node n idx k g := by
  unfold subD
  exact subextractor_map (roTable KR ∅) Subtype.val Subtype.val_injective
    (TableTree.map (tapeOut prover index verdict B KR T)) _ _ _ _
    (fun g => by
      simp only [acceptRun, accOf, tapeOut, outD, map_pure]
      split_ifs with h <;> simp [h, tapeOut])
    (fun g ws => by simp only [TableTree.map_node]; rfl)
    (fun g r c => roTable_update_key KR g r.1 r.2 c)
    (fun g r => by
      change tableExtending ∅ (keyTable KR g) r.1 = g r
      rw [tableExtending_empty]
      simp [keyTable])
    n _ idx k (fun i g => (hidx i g).symm) g

/-- The subextractor over complete oracle tables has the success and cost of the subextractor
over tables on the key set with one acceptance test per table. -/
private theorem subD_isSome
    (hq : AllQueriesSatisfy (afkRun prover index verdict) (Sum.elim (· ≤ B) (· ∈ KR)))
    {n : ℕ} (ix : Fin n → Fin μ) (k : Fin n → ℕ) (T : (p : boxKeys B) → Fin (p.1.1 + 1))
    (g : KR → C) :
    (fun z => (z.1.isSome, z.2)) <$>
        subD prover index verdict (tapeTable B ∅ T) n ix k (roTable KR ∅ g) =
      (fun z => (z.1.isSome, z.2)) <$> subextractor (baseU prover index verdict B KR T)
        (fun _ _ => ()) n (idxK prover index verdict B KR hq ix T) k g := by
  have hU : subextractor (baseU prover index verdict B KR T) (fun _ _ => ()) n
      (idxK prover index verdict B KR hq ix T) k g =
      (fun z => (z.1.map fun _ => (), z.2)) <$> subextractor
        (acceptRun (accOf prover index verdict B KR T)) TableTree.node n
        (idxK prover index verdict B KR hq ix T) k g :=
    subextractor_map id id Function.injective_id (fun _ => ()) _ _ _ _
      (fun g => by
        simp only [baseU, acceptRun, map_pure, id]
        split_ifs <;> rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) n _ _ k (fun _ _ => rfl) g
  rw [subD_eq prover index verdict B KR ix k T (idxK prover index verdict B KR hq ix T)
    (fun _ _ => rfl) g, hU]
  simp only [Functor.map_map, Option.isSome_map]

end Tables

/-- **The lazy extractor against uniform tables.** If every query of `A` stays in the box `B` of
tape positions and the key set `KR`, the lazy extractor has the law of the subextractor over a
uniform oracle table on `KR` with one acceptance test per table, for a uniform private tape, with
each table mapped to the run of `A` against it. -/
theorem lazyExtractor_eqd (B : ℕ) (KR : Finset D)
    [SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1))]
    (hB : IsTotalQueryBound (afkRun prover index verdict) B)
    (hq : AllQueriesSatisfy (afkRun prover index verdict) (Sum.elim (· ≤ B) (· ∈ KR)))
    (d : KR) {n : ℕ} (ix : Fin n → Fin μ) (k : Fin n → ℕ) :
    lazyExtractor prover index verdict n ix k =ᵈ (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let g ← $ᵗ (KR → C)
      (fun z : Option (TableTree (KR → C)) × ℕ =>
          (z.1.map (TableTree.map (tapeOut prover index verdict B KR T)), z.2)) <$>
        subextractor (acceptRun (accOf prover index verdict B KR T)) TableTree.node n
          (idxOf prover index verdict B KR d ix T) k g) := by
  have h := lazyExtractor_eager_full prover index verdict B KR hB hq n ix k pure
  simp only [bind_pure] at h
  refine h.trans (EvalDistEq.bind_right _ fun T => EvalDistEq.bind_right _ fun g => ?_)
  rw [subD_eq prover index verdict B KR ix k T (idxOf prover index verdict B KR d ix T)
    (val_idxOf prover index verdict B KR hq d ix T) g]

/-- **The table-level part of AFK, Proposition 1**, for the lazy extractor. Every success is a tree
of runs of `A` against a private tape `T` whose oracle tables on `KR` form a
`(k 0, …, k (n - 1))`-tree of accepted tables. -/
theorem lazyExtractor_sound (B : ℕ) (KR : Finset D)
    (hB : IsTotalQueryBound (afkRun prover index verdict) B)
    (hq : AllQueriesSatisfy (afkRun prover index verdict) (Sum.elim (· ≤ B) (· ∈ KR)))
    (d : KR) {n : ℕ} (ix : Fin n → Fin μ) (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i)
    (z : Option (TableTree (α × (Fin μ → C) × Bool)) × ℕ)
    (hz : z ∈ support (lazyExtractor prover index verdict n ix k))
    (t : TableTree (α × (Fin μ → C) × Bool)) (ht : z.1 = some t) :
    ∃ (T : (p : boxKeys B) → Fin (p.1.1 + 1)) (t' : TableTree (KR → C)),
      t = t'.map (tapeOut prover index verdict B KR T) ∧
        TableTree.Accepting (accOf prover index verdict B KR T) n
          (idxOf prover index verdict B KR d ix T) k t' := by
  let : SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1)) := SampleableType.piOfFintype _
  rw [support_eq_of_evalDistEq (lazyExtractor_eqd prover index verdict B KR hB hq d ix k)] at hz
  simp only [mem_support_bind_iff, support_map, Set.mem_image] at hz
  obtain ⟨T, -, g, -, z', hz', rfl⟩ := hz
  obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.1 ht
  exact ⟨T, t', rfl, (subextractor_sound _ _ k hk g z' hz' t' ht').2⟩

/-- **Proposition 2, success** (AFK), for the lazy extractor. For a prover making at most `Q`
random-oracle queries and thresholds `1 ≤ k i ≤ N`, the acceptance probability of `A` under the
honest semantics (a lazily sampled random oracle and fresh private coins) is at most
`(Q + 1)·κ + (1 − κ)·Pr[the lazy extractor succeeds]`, for `κ = 1 − ∏ᵢ (1 − (k i − 1)/N)`. -/
theorem lazyExtractor_success [Fintype C] {n : ℕ} (ix : Fin n → Fin μ) (k : Fin n → ℕ)
    (hk : ∀ i, 1 ≤ k i ∧ k i ≤ Fintype.card C) (Q : ℕ)
    (hQ : IsQueryBoundP prover (· matches .inr _) Q) :
    Pr{let z ← (simulateQ (QueryImpl.parallelStateT (coins (S := Unit)) (D →ₒ C).randomOracle)
        (afkRun prover index verdict)).run' ((), ∅)}[z.2.2 = true] ≤
      (Q + 1) * thresholdError (fun _ : Fin n => C) k +
        (1 - thresholdError (fun _ : Fin n => C) k) *
          Pr{let z ← lazyExtractor prover index verdict n ix k}[z.1.isSome] := by
  obtain ⟨B, KR, hB, hq⟩ := exists_box_keys (afkRun prover index verdict)
  let : SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1)) := SampleableType.piOfFintype _
  let : MeasurableSpace ((p : boxKeys B) → Fin (p.1.1 + 1)) := ⊤
  set κ := thresholdError (fun _ : Fin n => C) k
  have hfind := lazyExtractor_eager_full prover index verdict B KR hB hq n ix k
    (fun z => (pure (z.1.isSome, z.2) : ProbComp (Bool × ℕ)))
  have hA : ∀ T, prEvent ($ᵗ (KR → C) >>= fun g =>
      (pure (accOf prover index verdict B KR T g = true) : ProbComp Prop)) =
      Pr{let j ← $ᵗ (KR → C); let z ← baseU prover index verdict B KR T j}[z.1.isSome] := by
    intro T
    congr 1
    refine bind_congr fun g => ?_
    simp only [baseU, map_pure]
    cases accOf prover index verdict B KR T g <;> simp
  have hPr : Pr{let z ← lazyExtractor prover index verdict n ix k}[z.1.isSome] =
      ∫⁻ T, Pr{let j ← $ᵗ (KR → C); let z ← (subextractor (baseU prover index verdict B KR T)
        (fun _ _ => ()) n (idxK prover index verdict B KR hq ix T) k j)}[z.1.isSome]
        ∂𝒟[$ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))] := by
    have hf := hfind.prEvent_eq (fun z : Bool × ℕ => z.1 = true)
    rw [prEvent_bind_eq_lintegral_of_discrete ($ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1)))] at hf
    have e1 : Pr{let z ← lazyExtractor prover index verdict n ix k}[z.1.isSome] =
        prEvent ((fun z : Bool × ℕ => z.1 = true) <$> (lazyExtractor prover index verdict n ix k >>=
          fun z => (pure (z.1.isSome, z.2) : ProbComp (Bool × ℕ)))) := by
      simp
    rw [e1, hf]
    refine lintegral_congr fun T => ?_
    have hg : ∀ g, (subD prover index verdict (tapeTable B ∅ T) n ix k (roTable KR ∅ g) >>=
        fun z => (pure (z.1.isSome, z.2) : ProbComp (Bool × ℕ))) =
        (fun z => (z.1.isSome, z.2)) <$> subextractor (baseU prover index verdict B KR T)
          (fun _ _ => ()) n (idxK prover index verdict B KR hq ix T) k g := fun g => by
      rw [← subD_isSome prover index verdict B KR hq ix k T g, map_eq_bind_pure_comp]
      rfl
    simp only [hg, map_bind, Functor.map_map]
  rw [acceptance_eager prover index verdict B KR hB hq, prEvent_bind_of_discrete, hPr]
  refine (lintegral_mono fun T => (hA T).trans_le (subextractor_success
    (baseU prover index verdict B KR T) (fun _ _ => ()) (idxK prover index verdict B KR hq ix T)
    k hk Q (keysOf prover B KR T) (card_keysOf prover B KR Q hQ T)
    fun i g g' h => idxK_local prover index verdict B KR hq ix T i g g' h)).trans_eq ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ Measurable.of_discrete]

/-- **Proposition 2, cost** (AFK), for the lazy extractor. For a prover making at most `Q`
random-oracle queries and positive thresholds, the expected number of runs of `A` is at most
`K + Q·(K − 1)` for `K = ∏ᵢ k i`. -/
theorem lazyExtractor_expectedCalls_le {n : ℕ} (ix : Fin n → Fin μ) (k : Fin n → ℕ)
    (hk : ∀ i, 1 ≤ k i) (Q : ℕ) (hQ : IsQueryBoundP prover (· matches .inr _) Q) :
    expectedCalls (lazyExtractor prover index verdict n ix k) ≤
      ((∏ i, k i : ℕ) : ℝ≥0∞) + Q * ((∏ i, k i) - 1 : ℕ) := by
  obtain ⟨B, KR, hB, hq⟩ := exists_box_keys (afkRun prover index verdict)
  let : SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1)) := SampleableType.piOfFintype _
  let : MeasurableSpace ((p : boxKeys B) → Fin (p.1.1 + 1)) := ⊤
  let : MeasurableSpace (KR → C) := ⊤
  have hfind := lazyExtractor_eager_full prover index verdict B KR hB hq n ix k
    (fun z => (pure z.2 : ProbComp ℕ))
  have hbase : ∀ T, expectedCalls ($ᵗ (KR → C) >>= baseU prover index verdict B KR T) = 1 := by
    intro T
    rw [expectedCalls_bind]
    simp only [baseU, expectedCalls_pure, Nat.cast_one, lintegral_const, measure_univ, mul_one]
  calc expectedCalls (lazyExtractor prover index verdict n ix k)
      = expectedCalls (do
          let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
          let g ← $ᵗ (KR → C)
          subD prover index verdict (tapeTable B ∅ T) n ix k (roTable KR ∅ g)) := by
        refine expectedCalls_congr_snd ?_
        simpa only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def] using hfind
    _ = ∫⁻ T, expectedCalls (do
          let g ← $ᵗ (KR → C)
          subD prover index verdict (tapeTable B ∅ T) n ix k (roTable KR ∅ g))
          ∂𝒟[$ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))] := expectedCalls_bind _ _
    _ = ∫⁻ T, expectedCalls ($ᵗ (KR → C) >>= subextractor (baseU prover index verdict B KR T)
          (fun _ _ => ()) n (idxK prover index verdict B KR hq ix T) k)
          ∂𝒟[$ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))] := by
        refine lintegral_congr fun T => expectedCalls_congr_snd ?_
        have hg : ∀ g, Prod.snd <$> subD prover index verdict (tapeTable B ∅ T) n ix k
            (roTable KR ∅ g) = Prod.snd <$> subextractor (baseU prover index verdict B KR T)
              (fun _ _ => ()) n (idxK prover index verdict B KR hq ix T) k g := fun g => by
          have := congrArg (fun x => Prod.snd <$> x)
            (subD_isSome prover index verdict B KR hq ix k T g)
          simpa only [Functor.map_map, Function.comp_def] using this
        simp only [map_bind, hg]
        exact EvalDistEq.refl _
    _ ≤ ∫⁻ T, (((∏ i, k i : ℕ) : ℝ≥0∞) *
          expectedCalls ($ᵗ (KR → C) >>= baseU prover index verdict B KR T) +
            Q * ((∏ i, k i) - 1 : ℕ)) ∂𝒟[$ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))] :=
        lintegral_mono fun T => subextractor_expectedCalls_le (baseU prover index verdict B KR T)
          (fun _ _ => ()) (idxK prover index verdict B KR hq ix T) k hk Q (keysOf prover B KR T)
          (card_keysOf prover B KR Q hQ T)
          fun i g g' h => idxK_local prover index verdict B KR hq ix T i g g' h
    _ = ((∏ i, k i : ℕ) : ℝ≥0∞) + Q * ((∏ i, k i) - 1 : ℕ) := by
        simp only [hbase, mul_one]
        rw [lintegral_const, measure_univ, mul_one]

end Lazy

end Rewinding
