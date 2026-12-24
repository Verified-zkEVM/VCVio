/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.PRF
public import VCVio.OracleComp.SimSemantics.StateT.StateSeparating
import VCVio.OracleComp.QueryTracking.QueryBound.Weighted
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-!
# A single-key reduction for adaptively chosen names

A client queries pairs of names and inputs. Each name has an independent key, drawn on first
use, and the client can choose the next name from the answers so far. Neither names nor inputs
need to be finite. The ideal world answers from one random function on pairs. There is no
corruption: the client never learns a key.

The advantage is at most the sum of the single-key advantages of explicit reductions, one for each
distinct name used along a branch. Each hybrid answers one more name with a lazy random function.
The reduction forwards the calls under the next new name to its challenge and draws keys for the
names after it.

For a family of `m` keys fixed in advance this is the multi-oracle family of Bellare, Canetti and
Krawczyk [BCK96], whose Lemma 3.3 bounds the advantage by `m` times that of one key. Here the
number of names used takes the place of `m`, and a finite family is a special case
(`PRFScheme.prfAdvantage_multiKey`).

## Main definitions

* `PRFScheme.firstUseImpl`: the real world, one key per name, drawn on first use.
* `PRFScheme.firstUseAdvantage`: the advantage against a random function on pairs.
* `PRFScheme.UsesNames`: a bound on the number of distinct names along every branch.
* `PRFScheme.firstUseStep`: the single-key adversary for one position in order of first use.

## Main statements

* `PRFScheme.firstUse_advantage_le_sum`: the advantage is at most the sum over the names used.
* `PRFScheme.firstUseStep_bound`: each reduction keeps the budget of candidate calls.
* `PRFScheme.prfAdvantage_multiKey`: for finitely many names the advantage is that of
  `PRFScheme.multiKey`, which draws every key in advance.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace PRFScheme

variable {N K D R X : Type}
variable (prf : PRFScheme K D R)

/-! ## The real world and the two handlers of a hybrid step

Each handler forwards private coins and answers the calls to the candidate function. -/

section Handlers

/-- A handler that forwards each coin forwards every private computation. -/
private theorem simulateQ_liftM_of_coin {Y S α : Type}
    {h : QueryImpl.Stateful (PRFOracleSpec Y R) (PRFOracleSpec X R) S}
    (hc : ∀ i, h (.inl i) =
      liftM (liftM ((PRFOracleSpec Y R).query (.inl i)) : OracleComp (PRFOracleSpec Y R) _))
    (p : ProbComp α) :
    simulateQ h (liftM p : OracleComp (PRFOracleSpec X R) α) =
      liftM (liftM p : OracleComp (PRFOracleSpec Y R) α) := by
  induction p using OracleComp.inductionOn with
  | pure => simp
  | query_bind i f ih =>
    simp only [liftM_bind, simulateQ_bind, ih]
    exact congrArg (· >>= _)
      ((simulateQ_spec_query (spec := PRFOracleSpec X R) h (.inl i)).trans (hc i))

variable [DecidableEq N]

/-- Answer a call under a name with that name's key. The key is drawn on the first call under the
name and kept in the state for later ones. -/
@[expose] def firstUseImpl :
    QueryImpl.Stateful unifSpec (PRFOracleSpec (N × D) R) (N →ₒ K).QueryCache :=
  let keys : QueryImpl (N →ₒ K) ProbComp := ⟨fun _ => prf.keygen⟩
  let calls : QueryImpl ((N × D) →ₒ R) (StateT (N →ₒ K).QueryCache ProbComp) :=
    ⟨fun x => (prf.eval · x.2) <$> keys.withCaching x.1⟩
  unifSpec.passthrough + calls

@[simp] theorem firstUseImpl_apply_inl (i : ℕ) :
    prf.firstUseImpl (N := N) (.inl i) = liftM (liftM (unifSpec.query i) : ProbComp _) := rfl

@[simp] theorem firstUseImpl_apply_inr (x : N × D) :
    prf.firstUseImpl (.inr x) = (prf.eval · x.2) <$>
      (⟨fun _ => prf.keygen⟩ : QueryImpl (N →ₒ K) ProbComp).withCaching x.1 := rfl

@[simp] theorem simulateQ_firstUseImpl_liftM {α : Type} (p : ProbComp α) :
    simulateQ (prf.firstUseImpl (N := N)) (liftM p : OracleComp (PRFOracleSpec (N × D) R) α) =
      liftM p := by
  simp [firstUseImpl, QueryImpl.simulateQ_add_liftM_left]

/-- Forward the calls under the first name to a single-key challenge, and draw keys for the other
names as `firstUseImpl` does. The state holds the first name and the keys of the others. -/
@[expose] def firstUseChallengeImpl :
    QueryImpl.Stateful (PRFOracleSpec D R) (PRFOracleSpec (N × D) R)
      (Option N × (N →ₒ K).QueryCache) :=
  let calls : QueryImpl ((N × D) →ₒ R)
      (StateT (Option N × (N →ₒ K).QueryCache) (OracleComp (PRFOracleSpec D R))) :=
    ⟨fun x => StateT.mk fun s =>
      let n := s.1.getD x.1
      if x.1 = n then (fun r => (r, some n, s.2)) <$> functionQuery x.2
      else (fun z => (z.1, some n, z.2)) <$>
        liftM ((prf.firstUseImpl (.inr x)).run s.2)⟩
  unifSpec.passthrough + calls

@[simp] theorem firstUseChallengeImpl_apply_inl (i : ℕ) :
    prf.firstUseChallengeImpl (N := N) (.inl i) =
      liftM (liftM ((PRFOracleSpec D R).query (.inl i)) : OracleComp (PRFOracleSpec D R) _) := rfl

@[simp] theorem firstUseChallengeImpl_apply_inr (x : N × D) :
    prf.firstUseChallengeImpl (.inr x) = StateT.mk fun s =>
      if x.1 = s.1.getD x.1 then
        (fun r => (r, some (s.1.getD x.1), s.2)) <$> functionQuery x.2
      else (fun z => (z.1, some (s.1.getD x.1), z.2)) <$>
        liftM ((prf.firstUseImpl (.inr x)).run s.2) := rfl

@[simp] theorem simulateQ_firstUseChallengeImpl_liftM {α : Type} (p : ProbComp α) :
    simulateQ (prf.firstUseChallengeImpl (N := N))
        (liftM p : OracleComp (PRFOracleSpec (N × D) R) α) =
      liftM (liftM p : OracleComp (PRFOracleSpec D R) α) :=
  simulateQ_liftM_of_coin prf.firstUseChallengeImpl_apply_inl p

/-- Answer the calls under the first name with a lazy random function, and forward the calls under
the other names. The state holds the first name and the answers given under it. -/
@[expose] def firstUseIdealImpl [DecidableEq D] [SampleableType R] :
    QueryImpl.Stateful (PRFOracleSpec (N × D) R) (PRFOracleSpec (N × D) R)
      (Option N × (D →ₒ R).QueryCache) :=
  let calls : QueryImpl ((N × D) →ₒ R)
      (StateT (Option N × (D →ₒ R).QueryCache) (OracleComp (PRFOracleSpec (N × D) R))) :=
    ⟨fun x => StateT.mk fun s =>
      let n := s.1.getD x.1
      if x.1 = n then (fun z => (z.1, some n, z.2)) <$>
        liftM (((D →ₒ R).randomOracle x.2).run s.2)
      else (fun r => (r, some n, s.2)) <$> functionQuery x⟩
  unifSpec.passthrough + calls

@[simp] theorem firstUseIdealImpl_apply_inl [DecidableEq D] [SampleableType R] (i : ℕ) :
    firstUseIdealImpl (N := N) (D := D) (R := R) (.inl i) =
      liftM (liftM ((PRFOracleSpec (N × D) R).query (.inl i)) :
        OracleComp (PRFOracleSpec (N × D) R) _) := rfl

@[simp] theorem firstUseIdealImpl_apply_inr [DecidableEq D] [SampleableType R] (x : N × D) :
    firstUseIdealImpl (R := R) (.inr x) = StateT.mk fun s =>
      if x.1 = s.1.getD x.1 then (fun z => (z.1, some (s.1.getD x.1), z.2)) <$>
        liftM (((D →ₒ R).randomOracle x.2).run s.2)
      else (fun r => (r, some (s.1.getD x.1), s.2)) <$> functionQuery x := rfl

@[simp] theorem simulateQ_firstUseIdealImpl_liftM [DecidableEq D] [SampleableType R] {α : Type}
    (p : ProbComp α) :
    simulateQ (firstUseIdealImpl (N := N)) (liftM p : OracleComp (PRFOracleSpec (N × D) R) α) =
      liftM (liftM p : OracleComp (PRFOracleSpec (N × D) R) α) :=
  simulateQ_liftM_of_coin firstUseIdealImpl_apply_inl p

end Handlers

/-! ## Running a handler one query at a time -/

private theorem run_query {ι S : Type} {σ : OracleSpec ι}
    (h : QueryImpl.Stateful σ (PRFOracleSpec X R) S) (t : (PRFOracleSpec X R).Domain)
    (g : (PRFOracleSpec X R).Range t → PRFAdversary X R) (s : S) :
    h.run s (liftM ((PRFOracleSpec X R).query t) >>= g) =
      (h t).run s >>= fun z => h.run z.2 (g z.1) := by
  simp [QueryImpl.Stateful.run]

private theorem run_coin {ι S : Type} {σ : OracleSpec ι}
    {h : QueryImpl.Stateful σ (PRFOracleSpec X R) S} {i : ℕ} {m : OracleComp σ (Fin (i + 1))}
    (hc : h (.inl i) = liftM m) (g : Fin (i + 1) → OracleComp (PRFOracleSpec X R) Bool) (s : S) :
    h.run s (liftM ((PRFOracleSpec X R).query (.inl i)) >>= g) = m >>= fun u => h.run s (g u) := by
  rw [run_query, hc]
  simp

private theorem run_lift {S α : Type} {h : QueryImpl.Stateful unifSpec (PRFOracleSpec X R) S}
    {p : ProbComp α} (hp : simulateQ h (liftM p : OracleComp (PRFOracleSpec X R) α) = liftM p)
    (g : α → OracleComp (PRFOracleSpec X R) Bool) (s : S) :
    h.run s ((liftM p : OracleComp (PRFOracleSpec X R) α) >>= g) =
      p >>= fun u => h.run s (g u) := by
  simp [QueryImpl.Stateful.run, hp]

/-- The ideal experiment from an arbitrary table of answers. -/
private abbrev ideal [DecidableEq X] [SampleableType R] (t : (X →ₒ R).QueryCache)
    (A : OracleComp (PRFOracleSpec X R) Bool) : ProbComp Bool :=
  QueryImpl.Stateful.run prfIdealQueryImpl t A

private theorem ideal_lift [DecidableEq X] [SampleableType R] {α : Type} (p : ProbComp α)
    (g : α → OracleComp (PRFOracleSpec X R) Bool) (t : (X →ₒ R).QueryCache) :
    ideal t ((liftM p : OracleComp (PRFOracleSpec X R) α) >>= g) = p >>= fun u => ideal t (g u) :=
  run_lift (simulateQ_prfIdealQueryImpl_liftComp p) g t

private theorem ideal_call [DecidableEq X] [SampleableType R] (x : X)
    (g : R → OracleComp (PRFOracleSpec X R) Bool) (t : (X →ₒ R).QueryCache) :
    ideal t (liftM ((PRFOracleSpec X R).query (.inr x)) >>= g) =
      ((X →ₒ R).randomOracle x).run t >>= fun z => ideal z.2 (g z.1) :=
  run_query ..

variable [DecidableEq N] [DecidableEq D] [SampleableType R]

/-! ## The real and ideal sides of a single challenge -/

private theorem step_ideal (A : PRFAdversary (N × D) R)
    (o : Option N) (c : (N →ₒ K).QueryCache) (t : (D →ₒ R).QueryCache) :
    ideal t (prf.firstUseChallengeImpl.run (o, c) A) =
      prf.firstUseImpl.run c (firstUseIdealImpl.run (o, t) A) := by
  induction A using OracleComp.inductionOn generalizing o c t with
  | pure => simp
  | query_bind x g ih =>
    rcases x with i | x
    · rw [run_coin (prf.firstUseChallengeImpl_apply_inl i),
        run_coin (firstUseIdealImpl_apply_inl i), ideal, run_coin rfl,
        run_coin (prf.firstUseImpl_apply_inl i)]
      exact bind_congr fun u => ih u o c t
    · rw [run_query, run_query, firstUseChallengeImpl_apply_inr, firstUseIdealImpl_apply_inr,
        StateT.run_mk, StateT.run_mk]
      split <;> simp only [bind_map_left, ideal_lift, run_lift (prf.simulateQ_firstUseImpl_liftM _)]
      · rw [functionQuery, ideal_call]
        exact bind_congr fun z => ih z.1 _ c z.2
      · rw [functionQuery, run_query]
        exact bind_congr fun z => ih z.1 _ z.2 t

omit [DecidableEq N] [DecidableEq D] [SampleableType R] in
private theorem real_lift {α : Type} (k : K) (p : ProbComp α) :
    simulateQ (prf.prfRealQueryImpl k) (liftM p : OracleComp (PRFOracleSpec D R) α) = p :=
  prf.simulateQ_prfRealQueryImpl_liftComp k p

omit [DecidableEq N] [DecidableEq D] [SampleableType R] in
private theorem real_coin (k : K) (i : ℕ) :
    prf.prfRealQueryImpl (D := D) k (.inl i) = liftM (unifSpec.query i) := rfl

omit [DecidableEq D] [SampleableType R] in
private theorem selected (A : PRFAdversary (N × D) R) (n : N) (k : K) (c : (N →ₒ K).QueryCache) :
    simulateQ (prf.prfRealQueryImpl k) (prf.firstUseChallengeImpl.run (some n, c) A) =
      prf.firstUseImpl.run (c.cacheQuery n k) A := by
  induction A using OracleComp.inductionOn generalizing c with
  | pure => simp
  | query_bind x g ih =>
    rcases x with i | ⟨m, d⟩
    · rw [run_coin (prf.firstUseChallengeImpl_apply_inl i), run_coin (prf.firstUseImpl_apply_inl i)]
      simp [ih, real_coin]
    · rw [run_query, run_query]
      by_cases e : m = n
      · subst m
        simp [ih]
      · cases h : c m <;> simp [e, h, ih, real_lift, QueryCache.cacheQuery_comm c e]

omit [DecidableEq D] [SampleableType R] in
private theorem step_real (A : PRFAdversary (N × D) R) :
    prf.prfRealExperiment (prf.firstUseChallengeImpl.run (none, ∅) A) =ᵈ
      prf.firstUseImpl.run ∅ A := by
  unfold prfRealExperiment
  induction A using OracleComp.inductionOn with
  | pure => simp only [QueryImpl.Stateful.run_pure, simulateQ_pure]; exact EvalDistEq.bind_const _ _
  | query_bind x g ih =>
    rcases x with i | x
    · rw [run_coin (prf.firstUseChallengeImpl_apply_inl i), run_coin (prf.firstUseImpl_apply_inl i)]
      simp only [simulateQ_bind, simulateQ_spec_query, real_coin]
      exact (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ ih)
    · rw [run_query, run_query]
      simp [selected]

/-! ## Splitting one random function into a row and the remaining rows -/

private theorem ideal_selected (A : PRFAdversary (N × D) R) (n : N)
    (c : (D →ₒ R).QueryCache) (e a : ((N × D) →ₒ R).QueryCache)
    (h : ∀ m d, a (m, d) = if m = n then c d else e (m, d)) :
    ideal e (firstUseIdealImpl.run (some n, c) A) = ideal a A := by
  induction A using OracleComp.inductionOn generalizing c e a with
  | pure => simp
  | query_bind x g ih =>
    rcases x with i | ⟨m, d⟩
    · rw [run_coin (firstUseIdealImpl_apply_inl i), ideal, ideal, run_coin rfl, run_coin rfl]
      exact bind_congr fun u => ih u c e a h
    · rw [run_query, firstUseIdealImpl_apply_inr, StateT.run_mk, ideal_call]
      by_cases b : m = n
      · subst m
        simp only [Option.getD_some, ↓reduceIte, bind_map_left, ideal_lift]
        cases u : c d <;>
          simp only [randomOracle.run_eq, h, u, ↓reduceIte, bind_assoc, pure_bind]
        · refine bind_congr fun r => ih r _ _ _ ?_
          intro l y
          by_cases hl : l = n <;> by_cases hy : y = d <;> subst_vars <;> simp [*]
        · exact ih _ _ _ _ h
      · simp only [Option.getD_some, b, ↓reduceIte, bind_map_left, functionQuery]
        rw [ideal_call]
        cases u : e (m, d) <;>
          simp only [randomOracle.run_eq, h, b, u, ↓reduceIte, bind_assoc, pure_bind]
        · refine bind_congr fun r => ih r _ _ _ ?_
          intro l y
          by_cases hl : l = m <;> by_cases hy : y = d <;> subst_vars <;> simp [*]
        · exact ih _ _ _ _ h

private theorem ideal_shift (A : PRFAdversary (N × D) R) :
    ideal ∅ (firstUseIdealImpl.shiftLeft (none, ∅) A) = ideal ∅ A := by
  unfold QueryImpl.Stateful.shiftLeft
  induction A using OracleComp.inductionOn with
  | pure => simp
  | query_bind x g ih =>
    rcases x with i | x
    · rw [run_coin (firstUseIdealImpl_apply_inl i), ideal, ideal, run_coin rfl, run_coin rfl]
      exact bind_congr ih
    · refine .trans (congrArg _ ?_) (ideal_selected _ x.1 ∅ ∅ ∅ (by simp))
      rw [run_query, run_query]
      simp

/-! ## Distinct names along a branch -/

/-- Track the names already queried. Repeated inputs and new arguments to an old name
both leave the set unchanged. -/
@[expose] def recordName (x : unifSpec.Domain ⊕ N × D) (s : Finset N) : Finset N :=
  Sum.elim (fun _ => s) (fun p => insert p.1 s) x

/-- At every prefix, at most `n` distinct names have appeared, starting with `s`.
Private draws do not introduce names. -/
@[expose] def UsesNames (A : OracleComp (PRFOracleSpec (N × D) R) Bool)
    (n : ℕ) (s : Finset N := ∅) : Prop :=
  A.IsQueryBound s (fun x u => (recordName x u).card ≤ n) recordName

section Names
omit [DecidableEq D] [SampleableType R]

private theorem usesNames_query_bind_iff {x : unifSpec.Domain ⊕ N × D}
    {g : (PRFOracleSpec (N × D) R).Range x → OracleComp (PRFOracleSpec (N × D) R) Bool}
    {n : ℕ} {s : Finset N} :
    UsesNames (liftM ((PRFOracleSpec (N × D) R).query x) >>= g) n s ↔
      (recordName x s).card ≤ n ∧ ∀ u, UsesNames (g u) n (recordName x s) :=
  isQueryBound_query_bind_iff ..

/-- Every public call can add at most one name, even when later inputs depend on the replies. -/
theorem usesNames_of_isQueryBoundP {A : PRFAdversary (N × D) R} {q : ℕ}
    (h : A.IsQueryBoundP (·.isRight) q) : UsesNames A q := by
  suffices ∀ (n : ℕ) (s : Finset N), s.card + q ≤ n → UsesNames A n s from
    this q ∅ (by simp)
  induction A using OracleComp.inductionOn generalizing q with
  | pure => simp [UsesNames]
  | query_bind x g ih =>
    intro n s hs
    rw [isQueryBoundP_query_bind_iff] at h
    rw [usesNames_query_bind_iff]
    rcases x with i | x
    · exact ⟨(Nat.le_add_right _ _).trans hs, fun u => ih u (h.2 u) n s hs⟩
    · have le := Finset.card_insert_le x.1 s
      have pos : 0 < q := by simpa using h.1
      have cap : (insert x.1 s).card + (q - 1) ≤ n := by omega
      exact ⟨(Nat.le_add_right _ _).trans cap, fun u => ih u (h.2 u) _ _ cap⟩

/-- A reader confined to names in a finite set can use at most its cardinality. -/
theorem usesNames_of_set (names : Finset N) {A : PRFAdversary (N × D) R}
    (h : A.AllQueriesSatisfy (Sum.elim (fun _ => True) (fun x => x.1 ∈ names))) :
    UsesNames A names.card := by
  suffices ∀ s ⊆ names, UsesNames A names.card s from this ∅ (Finset.empty_subset _)
  induction A using OracleComp.inductionOn with
  | pure => simp [UsesNames]
  | query_bind x g ih =>
    intro s hs
    rw [allQueriesSatisfy_query_bind_iff] at h
    have sub : recordName x s ⊆ names := by
      rcases x with i | x
      exacts [hs, Finset.insert_subset h.1 hs]
    exact usesNames_query_bind_iff.2 ⟨Finset.card_le_card sub, fun u => ih u (h.2 u) _ sub⟩

private theorem uses_lift {α : Type} (p : ProbComp α)
    (g : α → OracleComp (PRFOracleSpec (N × D) R) Bool) {s : Finset N} {n : ℕ}
    (hs : s.card ≤ n) (h : ∀ u, UsesNames (g u) n s) :
    UsesNames ((liftM p : OracleComp (PRFOracleSpec (N × D) R) α) >>= g) n s := by
  induction p using OracleComp.inductionOn with
  | pure => simpa using h _
  | query_bind t f ih =>
    rw [liftM_bind, bind_assoc]
    exact usesNames_query_bind_iff.2 ⟨hs, ih⟩

end Names

private theorem uses_selected (A : PRFAdversary (N × D) R) (m : N) (c : (D →ₒ R).QueryCache)
    {n : ℕ} {s : Finset N} (hm : m ∈ s) (hs : s.card ≤ n + 1) (h : UsesNames A (n + 1) s) :
    UsesNames (firstUseIdealImpl.run (some m, c) A) n (s.erase m) := by
  have card : ∀ t : Finset N, m ∈ t → t.card ≤ n + 1 → (t.erase m).card ≤ n :=
    fun t ht hc => by rw [Finset.card_erase_of_mem ht]; omega
  induction A using OracleComp.inductionOn generalizing c s with
  | pure => simp [UsesNames]
  | query_bind x g ih =>
    rw [usesNames_query_bind_iff] at h
    rcases x with i | ⟨k, d⟩
    · rw [run_coin (firstUseIdealImpl_apply_inl i)]
      exact usesNames_query_bind_iff.2 ⟨card s hm hs, fun u => ih u c hm hs (h.2 u)⟩
    · rw [run_query, firstUseIdealImpl_apply_inr, StateT.run_mk]
      simp only [recordName, Sum.elim_inr] at h
      by_cases b : k = m
      · subst k
        simp only [Option.getD_some, ↓reduceIte, bind_map_left]
        refine uses_lift _ _ (card s hm hs) fun z => ih z.1 z.2 hm hs ?_
        simpa [Finset.insert_eq_of_mem hm] using h.2 z.1
      · simp only [Option.getD_some, b, ↓reduceIte, bind_map_left, functionQuery]
        rw [usesNames_query_bind_iff]
        simp only [recordName, Sum.elim_inr, ← Finset.erase_insert_of_ne b]
        exact ⟨card _ (by simp [hm]) h.1, fun u => ih u c (by simp [hm]) h.1 (h.2 u)⟩

private theorem uses_shift (A : PRFAdversary (N × D) R) {n : ℕ} (h : UsesNames A (n + 1)) :
    UsesNames (firstUseIdealImpl.shiftLeft (none, ∅) A) n := by
  unfold QueryImpl.Stateful.shiftLeft
  induction A using OracleComp.inductionOn with
  | pure => simp [UsesNames]
  | query_bind x g ih =>
    rw [usesNames_query_bind_iff] at h
    rcases x with i | x
    · rw [run_coin (firstUseIdealImpl_apply_inl i)]
      exact usesNames_query_bind_iff.2 ⟨by simp [recordName], fun u => ih u (h.2 u)⟩
    · rw [run_query, firstUseIdealImpl_apply_inr, StateT.run_mk]
      simp only [Option.getD_none, ↓reduceIte, bind_map_left]
      refine uses_lift _ _ (by simp) fun z => ?_
      simpa [recordName] using uses_selected (g z.1) x.1 z.2
        (by simp [recordName]) h.1 (h.2 z.1)

/-- After `n` replacements no name is left, and the reader makes only private draws. -/
private theorem real_eq_ideal (n : ℕ) (A : PRFAdversary (N × D) R) (h : UsesNames A n) :
    prf.firstUseImpl.run ∅ ((firstUseIdealImpl.shiftLeft (none, ∅))^[n] A) = ideal ∅ A := by
  induction n generalizing A with
  | succ n ih => rw [Function.iterate_succ_apply, ih _ (uses_shift A h), ideal_shift]
  | zero =>
    rw [Function.iterate_zero_apply]
    induction A using OracleComp.inductionOn with
    | pure => simp
    | query_bind x g ih =>
      rw [usesNames_query_bind_iff] at h
      rcases x with i | x
      · rw [run_coin (prf.firstUseImpl_apply_inl i), ideal, run_coin rfl]
        exact bind_congr fun u => ih u (h.2 u)
      · simp [recordName] at h

/-! ## The hybrid reduction -/

/-- The single-key adversary for the name at zero-based position `j` in order of first use.
Earlier names use independent lazy random functions. Later names use independent lazy keys. -/
@[expose] def firstUseStep (A : PRFAdversary (N × D) R) (j : ℕ) : PRFAdversary D R :=
  prf.firstUseChallengeImpl.shiftLeft (none, ∅) ((firstUseIdealImpl.shiftLeft (none, ∅))^[j] A)

section Budget
omit [DecidableEq N] [DecidableEq D] [SampleableType R]

private theorem run_bound {Y S : Type} {h : QueryImpl.Stateful (PRFOracleSpec Y R)
      (PRFOracleSpec X R) S}
    (hc : ∀ i, h (.inl i) =
      liftM (liftM ((PRFOracleSpec Y R).query (.inl i)) : OracleComp (PRFOracleSpec Y R) _))
    (hq : ∀ x s, ((h (.inr x)).run s).IsQueryBoundP (·.isRight) 1)
    (A : PRFAdversary X R) {q : ℕ} (ha : A.IsQueryBoundP (·.isRight) q) (s : S) :
    (h.run s A).IsQueryBoundP (·.isRight) q := by
  rw [QueryImpl.Stateful.run, StateT.run'_eq, isQueryBoundP_map_iff]
  rw [isQueryBoundP_iff_isChargeBound] at ha
  refine isQueryBoundP_run_simulateQ_of_isChargeBound (oa := A)
    (cost := fun x : unifSpec.Domain ⊕ X => if x.isRight then 1 else 0) ?_ ha s
  rintro (i | x) s
  · simp [hc]
  · exact hq x s

private theorem coin_bound {α Y : Type} (p : ProbComp α) (n : ℕ) :
    (liftM p : OracleComp (PRFOracleSpec Y R) α).IsQueryBoundP (·.isRight) n := by
  induction p using OracleComp.inductionOn with
  | pure => simp
  | query_bind t g ih =>
    rw [liftM_bind]
    exact (isQueryBoundP_query_bind_iff (spec := PRFOracleSpec Y R) (·.isRight) (.inl t)
      (fun u => liftM (g u)) n).2 ⟨by simp, ih⟩

end Budget

/-- Each forwarded call uses exactly one challenge call. All local draws are private. -/
theorem firstUseStep_bound (A : PRFAdversary (N × D) R) (j : ℕ) {q : ℕ}
    (h : A.IsQueryBoundP (·.isRight) q) :
    (prf.firstUseStep A j).IsQueryBoundP (·.isRight) q := by
  refine run_bound prf.firstUseChallengeImpl_apply_inl (fun x s => ?_) _ ?_ _
  · rw [firstUseChallengeImpl_apply_inr, StateT.run_mk]
    split <;> rw [isQueryBoundP_map_iff]
    exacts [isQueryBoundP_functionQuery _, coin_bound _ _]
  · induction j with
    | zero => exact h
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine run_bound firstUseIdealImpl_apply_inl (fun x s => ?_) _ ih _
      rw [firstUseIdealImpl_apply_inr, StateT.run_mk]
      split <;> rw [isQueryBoundP_map_iff]
      exacts [coin_bound _ _, isQueryBoundP_functionQuery _]

/-- Answer requests for `(name, input)` by drawing a fresh key on first use of each name and
reusing that key for every later request under the same name. -/
@[expose] def firstUseReal (A : PRFAdversary (N × D) R) : ProbComp Bool :=
  prf.firstUseImpl.run ∅ A

/-- Distinguishing advantage for independently keyed names against a random function on pairs. -/
@[expose] noncomputable def firstUseAdvantage (A : PRFAdversary (N × D) R) : ℝ≥0∞ :=
  𝒟[prf.firstUseReal A].boolDist 𝒟[prfIdealExperiment A]

/-- Each position in order of first use contributes at most one single-key advantage. -/
theorem firstUse_advantage_le_sum (A : PRFAdversary (N × D) R)
    {n : ℕ} (h : UsesNames A n) :
    prf.firstUseAdvantage A ≤ ∑ i : Fin n, prf.prfAdvantage (prf.firstUseStep A i) := by
  let game := fun j => prf.firstUseImpl.run ∅ ((firstUseIdealImpl.shiftLeft (none, ∅))^[j] A)
  have last : prfIdealExperiment A = game n := (prf.real_eq_ideal n A h).symm
  rw [firstUseAdvantage, last]
  refine (Measure.boolDist_le_sum_range (fun j => 𝒟[game j]) n).trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have next : prfIdealExperiment (prf.firstUseStep A i) = game (i + 1) := by
    simp only [game, Function.iterate_succ_apply']
    exact prf.step_ideal _ none ∅ ∅
  rw [prfAdvantage, next]
  exact congrArg (Measure.boolDist · _) (prf.step_real _).evalDist_eq.symm

/-- It suffices to bound the named reductions, each with the original candidate-call budget. -/
theorem firstUse_advantage_le_mul (A : PRFAdversary (N × D) R)
    {n q : ℕ} {ε : ℝ≥0∞} (h : UsesNames A n) (hq : A.IsQueryBoundP (·.isRight) q)
    (hs : ∀ i : Fin n, (prf.firstUseStep A i).IsQueryBoundP (·.isRight) q →
      prf.prfAdvantage (prf.firstUseStep A i) ≤ ε) :
    prf.firstUseAdvantage A ≤ n * ε :=
  (prf.firstUse_advantage_le_sum A h).trans <| by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ ε fun i _ =>
      hs i (prf.firstUseStep_bound A i hq)

/-! ## Finite families -/

section Finite
omit [DecidableEq D] [SampleableType R]

/-- Ask for the key indexed by each name, then evaluate the function locally. -/
private def requests (A : OracleComp (PRFOracleSpec (N × D) R) Bool) :
    OracleComp (PRFOracleSpec N K) Bool :=
  simulateQ (unifSpec.passthrough +
    (⟨fun x => (prf.eval · x.2) <$> functionQuery x.1⟩ :
      QueryImpl ((N × D) →ₒ R) (OracleComp (PRFOracleSpec N K)))) A

private theorem run_requests (A : PRFAdversary (N × D) R) (c : (N →ₒ K).QueryCache) :
    prf.firstUseImpl.run c A =
      QueryImpl.Stateful.run (unifSpec.passthrough +
        (⟨fun _ => prf.keygen⟩ : QueryImpl (N →ₒ K) ProbComp).withCaching) c
        (requests prf A) := by
  refine congrArg (StateT.run' · c) (QueryImpl.simulateQ_simulateQ_eq_of_apply ?_ A).symm
  rintro (i | x)
  · exact simulateQ_spec_query (spec := PRFOracleSpec N K) _ (.inl i)
  · simp [functionQuery]

variable [Fintype N]

omit [DecidableEq N] in
private theorem answered_requests (A : PRFAdversary (N × D) R) (ks : N → K) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn ks)) (requests prf A) =
      simulateQ ((prf.multiKey N).prfRealQueryImpl ks) A := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply ?_ A
  rintro (i | x)
  · exact simulateQ_spec_query (spec := PRFOracleSpec N K) _ (.inl i)
  · simp [functionQuery, unifFwdAnswerImpl, prfRealQueryImpl]
    rfl

/-- For a finite family the lazy real experiment agrees in law with sampling a full key
vector up front. This holds for every key generator. -/
theorem evalDist_firstUseReal (A : PRFAdversary (N × D) R) :
    𝒟[prf.firstUseReal A] = 𝒟[(prf.multiKey N).prfRealExperiment A] := by
  let := Fintype.finEnum N
  rw [firstUseReal, run_requests]
  refine (evalDist_simulateQ_withCaching_run'_eq_mPi (fun _ => prf.keygen)
    (requests prf A) ∅).trans ?_
  simp only [completeTable_empty, answered_requests]
  rfl

/-- A finite family cannot use more names than it has. -/
theorem usesNames_card (A : PRFAdversary (N × D) R) (s : Finset N := ∅) :
    UsesNames A (Fintype.card N) s := by
  induction A using OracleComp.inductionOn generalizing s with
  | pure => simp [UsesNames]
  | query_bind x g ih =>
    exact usesNames_query_bind_iff.2 ⟨Finset.card_le_univ _, fun u => ih u _⟩

end Finite

/-- The advantage against a finite family with all keys drawn first is the first-use advantage,
so `firstUse_advantage_le_sum` bounds it by the names the reader uses, and `usesNames_card` by
the size of the family. -/
theorem prfAdvantage_multiKey [Fintype N] (A : PRFAdversary (N × D) R) :
    (prf.multiKey N).prfAdvantage A = prf.firstUseAdvantage A := by
  rw [firstUseAdvantage, evalDist_firstUseReal]
  rfl

end PRFScheme
