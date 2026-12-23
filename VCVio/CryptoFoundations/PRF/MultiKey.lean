/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.PRF
import VCVio.OracleComp.QueryTracking.QueryBound.Weighted
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-!
# A single-key reduction for adaptively chosen names

A client queries pairs of names and inputs. Each name has an independent key, drawn on first
use. The loss depends on the number of distinct names used along a branch. Neither names nor
inputs need to be finite.

Each hybrid answers one more name with a lazy random function. The reduction forwards calls
for the next new name to its challenge. The finite-family result identifies lazy key generation
with sampling the entire vector in advance.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace PRFScheme

variable {N K D R X : Type}
variable (prf : PRFScheme K D R)

variable {ι S : Type} {σ : OracleSpec ι} [MonadLiftT (OracleQuery unifSpec) (OracleQuery σ)]
variable (f : X → S → OracleComp σ (R × S))

/-! ## Interpreting the public calls while forwarding private coins -/

private def play (A : OracleComp (PRFOracleSpec X R) Bool) (s : S) : OracleComp σ Bool :=
  Prod.fst <$> (simulateQ ((⟨fun t s => (fun u => (u, s)) <$>
    (liftM (unifSpec.query t) : ProbComp _).liftComp σ⟩ :
      QueryImpl unifSpec (StateT S (OracleComp σ))) +
    (⟨f⟩ : QueryImpl (X →ₒ R) (StateT S (OracleComp σ)))) A).run s

@[simp] private theorem play_pure (b : Bool) (s : S) :
    play f (pure b) s = pure b := by simp [play]

private theorem play_coin (t : unifSpec.Domain)
    (g : unifSpec t → OracleComp (PRFOracleSpec X R) Bool) (s : S) :
    play f (liftM ((PRFOracleSpec X R).query (.inl t)) >>= g) s =
      (liftM (unifSpec.query t) : ProbComp _).liftComp σ >>= fun u => play f (g u) s := by
  simp [play, StateT.run_bind, map_bind]
  simp [StateT.run]

private theorem play_call (x : X) (g : R → OracleComp (PRFOracleSpec X R) Bool) (s : S) :
    play f (liftM ((PRFOracleSpec X R).query (.inr x)) >>= g) s =
      f x s >>= fun z => play f (g z.1) z.2 := by
  simp [play, StateT.run_bind, map_bind]
  rfl

variable [DecidableEq N]

private abbrev Keys (N K : Type) := (N →ₒ K).QueryCache
private abbrev Table (D R : Type) := (D →ₒ R).QueryCache

private def keyed (x : N × D) (c : Keys N K) : ProbComp (R × Keys N K) :=
  (fun z => (prf.eval z.1 x.2, z.2)) <$>
    ((⟨fun _ => prf.keygen⟩ : QueryImpl (N →ₒ K) ProbComp).withCaching x.1).run c

/-- Keep the first name as the challenge and draw keys for the rest. -/
private def route (x : N × D) (s : Option N × Keys N K) :
    OracleComp (PRFOracleSpec D R) (R × Option N × Keys N K) :=
  let n := s.1.getD x.1
  if x.1 = n then (fun r => (r, some n, s.2)) <$> functionQuery x.2
  else (fun z => (z.1, some n, z.2)) <$> (keyed prf x s.2).liftComp _

variable [DecidableEq D] [SampleableType R]

/-- Answer the first name locally and pass every other public call through unchanged. -/
private def peel (x : N × D) (s : Option N × Table D R) :
    OracleComp (PRFOracleSpec (N × D) R) (R × Option N × Table D R) :=
  let n := s.1.getD x.1
  if x.1 = n then (fun z => (z.1, some n, z.2)) <$>
    (((D →ₒ R).randomOracle x.2).run s.2).liftComp _
  else (fun r => (r, some n, s.2)) <$> functionQuery x

private def skip (A : PRFAdversary (N × D) R) : PRFAdversary (N × D) R :=
  play peel A (none, ∅)

private def challenge (A : PRFAdversary (N × D) R) : PRFAdversary D R :=
  play (route prf) A (none, ∅)

private def ideal (A : OracleComp (PRFOracleSpec X R) Bool) [DecidableEq X]
    (c : Table X R) : ProbComp Bool :=
  play (fun x c => ((X →ₒ R).randomOracle x).run c) A c

private theorem ideal_eq [DecidableEq X] (A : PRFAdversary X R) :
    ideal A ∅ = prfIdealExperiment A := by rfl

omit [SampleableType R] in
private theorem play_lift {α : Type} (h : X → S → ProbComp (R × S)) (p : ProbComp α)
    (g : α → PRFAdversary X R) (s : S) :
    play h (p.liftComp _ >>= g) s = p >>= fun u => play h (g u) s := by
  induction p using OracleComp.inductionOn with
  | pure => simp
  | query_bind t f ih =>
    rw [liftComp_bind, bind_assoc, bind_assoc]
    exact (play_coin h t (fun u => (f u).liftComp _ >>= g) s).trans (by
      rw [liftComp_self]
      exact congrArg _ (funext ih))

/-! ## The real and ideal sides of a single challenge -/

private theorem step_ideal (A : PRFAdversary (N × D) R)
    (o : Option N) (c : Keys N K) (t : Table D R) :
    ideal (play (route prf) A (o, c)) t = play (keyed prf) (play peel A (o, t)) c := by
  induction A using OracleComp.inductionOn generalizing o c t with
  | pure => simp [ideal]
  | query_bind x g ih =>
    unfold ideal at *
    cases x with
    | inl i =>
      rw [play_coin, play_coin peel, play_lift, play_lift]
      exact congrArg _ (funext fun u => ih u o c t)
    | inr x =>
      rw [play_call, play_call peel]
      simp only [route, peel]
      split
      · simp only [bind_map_left, functionQuery]
        rw [play_call, play_lift]
        exact congrArg _ (funext fun z => ih z.1 _ c z.2)
      · simp only [bind_map_left, functionQuery]
        rw [play_lift, play_call]
        exact congrArg _ (funext fun z => ih z.1 _ z.2 t)

private def fixed (k : K) (A : OracleComp (PRFOracleSpec D R) Bool) : ProbComp Bool :=
  simulateQ (prf.prfRealQueryImpl k) A

omit [DecidableEq D] [SampleableType R] in
private theorem selected (A : PRFAdversary (N × D) R) (n : N) (k : K) (c : Keys N K) :
    fixed prf k (play (route prf) A (some n, c)) =
      play (keyed prf) A (c.cacheQuery n k) := by
  induction A using OracleComp.inductionOn generalizing c with
  | pure => simp [fixed]
  | query_bind x g ih =>
    unfold fixed at *
    cases x with
    | inl i =>
      rw [play_coin, play_coin (keyed prf), simulateQ_bind,
        simulateQ_prfRealQueryImpl_liftComp, liftComp_self]
      exact congrArg _ (funext fun u => ih u c)
    | inr x =>
      obtain ⟨m, d⟩ := x
      rw [play_call, play_call (keyed prf)]
      by_cases e : m = n
      · subst m
        simp [route, keyed, ih]
      · simp only [route, Option.getD_some, ite_eq_right e, bind_map_left, simulateQ_bind,
          simulateQ_prfRealQueryImpl_liftComp, ih]
        cases h : c m <;> simp [keyed, e, h, QueryCache.cacheQuery_comm c e]

omit [DecidableEq D] [SampleableType R] in
private theorem step_real (A : PRFAdversary (N × D) R) :
    prf.prfRealExperiment (challenge prf A) =ᵈ play (keyed prf) A ∅ := by
  unfold prfRealExperiment challenge
  induction A using OracleComp.inductionOn with
  | pure =>
    simp only [play_pure, simulateQ_pure]
    exact EvalDistEq.bind_const _ _
  | query_bind x g ih =>
    cases x with
    | inl i =>
      simp only [play_coin, simulateQ_bind, simulateQ_prfRealQueryImpl_liftComp, liftComp_self]
      exact (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ ih)
    | inr x =>
      simp only [play_call, route, Option.getD_none, ite_true, bind_map_left,
        simulateQ_bind, simulateQ_prfRealQueryImpl_functionQuery, pure_bind]
      simp [keyed, show ∀ k, simulateQ (prf.prfRealQueryImpl k)
          (play (route prf) (g (prf.eval k x.2)) (some x.1, ∅)) = _ from
        fun k => selected prf _ _ k ∅]

/-! ## Splitting one random function into a row and the remaining rows -/

private theorem ideal_selected (A : PRFAdversary (N × D) R) (n : N)
    (c : Table D R) (e a : Table (N × D) R)
    (h : ∀ m d, a (m, d) = if m = n then c d else e (m, d)) :
    ideal (play peel A (some n, c)) e = ideal A a := by
  induction A using OracleComp.inductionOn generalizing c e a with
  | pure => simp [ideal]
  | query_bind x g ih =>
    unfold ideal at *
    cases x with
    | inl i =>
      rw [play_coin, play_lift, play_coin, liftComp_self]
      exact congrArg _ (funext fun u => ih u c e a h)
    | inr x =>
      obtain ⟨m, d⟩ := x
      rw [play_call peel, play_call _ (m, d)]
      simp only [randomOracle.run_eq] at ih
      by_cases b : m = n
      · subst m
        simp only [peel, Option.getD_some, ite_true, bind_map_left]
        rw [play_lift]
        cases u : c d <;>
          simp only [randomOracle.run_eq, h, u, ↓reduceIte, bind_assoc, pure_bind]
        · refine congrArg _ (funext fun r => ih r _ _ _ ?_)
          intro l y
          by_cases hl : l = n <;> by_cases hy : y = d <;> subst_vars <;> simp [*]
        · exact ih _ _ _ _ h
      · simp only [peel, Option.getD_some, ite_eq_right b, bind_map_left, functionQuery]
        rw [play_call]
        cases u : e (m, d) <;>
          simp only [randomOracle.run_eq, h, b, u, ↓reduceIte, bind_assoc, pure_bind]
        · refine congrArg _ (funext fun r => ih r _ _ _ ?_)
          intro l y
          by_cases hl : l = m <;> by_cases hy : y = d <;> subst_vars <;> simp [*]
        · exact ih _ _ _ _ h

private theorem skip_ideal (A : PRFAdversary (N × D) R) :
    ideal (skip A) ∅ = ideal A ∅ := by
  unfold skip
  induction A using OracleComp.inductionOn with
  | pure => simp [ideal]
  | query_bind x g ih =>
    cases x with
    | inl i =>
      unfold ideal at *
      rw [play_coin, play_lift, play_coin, liftComp_self]
      exact congrArg _ (funext ih)
    | inr x =>
      have eq : play peel (liftM ((PRFOracleSpec (N × D) R).query (.inr x)) >>= g)
          (none, ∅) = play peel
          (liftM ((PRFOracleSpec (N × D) R).query (.inr x)) >>= g) (some x.1, ∅) := by
        simp only [play_call, peel, Option.getD_none, Option.getD_some]
      rw [eq]
      exact ideal_selected _ _ _ _ _ (by simp)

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

section
omit [DecidableEq D] [SampleableType R]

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
    rw [UsesNames, isQueryBound_query_bind_iff]
    cases x with
    | inl i => exact ⟨by simpa [recordName] using (Nat.le_trans (Nat.le_add_right _ _) hs),
        fun u => ih u (h.2 u) n s hs⟩
    | inr x =>
      have le := Finset.card_insert_le x.1 s
      simp only [Sum.isRight_inr, not_true_eq_false, false_or, add_apply_inr, ↓reduceIte,
        recordName, Sum.elim_inr] at h ⊢
      exact ⟨by omega, fun u => ih u (h.2 u) _ _ (by omega)⟩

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
    rw [UsesNames, isQueryBound_query_bind_iff]
    have sub : recordName x s ⊆ names := by
      cases x with
      | inl => exact hs
      | inr x => exact Finset.insert_subset h.1 hs
    exact ⟨Finset.card_le_card sub, fun u => ih u (h.2 u) _ sub⟩

private theorem uses_lift {α : Type} (p : ProbComp α)
    (g : α → PRFAdversary (N × D) R) {s : Finset N} {n : ℕ}
    (hs : s.card ≤ n) (h : ∀ u, UsesNames (g u) n s) :
    UsesNames (p.liftComp _ >>= g) n s := by
  induction p using OracleComp.inductionOn with
  | pure => simpa using h _
  | query_bind t f ih =>
    rw [liftComp_bind, bind_assoc]
    exact ⟨hs, ih⟩

end

private theorem uses_selected (A : PRFAdversary (N × D) R) (m : N) (c : Table D R)
    {n : ℕ} {s : Finset N} (hm : m ∈ s) (hs : s.card ≤ n + 1) (h : UsesNames A (n + 1) s) :
    UsesNames (play peel A (some m, c)) n (s.erase m) := by
  induction A using OracleComp.inductionOn generalizing c s with
  | pure => simp [UsesNames]
  | query_bind x g ih =>
    rw [UsesNames, isQueryBound_query_bind_iff] at h
    have card : ∀ t : Finset N, m ∈ t → t.card ≤ n + 1 → (t.erase m).card ≤ n :=
      fun t ht hc => by rw [Finset.card_erase_of_mem ht]; omega
    cases x with
    | inl i =>
      rw [play_coin]
      exact uses_lift _ _ (card s hm hs) (fun u => ih u c hm hs (h.2 u))
    | inr x =>
      obtain ⟨k, d⟩ := x
      rw [play_call]
      simp only [recordName, Sum.elim_inr, add_apply_inr] at h
      by_cases b : k = m
      · subst k
        simp only [peel, Option.getD_some, ite_true, bind_map_left]
        apply uses_lift _ _ (card s hm hs)
        intro z
        exact ih z.1 z.2 hm hs (by
          simpa [UsesNames, recordName, Finset.insert_eq_of_mem hm] using h.2 z.1)
      · simp only [peel, Option.getD_some, ite_eq_right b, bind_map_left, functionQuery]
        rw [UsesNames, isQueryBound_query_bind_iff]
        simp only [recordName, Sum.elim_inr, ← Finset.erase_insert_of_ne b]
        exact ⟨card _ (by simp [hm]) h.1, fun u => ih u c (by simp [hm]) h.1 (h.2 u)⟩

private theorem skip_uses (A : PRFAdversary (N × D) R)
    {n : ℕ} (h : UsesNames A (n + 1)) : UsesNames (skip A) n := by
  unfold skip
  induction A using OracleComp.inductionOn with
  | pure => simp [UsesNames]
  | query_bind x g ih =>
    rw [UsesNames, isQueryBound_query_bind_iff] at h
    cases x with
    | inl i =>
      rw [play_coin]
      exact uses_lift _ _ (by simp) (fun u => ih u (h.2 u))
    | inr x =>
      rw [play_call]
      simp only [peel, Option.getD_none, ite_true, bind_map_left]
      apply uses_lift _ _ (by simp)
      intro z
      simpa [recordName] using uses_selected (g z.1) x.1 z.2
        (by simp [recordName]) h.1 (h.2 z.1)

private theorem finish (n : ℕ) (A : PRFAdversary (N × D) R) (h : UsesNames A n) :
    play (keyed prf) (skip^[n] A) ∅ = ideal A ∅ := by
  induction n generalizing A with
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (skip A) (skip_uses A h), skip_ideal]
  | zero =>
    simp only [Function.iterate_zero_apply]
    unfold ideal
    induction A using OracleComp.inductionOn with
    | pure => simp
    | query_bind x g ih =>
      rw [UsesNames, isQueryBound_query_bind_iff] at h
      cases x with
      | inl i =>
        rw [play_coin, play_coin]
        exact congrArg _ (funext fun u => ih u (h.2 u))
      | inr x => simp [recordName] at h

omit [SampleableType R] in
private theorem play_bound {Y : Type} (h : X → S → OracleComp (PRFOracleSpec Y R) (R × S))
    (hc : ∀ x s, (h x s).IsQueryBoundP (·.isRight) 1)
    (A : PRFAdversary X R) {q : ℕ} (ha : A.IsQueryBoundP (·.isRight) q) (s : S) :
    (play h A s).IsQueryBoundP (·.isRight) q := by
  unfold play
  apply (isQueryBoundP_map_iff _ _ _).2
  rw [isQueryBoundP_iff_isChargeBound] at ha
  refine isQueryBoundP_run_simulateQ_of_isChargeBound (oa := A)
    (cost := fun x : unifSpec.Domain ⊕ X => if x.isRight then 1 else 0) ?_ ha s
  rintro (i | x) u
  · change IsQueryBoundP ((fun v => (v, u)) <$>
      (liftM ((PRFOracleSpec Y R).query (.inl i)) : OracleComp (PRFOracleSpec Y R) _))
        (·.isRight) 0
    simp
  · exact hc x u

omit [SampleableType R] in
private theorem coin_bound {α Y : Type} (p : ProbComp α) :
    (p.liftComp (PRFOracleSpec Y R)).IsQueryBoundP (·.isRight) 1 := by
  induction p using OracleComp.inductionOn with
  | pure => simp
  | query_bind t g ih =>
    rw [liftComp_bind]
    exact (isQueryBoundP_query_bind_iff (spec := PRFOracleSpec Y R) (·.isRight) (.inl t)
      (fun u => (g u).liftComp _) 1).2 ⟨by simp, ih⟩

/-- The single-key adversary for the name at zero-based position `j` in order of first use.
Earlier names use independent lazy random functions. Later names use independent lazy keys. -/
def firstUseStep (A : PRFAdversary (N × D) R) (j : ℕ) : PRFAdversary D R :=
  challenge prf (skip^[j] A)

/-- Each forwarded call uses exactly one challenge call. All local draws are private. -/
theorem firstUseStep_bound (A : PRFAdversary (N × D) R) (j : ℕ) {q : ℕ}
    (h : A.IsQueryBoundP (·.isRight) q) :
    (prf.firstUseStep A j).IsQueryBoundP (·.isRight) q := by
  refine play_bound (route prf) ?_ _ ?_ _
  · intro x s
    unfold route
    dsimp only
    split <;> apply (isQueryBoundP_map_iff _ _ _).2
    · exact isQueryBoundP_functionQuery _
    · exact coin_bound _
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine play_bound peel ?_ _ ih _
    intro x s
    unfold peel
    dsimp only
    split <;> apply (isQueryBoundP_map_iff _ _ _).2
    · exact coin_bound _
    · exact isQueryBoundP_functionQuery _

/-- Answer requests for `(name, input)` by drawing a fresh key on first use of each name and
reusing that key for every later request under the same name. -/
def firstUseReal (A : PRFAdversary (N × D) R) : ProbComp Bool :=
  play (keyed prf) A ∅

/-- Distinguishing advantage for independently keyed names against a random function on pairs. -/
noncomputable def firstUseAdvantage (A : PRFAdversary (N × D) R) : ℝ≥0∞ :=
  𝒟[prf.firstUseReal A].boolDist 𝒟[prfIdealExperiment A]

/-- Each position in order of first use contributes at most one single-key advantage. -/
theorem firstUse_advantage_le_sum (A : PRFAdversary (N × D) R)
    {n : ℕ} (h : UsesNames A n) :
    prf.firstUseAdvantage A ≤ ∑ i : Fin n, prf.prfAdvantage (prf.firstUseStep A i) := by
  unfold firstUseAdvantage firstUseReal
  rw [← ideal_eq, ← finish prf n A h]
  refine (Measure.boolDist_le_sum_range
    (fun j => 𝒟[play (keyed prf) (skip^[j] A) ∅]) n).trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [prfAdvantage, firstUseStep]
  rw [Function.iterate_succ_apply', (step_real prf _).evalDist_eq, ← ideal_eq]
  exact congrArg _ (congrArg (fun p : ProbComp Bool => 𝒟[p])
    (step_ideal prf (skip^[i.val] A) none ∅ ∅).symm)

/-- It suffices to bound the named reductions, each with the original candidate-call budget. -/
theorem firstUse_advantage_le_mul (A : PRFAdversary (N × D) R)
    {n q : ℕ} {ε : ℝ≥0∞} (h : UsesNames A n) (hq : A.IsQueryBoundP (·.isRight) q)
    (hs : ∀ i : Fin n, (prf.firstUseStep A i).IsQueryBoundP (·.isRight) q →
      prf.prfAdvantage (prf.firstUseStep A i) ≤ ε) :
    prf.firstUseAdvantage A ≤ n * ε := by
  refine (prf.firstUse_advantage_le_sum A h).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    hs i (prf.firstUseStep_bound A i hq)

/-! ## Finite families -/

/-- Ask for the key indexed by each name, then evaluate the function locally. -/
private def requests (A : OracleComp (PRFOracleSpec (N × D) R) Bool) :
    OracleComp (PRFOracleSpec N K) Bool :=
  simulateQ (unifSpec.passthrough +
    (⟨fun x => (fun k => prf.eval k x.2) <$> functionQuery x.1⟩ :
      QueryImpl ((N × D) →ₒ R) (OracleComp (PRFOracleSpec N K)))) A

omit [DecidableEq D] [SampleableType R] in
private theorem keyed_requests (A : PRFAdversary (N × D) R) (c : Keys N K) :
    play (keyed prf) A c =
      play (fun i t => ((⟨fun _ => prf.keygen⟩ : QueryImpl (N →ₒ K) ProbComp).withCaching
        i).run t) (requests prf A) c := by
  induction A using OracleComp.inductionOn generalizing c with
  | pure => simp [requests]
  | query_bind x g ih =>
    cases x with
    | inl i =>
      rw [play_coin]
      have h : requests prf (liftM ((PRFOracleSpec (N × D) R).query (.inl i)) >>= g) =
          (liftM ((PRFOracleSpec N K).query (.inl i)) >>= fun u => requests prf (g u)) := by
        simp [requests]
        rfl
      rw [h, play_coin]
      simp only [ih]
    | inr x =>
      have h : requests prf (liftM ((PRFOracleSpec (N × D) R).query (.inr x)) >>= g) =
          (liftM ((PRFOracleSpec N K).query (.inr x.1)) >>= fun k =>
            requests prf (g (prf.eval k x.2))) := by simp [requests, functionQuery]
      rw [h, play_call, play_call]
      simp only [keyed, bind_map_left, ih]

variable [Fintype N]

omit [DecidableEq N] [DecidableEq D] [SampleableType R] in
private theorem answered_requests (A : PRFAdversary (N × D) R) (ks : N → K) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn ks)) (requests prf A) =
      simulateQ ((prf.multiKey N).prfRealQueryImpl ks) A := by
  unfold requests
  induction A using OracleComp.inductionOn with
  | pure => simp
  | query_bind x g ih =>
    cases x with
    | inl i =>
      simpa [unifFwdAnswerImpl, prfRealQueryImpl] using!
        congrArg (fun f => (liftM (unifSpec.query i) : ProbComp _) >>= f) (funext ih)
    | inr x =>
      simpa [unifFwdAnswerImpl, functionQuery, prfRealQueryImpl] using!
        ih (prf.eval (ks x.1) x.2)

omit [DecidableEq D] [SampleableType R] in
/-- For a finite family the lazy real experiment agrees in law with sampling a full key
vector up front. This holds for every key generator. -/
theorem evalDist_firstUseReal (A : PRFAdversary (N × D) R) :
    𝒟[prf.firstUseReal A] = 𝒟[(prf.multiKey N).prfRealExperiment A] := by
  let := Fintype.finEnum N
  rw [firstUseReal, keyed_requests]
  refine (evalDist_simulateQ_withCaching_run'_eq_mPi (fun _ => prf.keygen)
    (requests prf A) ∅).trans ?_
  simp only [completeTable_empty, answered_requests]
  rfl

omit [DecidableEq D] [SampleableType R] in
/-- A finite family cannot use more names than it has. -/
theorem usesNames_card (A : PRFAdversary (N × D) R) (s : Finset N := ∅) :
    UsesNames A (Fintype.card N) s := by
  induction A using OracleComp.inductionOn generalizing s with
  | pure => simp [UsesNames]
  | query_bind x g ih =>
    rw [UsesNames, isQueryBound_query_bind_iff]
    exact ⟨Finset.card_le_univ _, fun u => ih u _⟩

variable {n : ℕ} (A : PRFAdversary (Fin n × D) R)

/-- Challenge the name at position `i` in order of first use. -/
def multiKeyStep (i : Fin n) : PRFAdversary D R :=
  prf.firstUseStep A i

/-- The reduction preserves the candidate-call cap, including repeated inputs. -/
theorem multiKeyStep_bound (i : Fin n) {q : ℕ} (h : A.IsQueryBoundP (·.isRight) q) :
    (prf.multiKeyStep A i).IsQueryBoundP (·.isRight) q :=
  prf.firstUseStep_bound A i h

/-- The advantage against a finite family is at most the sum of the single-key advantages
of the reductions in order of first use. The empty family has advantage zero. -/
theorem multiKey_advantage_le_sum :
    (prf.multiKey (Fin n)).prfAdvantage A ≤
      ∑ i : Fin n, prf.prfAdvantage (prf.multiKeyStep A i) := by
  have h : UsesNames A n := by simpa using usesNames_card A
  unfold prfAdvantage
  rw [← prf.evalDist_firstUseReal A]
  exact prf.firstUse_advantage_le_sum A h

/-- The loss is at most the family size times a common bound on the named reductions. -/
theorem multiKey_advantage_le_mul {q : ℕ} {ε : ℝ≥0∞}
    (h : A.IsQueryBoundP (·.isRight) q)
    (hs : ∀ i : Fin n, (prf.multiKeyStep A i).IsQueryBoundP (·.isRight) q →
      prf.prfAdvantage (prf.multiKeyStep A i) ≤ ε) :
    (prf.multiKey (Fin n)).prfAdvantage A ≤ n * ε := by
  refine (prf.multiKey_advantage_le_sum A).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    hs i (prf.multiKeyStep_bound A i h)

end PRFScheme
