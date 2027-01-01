/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.Rewinding.Threshold
public import VCVio.CryptoFoundations.Rewinding.ThresholdBounds
public import PolyFun.PFunctor.Free.Measure.Finder
import Mathlib.Probability.UniformOn

/-!
# Finding selected trees of challenge vectors

`askFin` asks a finite sequence of requests. Under uniform answers its expectation
of an acceptance test is the acceptance rate. Its slack gives the threshold error.
The challenge pool supplies a computable selector for `findChallenges`. Each
selected leaf carries a proof that its challenge vector was accepted.
`findChallenges_bounds` specializes the success and cost estimates to this program.
-/

public section

open PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

namespace Rewinding

/-! ## The program that asks a sequence of requests -/

section AskFin

variable {P : PFunctor.{0, 0}}

/-- Ask the requests `a 0`, …, `a (n - 1)` in order and return the answers. -/
@[expose] def askFin : (n : ℕ) → (a : Fin n → P.A) → FreeM P ((i : Fin n) → P.B (a i))
  | 0, _ => pure fun i => i.elim0
  | n + 1, a => FreeM.liftBind (a 0) fun b =>
      Fin.cons (α := fun i => P.B (a i)) b <$> askFin n fun i => a i.succ

/-- The slack of a sequence of requests is the product of the factors. -/
theorem slack_askFin [∀ a, Nonempty (P.B a)] (obs : P.A → ℝ≥0∞) :
    ∀ (n : ℕ) (a : Fin n → P.A), slack obs (askFin n a) = ∏ i, (1 - obs (a i))
  | 0, a => by simp [askFin]
  | n + 1, a => by
    rw [askFin, slack_liftBind_of_forall_eq obs (a 0) fun b =>
      (slack_map obs _ _).trans (slack_askFin obs n fun i => a i.succ), Fin.prod_univ_succ]

/-- The weight of an acceptance function under uniform answers to a sequence of requests is its
acceptance rate. -/
theorem acceptRate_eq_wpFold_lintegral [∀ a, Fintype (P.B a)] [∀ a, MeasurableSpace (P.B a)]
    [∀ a, MeasurableSingletonClass (P.B a)] (ν : (a : P.A) → Measure (P.B a))
    (hν : ∀ a b, ν a {b} = (Fintype.card (P.B a) : ℝ≥0∞)⁻¹) :
    ∀ (n : ℕ) (a : Fin n → P.A) (f : ((i : Fin n) → P.B (a i)) → Bool),
      acceptRate f = (askFin n a).wpFold (OpSpec.lintegral ν) fun c => if f c then 1 else 0
  | 0, a, f => by
    rw [askFin, wpFold_pure, acceptRate_eq_sum, Fintype.sum_unique, Fintype.card_unique,
      Nat.cast_one, div_one]
    exact congrArg (fun c => if f c then (1 : ℝ≥0∞) else 0) (Subsingleton.elim _ _)
  | n + 1, a, f => by
    rw [acceptRate_cons, askFin, wpFold_liftBind, OpSpec.lintegral_apply, lintegral_fintype]
    simp only [wpFold_map, hν, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [acceptRate_eq_wpFold_lintegral ν hν n fun i => a i.succ]

/-- Scaling each answer measure by the threshold multiplies the mass by the product
of the thresholds along the fixed sequence of requests. -/
theorem wpFold_smul_askFin [∀ a, MeasurableSpace (P.B a)]
    (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsProbabilityMeasure (ν a)] (k : P.A → ℕ) :
    ∀ (n : ℕ) (a : Fin n → P.A),
      wpFold (OpSpec.lintegral fun i => (k i : ℝ≥0∞) • ν i) (askFin n a) (fun _ => 1) =
        ∏ i, (k (a i) : ℝ≥0∞)
  | 0, _ => by simp [askFin]
  | n + 1, a => by
    rw [askFin, wpFold_liftBind, OpSpec.lintegral_apply, Fin.prod_univ_succ]
    simp only [wpFold_map, wpFold_smul_askFin ν k n (fun i => a i.succ)]
    rw [lintegral_const, smul_apply, measure_univ, smul_eq_mul, mul_one, mul_comm]

end AskFin

/-! ## Challenge vectors -/

section Challenges

variable {n : ℕ}

/-- The interface with one request for each round, answered by a challenge of that round. -/
abbrev challengeInterface (C : Fin n → Type) : PFunctor.{0, 0} :=
  ⟨Fin n, C⟩

/-- The program that asks the challenge of each round in order and returns the challenge
vector. -/
@[expose] def challenges (C : Fin n → Type) :
    FreeM (challengeInterface C) ((i : Fin n) → C i) :=
  askFin (P := challengeInterface C) n fun i => i

/-- The obstruction of threshold `k` at round `i`: the fraction of the challenges that fewer than
`k i` of them cover. -/
noncomputable abbrev thresholdObstruction (C : Fin n → Type) [∀ i, Fintype (C i)]
    (k : Fin n → ℕ) (i : Fin n) : ℝ≥0∞ :=
  ((k i - 1 : ℕ) : ℝ≥0∞) / (Fintype.card (C i) : ℝ≥0∞)

/-- The threshold error is one minus the slack of the challenge program. -/
theorem thresholdError_eq_one_sub_slack (C : Fin n → Type) [∀ i, Fintype (C i)]
    [∀ i, Nonempty (C i)] (k : Fin n → ℕ) :
    thresholdError C k =
      1 - slack (P := challengeInterface C) (thresholdObstruction C k) (challenges C) := by
  rw [challenges, slack_askFin (P := challengeInterface C)]
  rfl

/-- Pick successful children in the order of the finite sampler's challenge pool. -/
@[expose] def challengeSelector (C : Fin n → Type) [∀ i, SampleableType (C i)]
    [∀ i, DecidableEq (C i)] (k : Fin n → ℕ) :
    (Display.subsetsOfCard (P := challengeInterface C) k).Selector :=
  Display.Selector.subsetsOfCard (P := challengeInterface C) k (fun i => challengePool (C i))
    (fun i => nodup_challengePool (C i)) (fun _ b => mem_challengePool b)

/-- Search for a selected tree carrying a proof of acceptance at every leaf. The program
leaves the challenge requests and draws without replacement to the handler. -/
@[expose] def findChallenges (C : Fin n → Type) [∀ i, Fintype (C i)]
    [∀ i, SampleableType (C i)] [∀ i, DecidableEq (C i)]
    (k : Fin n → ℕ) (f : ((i : Fin n) → C i) → Bool) :
    FreeM (challengeInterface C).withDraw
      (Option (Display.Selected (Display.subsetsOfCard k)
        (fun x => PLift (f x = true)) (challenges C)) × ℕ) :=
  FreeM.findWith (P := challengeInterface C) (F := fun x => PLift (f x = true))
    _ (challengeSelector C k) (fun x => if h : f x then some ⟨h⟩ else none) (challenges C)

section Uniform

variable (C : Fin n → Type) [∀ i, Fintype (C i)] [∀ i, MeasurableSpace (C i)]
  [∀ i, MeasurableSingletonClass (C i)] (ν : (i : Fin n) → Measure (C i))
  (hν : ∀ i c, ν i {c} = (Fintype.card (C i) : ℝ≥0∞)⁻¹)

include hν

/-- The acceptance rate is the weight of the acceptance function under uniform challenges. -/
theorem acceptRate_eq_wpFold_challenges (f : ((i : Fin n) → C i) → Bool) :
    acceptRate f = (challenges C).wpFold (OpSpec.lintegral (P := challengeInterface C) ν)
      fun c => if f c then 1 else 0 :=
  acceptRate_eq_wpFold_lintegral (P := challengeInterface C) ν hν n (fun i => i) f

/-- The success estimate for the fold that runs once
below every challenge: the acceptance rate is at most the threshold error plus its complement
times the probability that the finder returns `k i` accepting challenges at every round. -/
theorem acceptRate_le_thresholdError_add [∀ i, DecidableEq (C i)]
    [∀ i, IsProbabilityMeasure (ν i)] (k : Fin n → ℕ) (f : ((i : Fin n) → C i) → Bool) :
    acceptRate f ≤ thresholdError C k + (1 - thresholdError C k) *
      (challenges C).wpFold
        (OpSpec.finder (P := challengeInterface C) (Display.subsetsOfCard k) ν)
        fun c => if f c then 1 else 0 := by
  have : ∀ i, Nonempty (C i) := fun i => (ν i).nonempty_of_neZero
  have hbound := finder_bound (P := challengeInterface C) (Display.subsetsOfCard k) ν
    (obs := thresholdObstruction C k)
    (fun i G hG => (measure_le_of_not_containsMarked_subsetsOfCard
      (P := challengeInterface C) ν k i (fun c => (hν i c).le) G hG).trans_eq
        (div_eq_mul_inv _ _).symm)
    (f := fun c => if f c then 1 else 0) (fun c => by split <;> simp) (challenges C)
  have hslack : slack (P := challengeInterface C) (thresholdObstruction C k) (challenges C) =
      1 - thresholdError C k := by
    rw [thresholdError_eq_one_sub_slack,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top (slack_le_one _ _)]
  rw [acceptRate_eq_wpFold_challenges C ν hν, ← hslack, thresholdError_eq_one_sub_slack]
  exact hbound

/-- The success and leaf-count bounds hold for any choice of supported children and any
leaf certificate whose presence agrees with the acceptance test. -/
theorem findWith_challenges_bounds [∀ i, DecidableEq (C i)] [∀ i, IsProbabilityMeasure (ν i)]
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i) (f : ((i : Fin n) → C i) → Bool)
    (sel : (Display.subsetsOfCard (P := challengeInterface C) k).Selector)
    {F : ((i : Fin n) → C i) → Type} (leaf : (x : _) → Option (F x))
    (hf : ∀ x, (leaf x).isSome = f x) :
    let run := FreeM.findWith (P := challengeInterface C) _ sel leaf (challenges C)
    let Φ := OpSpec.finderRun (P := challengeInterface C) ν
    (acceptRate f ≤ thresholdError C k + (1 - thresholdError C k) *
      run.wpFold Φ (fun z => if z.1.isSome then 1 else 0)) ∧
    run.wpFold Φ (fun z => (z.2 : ℝ≥0∞)) ≤ ∏ i, (k i : ℝ≥0∞) := by
  intro run Φ
  constructor
  · dsimp only [run, Φ]
    rw [wpFold_findWith_success]
    simpa only [hf] using acceptRate_le_thresholdError_add C ν hν k f
  · exact (wpFold_findWith_count_le (P := challengeInterface C) ν k sel hk hν
      leaf (challenges C)).trans_eq (wpFold_smul_askFin (P := challengeInterface C) ν k n
        (fun i => i))

/-- The bounds for the selected-tree search using the challenge sampler's enumeration. -/
theorem findChallenges_bounds [∀ i, SampleableType (C i)] [∀ i, DecidableEq (C i)]
    [∀ i, IsProbabilityMeasure (ν i)] (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i)
    (f : ((i : Fin n) → C i) → Bool) :
    let run := findChallenges C k f
    let Φ := OpSpec.finderRun (P := challengeInterface C) ν
    (acceptRate f ≤ thresholdError C k + (1 - thresholdError C k) *
      run.wpFold Φ (fun z => if z.1.isSome then 1 else 0)) ∧
    run.wpFold Φ (fun z => (z.2 : ℝ≥0∞)) ≤ ∏ i, (k i : ℝ≥0∞) :=
  findWith_challenges_bounds C ν hν k hk f (challengeSelector C k)
    (F := fun x => PLift (f x = true)) (fun x => if h : f x then some ⟨h⟩ else none)
    (by intro x; split <;> simp_all)

end Uniform

end Challenges

end Rewinding
