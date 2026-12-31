/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Comp.ChargeWeight
public import VCVio.Quantum.Oracle.ParallelHybrid

/-!
# Finding a sampled disagreement set

A fixed reference oracle is independent of a sampled family of hidden input sets. A pointwise
weighted incidence bound controls both guessing in the reference execution and its total query
weight on those sets. The parallel hybrid argument then bounds finding a hidden set after adaptive
rounds with a pathwise total-point budget. Observers retain the same sampled set as the oracle.

## References

* C. Zalka, *Grover's quantum searching algorithm is optimal*, arXiv:quant-ph/9711070v2, §4.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal Kronecker

namespace Quantum

universe u v w w₁

variable {X Y : Type} {Ω : Type*} [Fintype Ω]

private theorem sum_mul_indicator_mem_le (weights : Ω → ℝ) (hw : ∀ ω, 0 ≤ weights ω)
    (S : Ω → Set X) (δ : ℝ)
    (hS : ∀ z, ∑ ω, (S ω).indicator (fun _ ↦ weights ω) z ≤ δ) (z : X) :
    ∑ ω, ENNReal.ofReal (weights ω) *
      Set.indicator {True} (1 : Prop → ℝ≥0∞) (z ∈ S ω) ≤ ENNReal.ofReal δ := by
  classical
  have hn (ω : Ω) : 0 ≤ (S ω).indicator (fun _ ↦ weights ω) z := by
    by_cases hz : z ∈ S ω <;> simp [hz, hw]
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal (hS z))
  rw [ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ hn ω]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hz : z ∈ S ω <;> simp [hz]

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- A reference execution independent of the hidden set can guess membership only at the
weighted incidence rate. Its missing mass is not renormalized. -/
theorem sum_mul_evalDistMap_mem_le (R : QuantumRuntime (qromBatchSpec X Y))
    (I : L.Interp) (weights : Ω → ℝ) (hw : ∀ ω, 0 ≤ weights ω)
    (S : Ω → Set X) (δ : ℝ)
    (hS : ∀ z, ∑ ω, (S ω).indicator (fun _ ↦ weights ω) z ≤ δ)
    (x : QuantumComp L (qromBatchSpec X Y) W A) (ρ : SubState A)
    (guess : (Σ B, W B) → X) :
    ∑ ω, ENNReal.ofReal (weights ω) *
      R.evalDistMap I x ρ (fun leaf ↦ guess leaf ∈ S ω) {True} ≤ ENNReal.ofReal δ := by
  simp only [QuantumRuntime.evalDistMap_apply _ _ _ _ _ (MeasurableSet.singleton True),
    ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  calc
    _ ≤ ∑' leaf, ENNReal.ofReal (R.jointPost I x ρ leaf).matrix.trace.re * ENNReal.ofReal δ := by
      refine tsum_le_tsum fun leaf ↦ ?_
      simp only [mul_left_comm (ENNReal.ofReal (weights _)), ← Finset.mul_sum]
      gcongr
      exact sum_mul_indicator_mem_le weights hw S δ hS (guess leaf)
    _ = (∑' leaf, ENNReal.ofReal (R.jointPost I x ρ leaf).matrix.trace.re) * ENNReal.ofReal δ :=
      ENNReal.tsum_mul_right
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by
      simpa only [QuantumRuntime.evalDistMap_apply _ _ _ _ _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one] using
        measure_univ_le (R.evalDistMap I x ρ (fun _ ↦ ())))

/-- Averaging sampled input sets in one fixed execution preserves a total-point budget.
The reference runtime, program and input state are independent of the sampled set. -/
theorem tsum_sum_mul_queryWeight_parallelInputWeight_le_of_isPointBound
    (R : QuantumRuntime (qromBatchSpec X Y)) (I : L.Interp)
    (weights : Ω → ℝ) (hw : ∀ ω, 0 ≤ weights ω) (S : Ω → Set X)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hS : ∀ z, ∑ ω, (S ω).indicator (fun _ ↦ weights ω) z ≤ δ)
    {x : QuantumComp L (qromBatchSpec X Y) W A} {Q : ℕ} (hQ : x.IsPointBound Q)
    (ρ : SubState (A × R.D)) :
    ∑' j, ∑ ω, ENNReal.ofReal (weights ω) *
      R.queryWeight I (parallelInputWeight (D := R.D) (S ω)) x ρ.matrix j ≤
        ENNReal.ofReal δ * Q := by
  let avgWeight : ∀ i : (qromBatchSpec X Y).Port,
      Matrix ((qromBatchSpec X Y).In i × R.D) ((qromBatchSpec X Y).In i × R.D) ℂ → ℝ≥0∞ :=
    fun i σ ↦ ∑ ω, ENNReal.ofReal (weights ω) *
    parallelInputWeight (D := R.D) (S ω) i σ
  have he (j : ℕ) :
      (∑ ω, ENNReal.ofReal (weights ω) * R.queryWeight I
        (parallelInputWeight (D := R.D) (S ω)) x ρ.matrix j) =
        R.queryWeight I avgWeight x ρ.matrix j := by
    simpa only [← QuantumRuntime.queryWeight_const_mul, tsum_fintype] using R.tsum_queryWeight I
      (fun ω i σ ↦ ENNReal.ofReal (weights ω) * parallelInputWeight (D := R.D) (S ω) i σ)
      x ρ.matrix j
  calc
    _ = R.totalWeight I avgWeight x ρ.matrix := by simp only [QuantumRuntime.totalWeight, he]
    _ ≤ ∑' j, R.queryWeight I
        (fun i σ ↦ ENNReal.ofReal δ * (i.2 * ENNReal.ofReal σ.trace.re)) x ρ.matrix j := by
      refine tsum_le_tsum fun j ↦ R.queryWeight_mono I (fun i σ hσ ↦ ?_) x ρ.posSemidef j
      exact (sum_mul_parallelInputWeight_le weights hw S δ hδ hS i hσ).trans_eq (by ring)
    _ = ENNReal.ofReal δ * R.totalWeight I
        (fun i σ ↦ i.2 * ENNReal.ofReal σ.trace.re) x ρ.matrix := by
      simp only [QuantumRuntime.totalWeight, QuantumRuntime.queryWeight_const_mul,
        ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal δ * (Q * ENNReal.ofReal ρ.matrix.trace.re) := by
      gcongr
      exact R.totalWeight_le_of_isPointBound I (fun _ _ _ ↦ le_rfl) hQ ρ.posSemidef
    _ ≤ _ := by
      gcongr
      exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one)

variable [AddCommGroup Y]

private theorem four_rpow_inv_two : (4 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 := by
  rw [show (4 : ℝ≥0∞) = 2 ^ (2 : ℝ) by norm_num, ENNReal.rpow_rpow_inv two_ne_zero]

/-- Weighted root hybrid for arbitrary challenge-dependent events and programs whose
reference query weights agree on every input operator with one fixed query-bounded program.
The reference program and its input state are independent of the sampled disagreement set.
The challenge weights need not be normalized. -/
theorem rpow_inv_two_sum_mul_evalDistMap_parallel_le_of_queryWeight_eq
    {V : QReg → Type w₁}
    (I : L.Interp) (reference : X → Y) (oracles : Ω → X → Y)
    (weights : Ω → ℝ) (hw : ∀ ω, 0 ≤ weights ω) (S : Ω → Set X)
    (hsupport : ∀ ω z, z ∉ S ω → oracles ω z = reference z)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hS : ∀ z, ∑ ω, (S ω).indicator (fun _ ↦ weights ω) z ≤ δ)
    {x : QuantumComp L (qromBatchSpec X Y) W A} {q Q : ℕ}
    (hq : x.IsTotalQueryBound q) (hQ : x.IsPointBound Q) (ρ : SubState A)
    (experiments : Ω → QuantumComp L (qromBatchSpec X Y) V A)
    (hweight : ∀ ω (σ : Matrix (A × (parallelOracleRuntime reference).D)
      (A × (parallelOracleRuntime reference).D) ℂ) j,
      (parallelOracleRuntime reference).queryWeight I
        (parallelInputWeight (D := (parallelOracleRuntime reference).D) (S ω))
        (experiments ω) σ j =
      (parallelOracleRuntime reference).queryWeight I
        (parallelInputWeight (D := (parallelOracleRuntime reference).D) (S ω)) x σ j)
    {γ : Type*} [MeasurableSpace γ] (f : Ω → (Σ B, V B) → γ)
    {s : Set γ} (hs : MeasurableSet s) :
    (∑ ω, ENNReal.ofReal (weights ω) *
      (parallelOracleRuntime (oracles ω)).evalDistMap I (experiments ω) ρ (f ω) s)
        ^ (2⁻¹ : ℝ) ≤
      (∑ ω, ENNReal.ofReal (weights ω) *
        (parallelOracleRuntime reference).evalDistMap I (experiments ω) ρ (f ω) s)
          ^ (2⁻¹ : ℝ) +
      2 * ((q : ℝ≥0∞) * Q * ENNReal.ofReal δ) ^ (2⁻¹ : ℝ) := by
  classical
  let R := parallelOracleRuntime reference
  let τ : SubState (A × R.D) := ρ.prod (SubState.basis ())
  let c (ω : Ω) := ENNReal.ofReal (weights ω)
  let p (ω : Ω) := c ω * (parallelOracleRuntime (oracles ω)).evalDistMap I
    (experiments ω) ρ (f ω) s
  let a (ω : Ω) := c ω * R.evalDistMap I (experiments ω) ρ (f ω) s
  let m (j : ℕ) (ω : Ω) := c ω *
    (4 * R.queryWeight I (parallelInputWeight (D := R.D) (S ω)) x τ.matrix j)
  have hcut : ∀ j, q ≤ j → ∀ ω, m j ω = 0 := by
    intro j hj ω
    dsimp only [m]
    rw [R.queryWeight_eq_zero_of_isTotalQueryBound I hq hj τ.matrix, mul_zero, mul_zero]
  have hm : ∑' j, ∑' ω, m j ω ≤ 4 * (ENNReal.ofReal δ * Q) := by
    calc
      _ = 4 * ∑' j, ∑ ω, c ω *
          R.queryWeight I (parallelInputWeight (D := R.D) (S ω)) x τ.matrix j := by
        simp only [m, tsum_fintype, ← ENNReal.tsum_mul_left, Finset.mul_sum]
        apply tsum_congr
        intro j
        apply Finset.sum_congr rfl
        intro ω _
        ring
      _ ≤ _ := mul_le_mul le_rfl
        (tsum_sum_mul_queryWeight_parallelInputWeight_le_of_isPointBound
          R I weights hw S δ hδ hS hQ τ) bot_le bot_le
  have hh (ω : Ω) : p ω ^ (2⁻¹ : ℝ) ≤ a ω ^ (2⁻¹ : ℝ) +
      ∑' j, m j ω ^ (2⁻¹ : ℝ) := by
    have h := rpow_inv_two_evalDistMap_parallel_le_support I (oracles ω) reference (S ω)
      (hsupport ω) (experiments ω) ρ (f ω) hs
    simp_rw [hweight ω] at h
    calc
      _ = c ω ^ (2⁻¹ : ℝ) *
          (parallelOracleRuntime (oracles ω)).evalDistMap I
            (experiments ω) ρ (f ω) s ^ (2⁻¹ : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ ≤ c ω ^ (2⁻¹ : ℝ) * (R.evalDistMap I
          (experiments ω) ρ (f ω) s ^ (2⁻¹ : ℝ) +
            ∑' j, (4 * R.queryWeight I (parallelInputWeight (D := R.D) (S ω))
              x τ.matrix j) ^ (2⁻¹ : ℝ)) := mul_le_mul le_rfl h bot_le bot_le
      _ = _ := by
        simp only [a, m, mul_add, ENNReal.tsum_mul_left,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have hroot := rpow_inv_two_tsum_le_of_le_add_tsum_of_cutoff p a m q hcut hh
  have herr : ((q : ℝ≥0∞) * (4 * (ENNReal.ofReal δ * Q))) ^ (2⁻¹ : ℝ) =
      2 * ((q : ℝ≥0∞) * Q * ENNReal.ofReal δ) ^ (2⁻¹ : ℝ) := by
    rw [show (q : ℝ≥0∞) * (4 * (ENNReal.ofReal δ * Q)) =
        4 * ((q : ℝ≥0∞) * Q * ENNReal.ofReal δ) by ring,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rw [four_rpow_inv_two]
  simpa only [p, a, tsum_fintype, herr] using
    hroot.trans (add_le_add le_rfl
      (ENNReal.rpow_le_rpow (mul_le_mul le_rfl hm bot_le bot_le) (by norm_num)))

/-- Arbitrary final events admit an averaged root comparison at a round-and-point budget.
The program and its input are fixed independently of the sampled disagreement set; the
observation may retain that set and all other sampled challenge data. -/
theorem rpow_inv_two_sum_mul_evalDistMap_parallel_le_of_isPointBound
    (I : L.Interp) (reference : X → Y) (oracles : Ω → X → Y)
    (weights : Ω → ℝ) (hw : ∀ ω, 0 ≤ weights ω) (S : Ω → Set X)
    (hsupport : ∀ ω z, z ∉ S ω → oracles ω z = reference z)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hS : ∀ z, ∑ ω, (S ω).indicator (fun _ ↦ weights ω) z ≤ δ)
    {x : QuantumComp L (qromBatchSpec X Y) W A} {q Q : ℕ}
    (hq : x.IsTotalQueryBound q) (hQ : x.IsPointBound Q)
    (ρ : SubState A) {γ : Type*} [MeasurableSpace γ]
    (f : Ω → (Σ B, W B) → γ) {s : Set γ} (hs : MeasurableSet s) :
    (∑ ω, ENNReal.ofReal (weights ω) *
      (parallelOracleRuntime (oracles ω)).evalDistMap I x ρ (f ω) s) ^ (2⁻¹ : ℝ) ≤
      (∑ ω, ENNReal.ofReal (weights ω) *
        (parallelOracleRuntime reference).evalDistMap I x ρ (f ω) s) ^ (2⁻¹ : ℝ) +
      2 * ((q : ℝ≥0∞) * Q * ENNReal.ofReal δ) ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_sum_mul_evalDistMap_parallel_le_of_queryWeight_eq I reference oracles
    weights hw S hsupport δ hδ hS hq hQ ρ (fun _ ↦ x) (fun _ _ _ ↦ rfl) f hs

/-- Finding a sampled hidden set after adaptive parallel calls. A single reference oracle,
program, initial state and guess are held fixed across the sampled sets. The incidence
hypothesis supplies the guessing rate and the expected query-union weight. The weights need
not be normalized; the conclusion is an unconditional weighted sum of success probabilities. -/
theorem sum_mul_evalDistMap_mem_parallel_le_of_isPointBound
    (I : L.Interp) (reference : X → Y) (oracles : Ω → X → Y)
    (weights : Ω → ℝ) (hw : ∀ ω, 0 ≤ weights ω) (S : Ω → Set X)
    (hsupport : ∀ ω z, z ∉ S ω → oracles ω z = reference z)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hS : ∀ z, ∑ ω, (S ω).indicator (fun _ ↦ weights ω) z ≤ δ)
    {x : QuantumComp L (qromBatchSpec X Y) W A} {q Q : ℕ}
    (hq : x.IsTotalQueryBound q) (hQ : x.IsPointBound Q)
    (ρ : SubState A) (guess : (Σ B, W B) → X) :
    ∑ ω, ENNReal.ofReal (weights ω) *
      (parallelOracleRuntime (oracles ω)).evalDistMap I x ρ
        (fun leaf ↦ guess leaf ∈ S ω) {True} ≤
      ENNReal.ofReal δ * ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  have hroot := rpow_inv_two_sum_mul_evalDistMap_parallel_le_of_isPointBound
    I reference oracles weights hw S hsupport δ hδ hS hq hQ ρ
    (fun ω leaf ↦ guess leaf ∈ S ω) (MeasurableSet.singleton True)
  grw [sum_mul_evalDistMap_mem_le (parallelOracleRuntime reference) I weights hw S δ hS x ρ
    guess] at hroot
  refine (ENNReal.rpow_le_rpow_iff (z := 2⁻¹) (by norm_num)).mp (hroot.trans_eq ?_)
  simp only [ENNReal.ofReal_pow (show (0 : ℝ) ≤ 1 + 2 * √(q * Q) by positivity),
    ← ENNReal.rpow_two, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 2⁻¹ by norm_num),
    ENNReal.rpow_rpow_inv two_ne_zero]
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_rpow_inv_two, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  ring

end Quantum
