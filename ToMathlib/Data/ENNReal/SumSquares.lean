/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ToMathlib.MeasureTheory.Integral.Quadratic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Sum-of-squares inequalities for `ℝ≥0∞`

Cauchy-Schwarz-style inequalities relating sums, products, and squares over `ℝ≥0∞`.
These are used in the forking lemma and other game-hopping arguments.
-/

@[expose] public section

open Finset ENNReal MeasureTheory

namespace ENNReal

/-- The `ℝ≥0∞` form of Mathlib's root `two_mul_le_add_sq`. The root lemma requires strict
multiplication and additive order reflection, which fail in the presence of `⊤`. -/
lemma two_mul_le_add_sq (a b : ℝ≥0∞) :
    2 * a * b ≤ a ^ 2 + b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp [top_pow, top_add, le_top]
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp [top_pow, add_top, le_top]
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast _root_.two_mul_le_add_sq a b

/-- The `ℝ≥0∞` form of Mathlib's root `sq_sum_le_card_mul_sum_sq`
(`Mathlib/Algebra/Order/Chebyshev`), whose strict ordered-semiring assumptions exclude `ℝ≥0∞`. -/
lemma sq_sum_le_card_mul_sum_sq {ι' : Type*}
    (s : Finset ι') (f : ι' → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  let : MeasurableSpace ι' := ⊤
  simpa [lintegral_finsetSum_measure, lintegral_dirac, sum_apply,
    mul_comm] using
    (sq_lintegral_le_lintegral_sq_mul (μ := ∑ i ∈ s, Measure.dirac i)
      (f := f) Measurable.of_discrete.aemeasurable)

/-- Divided Cauchy-Schwarz: `(∑ i, f i)² / card ≤ ∑ i, (f i)²`. Derived from
`sq_sum_le_card_mul_sum_sq` by dividing both sides by `s.card`. Holds unconditionally in
`ℝ≥0∞`: when `s = ∅` the left-hand side reduces to `0 / 0 = 0`. -/
lemma sq_sum_div_card_le_sum_sq {ι' : Type*}
    (s : Finset ι') (f : ι' → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ 2 / (s.card : ℝ≥0∞) ≤ ∑ i ∈ s, f i ^ 2 :=
  ENNReal.div_le_of_le_mul' (sq_sum_le_card_mul_sum_sq s f)

/-- The finite aggregation step common to forking lemmas: divided
Cauchy--Schwarz controls the square term, while the collision penalty
distributes over the selector fibers. -/
lemma mul_tsub_inv_le_sum_sq_sub_div {ι' : Type*}
    (s : Finset ι') (f : ι' → ℝ≥0∞) (h : ℝ≥0∞)
    (hsum : (∑ i ∈ s, f i) ≠ ⊤) :
    (∑ i ∈ s, f i) *
        ((∑ i ∈ s, f i) / (s.card : ℝ≥0∞) - h⁻¹) ≤
      ∑ i ∈ s, (f i ^ 2 - f i / h) := by
  rw [ENNReal.mul_sub fun _ _ ↦ hsum, ← mul_div_assoc, ← sq, tsub_le_iff_right]
  calc
    (∑ i ∈ s, f i) ^ 2 / (s.card : ℝ≥0∞) ≤ ∑ i ∈ s, f i ^ 2 := sq_sum_div_card_le_sum_sq s f
    _ ≤ ∑ i ∈ s, (f i ^ 2 - f i / h + f i / h) := Finset.sum_le_sum fun _ _ ↦ le_tsub_add
    _ = ∑ i ∈ s, (f i ^ 2 - f i / h) + (∑ i ∈ s, f i) * h⁻¹ := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]

lemma sq_tsum_le_tsum_mul_tsum {α : Type*} (w f : α → ℝ≥0∞) :
    (∑' a, w a * f a) ^ 2 ≤ (∑' a, w a) * ∑' a, w a * f a ^ 2 := by
  let : MeasurableSpace α := ⊤
  simpa [lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    Measure.sum_apply, mul_comm] using
    (sq_lintegral_le_lintegral_sq_mul (μ := Measure.sum fun a ↦ w a • Measure.dirac a)
      (f := f) Measurable.of_discrete.aemeasurable)

lemma sq_tsum_le_tsum_sq {α : Type*} (w f : α → ℝ≥0∞) (hw : ∑' a, w a ≤ 1) :
    (∑' a, w a * f a) ^ 2 ≤ ∑' a, w a * f a ^ 2 :=
  calc (∑' a, w a * f a) ^ 2
    _ ≤ (∑' a, w a) * ∑' a, w a * f a ^ 2 := sq_tsum_le_tsum_mul_tsum w f
    _ ≤ 1 * ∑' a, w a * f a ^ 2 := by gcongr
    _ = ∑' a, w a * f a ^ 2 := one_mul _

/-- A simple ENNReal upper bound used in the forking lemma: if `a ≤ 1` and `q ≥ 1`, then
`a * (a / q - r)` is still bounded by `1`, regardless of `r`. -/
lemma mul_tsub_div_le_one {a q r : ℝ≥0∞} (ha : a ≤ 1) (hq : 1 ≤ q) :
    a * (a / q - r) ≤ 1 :=
  mul_le_of_le_one_of_le ha <|
    tsub_le_self.trans (ENNReal.div_le_of_le_mul (by simpa using ha.trans hq))

end ENNReal
