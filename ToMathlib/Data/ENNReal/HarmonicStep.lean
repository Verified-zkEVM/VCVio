/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Harmonic linearisation of a square-root step

If a nonnegative quantity grows at most additively in square root, `√p' ≤ √p + √a`, then its
quotient by a step counter grows at most linearly: `p' / (t + 1) ≤ p / t + a`. Summing along a
sequence of steps turns a square-root growth bound into a linear potential `p / t` paying `a` per
step.

The `ℝ≥0∞` form allows the counter `t = 0`: then `p / 0 = ⊤` unless `p = 0`, and for `p = 0` the
hypothesis already reads `p' ≤ a`.
-/

public section

open scoped ENNReal

/-- **Harmonic step.** A square-root growth `p' ≤ (√p + √a) ^ 2` raises the quotient by the step
counter at most by `a`: `p' / (t + 1) ≤ p / t + a`. -/
theorem Real.div_add_one_le_div_add_of_le_sqrt_add_sq {p p' a t : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a)
    (ht : 0 < t) (h : p' ≤ (√p + √a) ^ 2) :
    p' / (t + 1) ≤ p / t + a := by
  have hsq : (√p + √a) ^ 2 = p + a + 2 * (√p * √a) := by
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt ha]
  have amgm : 2 * (√p * √a) ≤ p / t + t * a := by
    have : 2 * t * (√p * √a) ≤ p + t ^ 2 * a := by
      nlinarith [Real.sq_sqrt hp, Real.sq_sqrt ha, sq_nonneg (√p - t * √a)]
    rw [div_add' _ _ _ ht.ne', le_div_iff₀ ht]
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  have e : (p / t + a) * (t + 1) = p + a + (p / t + t * a) := by
    field_simp
    ring
  rw [e]
  linarith

/-- **Harmonic step in `ℝ≥0∞`.** If the square root of `S'` exceeds that of `S` by at most the
square root of `x`, then `S' / (t + 1) ≤ S / t + x` for every natural counter `t`, including
`t = 0`. -/
theorem ENNReal.div_add_one_le_div_add_of_rpow_le {S S' x : ℝ≥0∞} (t : ℕ)
    (h : S' ^ (2⁻¹ : ℝ) ≤ S ^ (2⁻¹ : ℝ) + x ^ (2⁻¹ : ℝ)) :
    S' / ((t : ℝ≥0∞) + 1) ≤ S / t + x := by
  have rpow_half {y : ℝ} (hy : 0 ≤ y) : ENNReal.ofReal y ^ (2⁻¹ : ℝ) = ENNReal.ofReal √y := by
    rw [ENNReal.ofReal_rpow_of_nonneg hy (by norm_num), Real.sqrt_eq_rpow, one_div]
  have square (y : ℝ≥0∞) : (y ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) = y := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (2⁻¹ : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  have hsq : S' ≤ (S ^ (2⁻¹ : ℝ) + x ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) := by
    simpa only [square] using pow_le_pow_left' h 2
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [Nat.cast_zero, zero_add, div_one]
    by_cases hS : S = 0
    · subst hS
      rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_add, square] at hsq
      simpa using hsq
    · rw [ENNReal.div_zero hS, top_add]
      exact le_top
  by_cases hS : S = ⊤
  · rw [hS, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top t), top_add]
    exact le_top
  by_cases hx : x = ⊤
  · rw [hx, add_top]
    exact le_top
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_toReal hx] at hsq ⊢
  rw [rpow_half ENNReal.toReal_nonneg, rpow_half ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (by positivity)] at hsq
  have hS' : S' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsq
  rw [← ENNReal.ofReal_toReal hS'] at hsq ⊢
  have hr := Real.div_add_one_le_div_add_of_le_sqrt_add_sq ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ht' ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsq)
  have e1 : ENNReal.ofReal S'.toReal / ((t : ℝ≥0∞) + 1) =
      ENNReal.ofReal (S'.toReal / (t + 1)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity)
      zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have e2 : ENNReal.ofReal S.toReal / (t : ℝ≥0∞) = ENNReal.ofReal (S.toReal / t) := by
    rw [ENNReal.ofReal_div_of_pos ht', ENNReal.ofReal_natCast]
  rw [e1, e2, ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hr
