/-
Copyright (c) 2024 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Katerina Hristova, Aristotle, Quang Dao
-/

module
public import Mathlib.Algebra.Order.Ring.NNRat
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Real

/-!
# Ratios of natural numbers in `ℝ≥0∞`

Comparisons of quotients of natural-number casts, as they arise when a probability is a ratio of
two counts.
-/

public section

open scoped ENNReal

/-- If `k * m ≤ d * n` with `m > 0`, then `k / n ≤ d / m` in `ℝ≥0∞`. -/
lemma ENNReal.div_le_div_of_mul_le {k n d m : ℕ}
    (hm_pos : 0 < m) (h : k * m ≤ d * n) :
    (k : ℝ≥0∞) / n ≤ d / m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hk : k = 0 := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · exact hk
      · simp at h; omega
    simp [hk]
  rw [ENNReal.div_le_iff_le_mul] <;> norm_cast
  · rw [← ENNReal.toReal_le_toReal] <;> norm_num
    · rw [div_mul_eq_mul_div, le_div_iff₀] <;> norm_cast
    · exact ENNReal.mul_ne_top (ENNReal.div_ne_top (by aesop) (by aesop)) (by aesop)
  · grind
  · exact Or.inl <| ENNReal.natCast_ne_top _
