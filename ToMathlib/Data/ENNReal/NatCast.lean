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
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (by simp [hm_pos.ne']) (by simp)]
  exact_mod_cast h
