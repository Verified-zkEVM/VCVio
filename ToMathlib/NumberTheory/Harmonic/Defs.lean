/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.Positivity

/-!
# Monotonicity and sign of the harmonic numbers

The harmonic numbers `harmonic n = ∑_{i < n} (i + 1)⁻¹` are nonnegative and increase with `n`:
every added term is positive.
-/

public section

/-- The harmonic numbers are monotone. -/
theorem harmonic_mono : Monotone harmonic :=
  monotone_nat_of_le_succ fun n => by
    rw [harmonic_succ]
    exact le_add_of_nonneg_right (by positivity)

/-- The harmonic numbers are nonnegative. -/
theorem harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n := by
  unfold harmonic
  positivity
