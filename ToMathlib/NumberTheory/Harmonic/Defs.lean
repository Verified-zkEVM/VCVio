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
# Monotonicity of the harmonic numbers

The harmonic numbers `harmonic n = ∑_{i < n} (i + 1)⁻¹` increase with `n`: every added term is
positive.
-/

public section

/-- The harmonic numbers are monotone. -/
theorem harmonic_mono : Monotone harmonic :=
  monotone_nat_of_le_succ fun n => by
    rw [harmonic_succ]
    exact le_add_of_nonneg_right (by positivity)

/-- A smaller index has a smaller harmonic number. -/
theorem harmonic_le_harmonic {m n : ℕ} (h : m ≤ n) : harmonic m ≤ harmonic n :=
  harmonic_mono h
