/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Tail sums for natural-valued observables

The expectation of a measurable natural-valued observable is the sum of its tail measures.
The underlying measure and measurable space are arbitrary.
-/

public section

namespace MeasureTheory

open scoped ENNReal

/-- The integral of a measurable natural-valued observable is the sum of the measures of its
strict upper tails. No finiteness or probability assumption is needed. -/
theorem lintegral_coe_nat_eq_tsum {α : Type*} [MeasurableSpace α]
    {f : α → ℕ} (hf : Measurable f) (μ : Measure α) :
    ∫⁻ a, (f a : ℝ≥0∞) ∂μ = ∑' i : ℕ, μ {a | i < f a} := by
  have hs (i : ℕ) : MeasurableSet {a | i < f a} := hf (.of_discrete (s := Set.Ioi i))
  simp_rw [← lintegral_indicator_one (hs _)]
  rw [← lintegral_tsum fun i ↦ (measurable_one.indicator (hs i)).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (f a)) (by simp),
    Finset.sum_congr rfl fun i hi ↦ Set.indicator_of_mem (Finset.mem_range.1 hi) _]
  simp

end MeasureTheory
