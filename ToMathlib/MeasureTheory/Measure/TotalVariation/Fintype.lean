/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

module

public import ToMathlib.MeasureTheory.Measure.Coupling.Maximal

/-!
# Statistical distance on a finite type

On a finite type with measurable singletons, the statistical distance between probability
measures is half the L1 distance of their point masses. The formula follows from the
finite-support expression `MeasureTheory.Measure.statEDist_eq_sum_tsub`, applied in both
directions.
-/

public section

noncomputable section

open ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α]

/-- On a finite type, the statistical distance between probability measures is half of the L1
distance of their point masses. -/
theorem statDist_eq_half_sum_abs (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    μ.statDist ν = (∑ x, |(μ {x}).toReal - (ν {x}).toReal|) / 2 := by
  have h2 : μ.statEDist ν * 2 = ∑ x, ENNReal.absDiff (μ {x}) (ν {x}) := by
    rw [mul_two]
    nth_rw 2 [statEDist_comm]
    rw [statEDist_eq_sum_tsub (F := Finset.univ) (by simp) (by simp),
      statEDist_eq_sum_tsub (F := Finset.univ) (by simp) (by simp), ← Finset.sum_add_distrib]
    rfl
  have hfin (x : α) : ENNReal.absDiff (μ {x}) (ν {x}) ≠ ⊤ := by
    unfold ENNReal.absDiff
    finiteness
  rw [Measure.statDist, _root_.eq_div_iff two_ne_zero, ← ENNReal.toReal_ofNat,
    ← ENNReal.toReal_mul, h2, ENNReal.toReal_sum fun x _ => hfin x]
  exact Finset.sum_congr rfl fun x _ =>
    ENNReal.absDiff_toReal (measure_ne_top _ _) (measure_ne_top _ _)

end MeasureTheory.Measure
