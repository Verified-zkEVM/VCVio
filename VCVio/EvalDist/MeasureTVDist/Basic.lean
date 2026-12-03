/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module

public import ToMathlib.MeasureTheory.Measure.TotalVariation
public import VCVio.EvalDist.Defs.Measure.Core

/-!
# Total variation of successful-output measures

This file defines the total variation distance (statistical distance) between two computations
`mx my : m α`, for any monad `m` with `EvalDistSemantics m`. It compares the measures `𝒟[mx]` and
`𝒟[my]` of successful outputs: the distance is the largest difference `|𝒟[mx] s - 𝒟[my] s|` over
the sets `s` that are measurable for the given `MeasurableSpace α`. The measures may have total
mass below one, and the missing mass (failure) counts: taking `s = Set.univ` shows that the
distance is at least the difference of the two success probabilities.

`measureETVDist` takes values in `ℝ≥0∞` and `measureTVDist` is its real value. They are
`Measure.statEDist` and `Measure.statDist` of the two output measures, defined in
`ToMathlib/MeasureTheory/Measure/TotalVariation.lean`. On probability measures
`Measure.statEDist` is half of Mathlib's variation distance `MeasureTheory.etvDist`
(`MeasureTheory.etvDist_eq_two_mul_statEDist`, in
`ToMathlib/MeasureTheory/Measure/TotalVariation/Variation.lean`). `discreteTVDist`, in
`VCVio/EvalDist/DiscreteTVDist.lean`, is `measureTVDist` with the discrete σ-algebra on `α`.
The results here assume neither a countable output type nor computations that never fail.

## Main definitions

* `measureETVDist mx my`: the total variation distance of the output measures, in `ℝ≥0∞`.
* `measureTVDist mx my`: the same distance in `ℝ`.

## Main statements

* `measureETVDist_eq_zero_iff`: the distance is zero exactly when `𝒟[mx] = 𝒟[my]`.
* `measureETVDist_le_one`, `measureTVDist_triangle`: the distance is at most one and satisfies the
  triangle inequality.
* `measure_absDiff_apply_le_measureETVDist`: the probabilities of a measurable event under the two
  computations differ by at most the distance.
* `measureTVDist_pure_pure`: `pure a` and `pure b` are at distance zero if `a = b` and one
  otherwise, when the measurable sets of `α` separate points.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

universe u v

variable {m : Type u → Type v} {α : Type u}

/-- The total variation distance between `mx` and `my`, in `ℝ≥0∞`: the supremum of
`ENNReal.absDiff (𝒟[mx] s) (𝒟[my] s)` over the measurable sets `s` of the given
`MeasurableSpace α`. It is `Measure.statEDist` of the two measures of successful outputs, and
it counts a difference in failure probability. It is at most one (`measureETVDist_le_one`). -/
@[expose]
noncomputable def measureETVDist [EvalDistSemantics m] [MeasurableSpace α]
    (mx my : m α) : ℝ≥0∞ :=
  Measure.statEDist (𝒟[mx]) (𝒟[my])

/-- The total variation distance between `mx` and `my`, in `ℝ`: the real value of
`measureETVDist mx my` (`measureTVDist_eq_toReal_measureETVDist`), which is finite. It is
`Measure.statDist` of the two measures of successful outputs, with the measurable sets of the
given `MeasurableSpace α`. -/
@[expose]
noncomputable def measureTVDist [EvalDistSemantics m] [MeasurableSpace α]
    (mx my : m α) : ℝ :=
  Measure.statDist (𝒟[mx]) (𝒟[my])

@[simp]
theorem measureETVDist_self [EvalDistSemantics m] [MeasurableSpace α] (mx : m α) :
    measureETVDist mx mx = 0 :=
  Measure.statEDist_self _

theorem measureETVDist_comm [EvalDistSemantics m] [MeasurableSpace α] (mx my : m α) :
    measureETVDist mx my = measureETVDist my mx :=
  Measure.statEDist_comm _ _

theorem measureETVDist_triangle [EvalDistSemantics m] [MeasurableSpace α]
    (mx my mz : m α) :
    measureETVDist mx mz ≤ measureETVDist mx my + measureETVDist my mz :=
  Measure.statEDist_triangle _ _ _

/-- Two computations are at distance zero exactly when their measures of successful outputs are
equal. -/
@[simp]
theorem measureETVDist_eq_zero_iff [EvalDistSemantics m] [MeasurableSpace α]
    (mx my : m α) : measureETVDist mx my = 0 ↔ 𝒟[mx] = 𝒟[my] :=
  Measure.statEDist_eq_zero_iff

/-- The distance is at most one, because both output measures have total mass at most one. -/
theorem measureETVDist_le_one [EvalDistSemantics m] [MeasurableSpace α] (mx my : m α) :
    measureETVDist mx my ≤ 1 :=
  Measure.statEDist_le_one _ _ (evalDist_apply_univ_le_one mx) (evalDist_apply_univ_le_one my)

theorem measureETVDist_ne_top [EvalDistSemantics m] [MeasurableSpace α] (mx my : m α) :
    measureETVDist mx my ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (measureETVDist_le_one mx my)

/-- Real total variation is the real part of the extended one. -/
theorem measureTVDist_eq_toReal_measureETVDist [EvalDistSemantics m] [MeasurableSpace α]
    (mx my : m α) : measureTVDist mx my = (measureETVDist mx my).toReal := rfl

@[simp]
theorem measureTVDist_self [EvalDistSemantics m] [MeasurableSpace α] (mx : m α) :
    measureTVDist mx mx = 0 :=
  Measure.statDist_self _

theorem measureTVDist_comm [EvalDistSemantics m] [MeasurableSpace α] (mx my : m α) :
    measureTVDist mx my = measureTVDist my mx :=
  Measure.statDist_comm _ _

theorem measureTVDist_nonneg [EvalDistSemantics m] [MeasurableSpace α] (mx my : m α) :
    0 ≤ measureTVDist mx my :=
  Measure.statDist_nonneg _ _

theorem measureTVDist_triangle [EvalDistSemantics m] [MeasurableSpace α]
    (mx my mz : m α) :
    measureTVDist mx mz ≤ measureTVDist mx my + measureTVDist my mz :=
  Measure.statDist_triangle _ _ _
    (evalDist_apply_univ_le_one mx) (evalDist_apply_univ_le_one my)
    (evalDist_apply_univ_le_one mz)

theorem measureTVDist_le_one [EvalDistSemantics m] [MeasurableSpace α] (mx my : m α) :
    measureTVDist mx my ≤ 1 :=
  Measure.statDist_le_one _ _ (evalDist_apply_univ_le_one mx) (evalDist_apply_univ_le_one my)

@[simp]
theorem measureTVDist_eq_zero_iff [EvalDistSemantics m] [MeasurableSpace α]
    (mx my : m α) : measureTVDist mx my = 0 ↔ 𝒟[mx] = 𝒟[my] :=
  Measure.statDist_eq_zero_iff _ _
    (evalDist_apply_univ_le_one mx) (evalDist_apply_univ_le_one my)

/-- Two `pure` computations returning distinct values are at extended TV one, on a space whose
measurable sets separate points. -/
theorem measureETVDist_pure_pure_of_ne [Monad m] [EvalDistSemantics m]
    [LawfulPureEvalDistSemantics m] [MeasurableSpace α] [MeasurableSpace.SeparatesPoints α]
    {a b : α} (h : a ≠ b) : measureETVDist (pure a : m α) (pure b) = 1 := by
  rw [measureETVDist, evalDist_pure, evalDist_pure, Measure.statEDist_dirac_dirac_of_ne h]

/-- Two `pure` computations returning distinct values are at TV one, on a space whose measurable
sets separate points. -/
theorem measureTVDist_pure_pure_of_ne [Monad m] [EvalDistSemantics m]
    [LawfulPureEvalDistSemantics m] [MeasurableSpace α] [MeasurableSpace.SeparatesPoints α]
    {a b : α} (h : a ≠ b) : measureTVDist (pure a : m α) (pure b) = 1 := by
  rw [measureTVDist_eq_toReal_measureETVDist, measureETVDist_pure_pure_of_ne h]
  simp

/-- Two `pure` computations are at extended TV zero when they return the same value and one
otherwise, on a space whose measurable sets separate points. -/
theorem measureETVDist_pure_pure [Monad m] [EvalDistSemantics m] [LawfulPureEvalDistSemantics m]
    [MeasurableSpace α] [MeasurableSpace.SeparatesPoints α] (a b : α) [Decidable (a = b)] :
    measureETVDist (pure a : m α) (pure b) = if a = b then 0 else 1 := by
  split_ifs with h
  · subst h
    exact measureETVDist_self _
  · exact measureETVDist_pure_pure_of_ne h

/-- Two `pure` computations are at TV zero when they return the same value and one otherwise, on
a space whose measurable sets separate points. -/
theorem measureTVDist_pure_pure [Monad m] [EvalDistSemantics m] [LawfulPureEvalDistSemantics m]
    [MeasurableSpace α] [MeasurableSpace.SeparatesPoints α] (a b : α) [Decidable (a = b)] :
    measureTVDist (pure a : m α) (pure b) = if a = b then 0 else 1 := by
  split_ifs with h
  · subst h
    exact measureTVDist_self _
  · exact measureTVDist_pure_pure_of_ne h

/-- For every measurable set `s`, the probabilities `𝒟[mx] s` and `𝒟[my] s` differ by at most
`measureETVDist mx my`. -/
theorem measure_absDiff_apply_le_measureETVDist [EvalDistSemantics m] [MeasurableSpace α]
    (mx my : m α) {s : Set α} (hs : MeasurableSet s) :
    ENNReal.absDiff (𝒟[mx] s) (𝒟[my] s) ≤ measureETVDist mx my :=
  Measure.absDiff_apply_le_statEDist _ _ hs
