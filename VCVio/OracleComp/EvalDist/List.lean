/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.ProbComp.Basic
public import ToMathlib.Data.List.Count

/-!
# Expectations of independently sampled lists

The computation `pool.mapM child` samples one entry `child c` for each element `c` of the list
`pool`, independently, and returns the list of entries. Additive observations and predicate counts
of that list have expectations equal to the sums of the corresponding expectations of its
entries. Expectations are lower integrals `∫⁻` against the output measures `𝒟[·]` of `ProbComp`
computations, whose queries are answered uniformly.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace OracleComp

/-- The expectation of an additive observation of an independently sampled finite table is
the sum of the expectations of its entries. -/
theorem lintegral_mapM_sum {C X : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (child : C → ProbComp X) (v : X → ℝ≥0∞) (pool : List C) :
    (letI : MeasurableSpace (List X) := ⊤
      ∫⁻ table, (table.map v).sum ∂𝒟[pool.mapM child]) =
        (pool.map fun c => ∫⁻ x, v x ∂𝒟[child c]).sum := by
  let : MeasurableSpace (List X) := ⊤
  induction pool with
  | nil => simp
  | cons c cs ih =>
      simp_rw [List.mapM_cons, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
        evalDist_pure, lintegral_dirac' _ Measurable.of_discrete, List.map_cons, List.sum_cons,
        lintegral_add_left Measurable.of_discrete, lintegral_const, measure_univ, mul_one, ih]

/-- The expected number of accepting entries in an independently sampled finite table is
the sum of the individual acceptance probabilities. -/
theorem lintegral_mapM_countP {C X : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (child : C → ProbComp X) (accept : X → Bool) (pool : List C) :
    (letI : MeasurableSpace (List X) := ⊤
      ∫⁻ table, (table.countP accept : ℝ≥0∞) ∂𝒟[pool.mapM child]) =
        (pool.map fun c => Pr{let x ← child c}[accept x = true]).sum := by
  let : MeasurableSpace (List X) := ⊤
  have hcount (table : List X) : (table.countP accept : ℝ≥0∞) =
      (table.map fun x => if accept x then (1 : ℝ≥0∞) else 0).sum := by
    simp [List.countP_eq_sum_map, Nat.cast_list_sum, Function.comp_def]
  simp_rw [hcount, lintegral_mapM_sum, prEvent_eq_evalDist_of_discrete,
    ← lintegral_indicator_one MeasurableSet.of_discrete]
  simp [Set.indicator]

end OracleComp
