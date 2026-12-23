/-
Copyright (c) 2026 James Waters. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James Waters
-/

module
public import Examples.CommitmentScheme.Hiding.LoggingBounds
public import VCVio.OracleComp.Coercions.SubSpec.Measure
public import VCVio.EvalDist.MeasureTVDist.Bind

/-!
# Hiding for the random-oracle commitment scheme — main theorems

The real and redirected games have equal laws for each salt
(`hidingReal_eq_redirect`). The estimates here also follow from the
averaged probability of two cache misses at the hidden salt. The first
form averages distances and the second samples a salt inside the game.

For the independent challenge see `HidingAdversary.mixed_distance_le_budget`
in `Hiding/Independent.lean`.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal MeasureTheory

variable {M S C : Type} [Fintype S] [Finite C] [Inhabited S] [Inhabited C]

attribute [local instance] Fintype.ofFinite

variable [DecidableEq M] [DecidableEq S] [Inhabited M]

/-- Bound the average distance to the redirected game using the sum of
the per-salt bad probabilities. -/
theorem hiding_bound_avg [Finite M]
    {AUX : Type} {t : ℕ}
    (A : HidingAdversary M S C AUX t) :
    (∑ s : S, measureETVDist (hidingReal A s) (hidingSim A s)) / (Fintype.card S : ℝ≥0∞) ≤
      t / (Fintype.card S : ℝ≥0∞) :=
  ENNReal.div_le_div_right ((Finset.sum_le_sum fun s _ =>
    measureETVDist_hidingReal_hidingSim_le_probBad A s).trans (sum_prEvent_hidingBad_le A)) _

/-- Sample the salt inside each game and bound the distance to the
redirected game by the average of the per-salt bounds. -/
theorem hiding_bound_finite [Finite M]
    {AUX : Type} {t : ℕ}
    (A : HidingAdversary M S C AUX t) :
    measureETVDist (hidingMixedReal (M := M) (S := S) (C := C) A)
      (hidingMixedSim (M := M) (S := S) (C := C) A) ≤
      t / (Fintype.card S : ℝ≥0∞) := by
  let : MeasurableSpace S := ⊤
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
    Measurable.of_discrete (fun s => measureETVDist (hidingReal A s) (hidingSim A s))
    (ae_of_all _ fun s => ?_)).trans ?_
  · simp only [measureETVDist, evalDist_liftComp_uniform, le_refl]
  · rw [lintegral_fintype]
    simp only [evalDist_liftM_query_uniform (spec := HidingAvgSpec M S C) (Sum.inl ())]
    dsimp only [OracleSpec.add_apply_inl]
    simp only [ProbabilityTheory.uniformOn_univ_apply_singleton]
    refine le_of_eq_of_le ?_ (hiding_bound_avg A)
    rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
