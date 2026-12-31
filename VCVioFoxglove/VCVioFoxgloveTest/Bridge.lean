/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.Bridge

/-! # Regression: from a Foxglove proof to a VCVio probability

A downstream use of the bridge that starts from a proof in the logic.  A fresh query to the
random oracle returns a given answer with probability at most `2⁻ᵏ`.  The triple is
`WP_HASH_QUERY_MISS`, and `prEvent_randomOracle_run_le_of_wp` reads it as a bound on the run
through VCVio's `(hashSpec k).randomOracle`. -/

public section

namespace Foxglove.Test

open Iris BI Interp OracleSpec OracleComp ProbSpace

open scoped ENNReal

/-- A fresh query returns `u₀` with probability at most `2⁻ᵏ`, in VCVio's semantics. -/
theorem prEvent_fresh_query_eq_le {k : ℕ} (q : List Bool) (u₀ : BitVec k) :
    Pr{let v ← (simulateQ (hashSpec k).randomOracle
        ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k))).run ∅}[v.1 = u₀]
      ≤ (2 ^ k : ℝ≥0∞)⁻¹ := by
  refine prEvent_randomOracle_run_le_of_wp (S := {v | v.1 = u₀}) ?_
  refine entails_trans (WP_HASH_QUERY_MISS (c := ∅) (q := q) rfl)
    (WP_CONS (m := BernoulliM) fun X ↦ ?_)
  iintro H
  iexists PMF.map (fun u ↦ (u, (∅ : Cache k).cacheQuery q u)) (PMF.unifFintype (BitVec k))
  isplitl []
  · ipureintro
    rw [PMF.toOuterMeasure_map_apply,
      show (fun u ↦ (u, (∅ : Cache k).cacheQuery q u)) ⁻¹' {v | v.1 = u₀} = {u₀} from by
        ext u; simp,
      PMF.toOuterMeasure_apply_singleton, PMF.unifFintype_apply, Fintype.card_bitVec]
    simp
  · iexact H

end Foxglove.Test
