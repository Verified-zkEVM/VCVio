/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.PRF.Perfect
public import VCVio.OracleComp.QueryTracking.RandomOracle.OccupiedPolynomialCompute

/-!
# Security from the tail of the read count

Agreement on small tables suffices up to the probability of reading too many
distinct addresses in the ideal experiment. The tail can be evaluated without
running the keyed experiment.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace PRFScheme
variable {K D R : Type} [DecidableEq D] [Finite D] [SampleableType R]
    [SampleableType (D → R)] (prf : PRFScheme K D R)

/-- The advantage is bounded by the mass above degree `q` of the ideal polynomial. -/
theorem prfAdvantage_le_occupiedTail {q : ℕ}
    (h : AgreeOnRestrictions (R := fun _ : D => R) q
      (prf.eval <$> prf.keygen) ($ᵗ (D → R))) (p : PRFAdversary D R) :
    prf.prfAdvantage p ≤ occupiedTailFrom p ∅ q := by
  let : MeasurableSpace ((Bool × QueryLog (D →ₒ R)) × (D →ₒ R).QueryCache) := ⊤
  have hideal := EvalDistEq.of_evalDist_eq
    (evalDist_randomOracleLoggedRun_eq_fixedTable_finite p ∅)
  rw [prfAdvantage_eq_absDiff_logged, occupiedTailFrom_eq_prEvent, occupiedCountFrom, prEvent_map,
    hideal.prEvent_eq]
  simp only [newQueryKeys_empty_cache, completeTable_empty]
  have ht := h.measureETVDist_le_overflow p (fun z => z.1.1)
  refine le_trans ?_ ht
  have bound (m n : ProbComp ((Bool × QueryLog (D →ₒ R)) × (D →ₒ R).QueryCache)) :=
    measure_absDiff_apply_le_measureETVDist ((fun z => z.1.1) <$> m)
      ((fun z => z.1.1) <$> n) (MeasurableSet.singleton true)
  simp only [← prEvent_eq_evalDist_singleton, prEvent_map] at bound
  exact bound _ _

end PRFScheme
