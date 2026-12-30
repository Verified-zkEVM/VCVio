/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.PRF.ObservationTail
public import VCVioTest.BoundedObservation

/-!
# A third read on half the runs

When the first two bits agree, the reader asks for their parity. In the real
experiment the parity is then false. In the ideal experiment it is a fair bit.
-/

public section

open OracleSpec OracleComp PRFScheme
open scoped ENNReal NNRat NNReal

namespace BoundedObservationTest

def sometimesThree : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) Bool := do
  let a ← ObservationBindTest.read 0
  let b ← ObservationBindTest.read 1
  if a = b then
    return !(← ObservationBindTest.read 2)
  return false

example : occupiedCoeffsFrom sometimesThree ∅ = [0, 0, 1 / 2, 1 / 2] := by decide +kernel

example : parityPRF.prfAdvantage sometimesThree ≤ 1 / 2 := by
  refine (parityPRF.prfAdvantage_le_occupiedTail
    (agreeOnRestrictions_uniformSample_iff.mpr parity_two) sometimesThree).trans_eq ?_
  rw [occupiedTailFrom_eq_rat,
    show occupiedTailRatFrom sometimesThree ∅ 2 = 1 / 2 by decide +kernel]
  norm_num [ENNReal.coe_inv]

private theorem acceptance (m : ProbComp Bool) (a : ℕ)
    (h : (simulateQ (FinRatPMF.finRatImpl (spec := unifSpec)) m).prob true = 1 / a)
    (ha : (a : ℝ≥0) ≠ 0) : Pr{let b ← m}[b = true] = 1 / a := by
  rw [← FinRatPMF.finRatImpl.prEvent_simulateQ, prEvent_eq_evalDist_singleton,
    FinRatPMF.Raw.evalDist_apply_singleton_eq_prob, h]
  simp [ENNReal.coe_inv ha]

example : parityPRF.prfAdvantage sometimesThree = 1 / 4 := by
  rw [prfAdvantage_eq_absDiff,
    acceptance _ 2 (by decide +kernel) (by norm_num),
    acceptance _ 4 (by decide +kernel) (by norm_num), ENNReal.absDiff]
  have h : (1 : ℝ≥0∞) / 2 = 1 / 4 + 1 / 4 := by
    rw [← ENNReal.add_div]
    rw [ENNReal.div_eq_div_iff (by norm_num) (by finiteness) (by norm_num) (by finiteness)]
    norm_num
  norm_num only [Nat.cast_ofNat]
  rw [h, ENNReal.add_sub_cancel_right (by finiteness), tsub_eq_zero_of_le le_add_self, add_zero]

end BoundedObservationTest
