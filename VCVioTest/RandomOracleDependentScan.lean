/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.Dependent

/-!
# A first-accepted scan whose answer type grows with the key

The oracle answers key `n` with an element of `Fin (n + 1)`, and the scan accepts the answer `0`.
From the empty cache, a scan over the keys `1` and `2` rejects both answers with probability
`1 / 2 * (2 / 3)`, the product of the two per-key rejection probabilities.
-/

public section

open OracleComp OracleSpec OracleComp.AcceptedScan
open scoped ENNReal

namespace VCVioTest.RandomOracleDependentScan

/-- Key `n` has `n + 1` possible answers. -/
abbrev spec : OracleSpec ℕ := OracleSpec.ofFn fun n => Fin (n + 1)

/-- Accept the answer `0` at every key. -/
def isZero (n : ℕ) (u : spec.Range n) : Bool := decide (u.val = 0)

/-- The scan over the keys `1` and `2` fails with probability `1 / 2 * (2 / 3)`. -/
theorem prEvent_scan_one_two_eq_none :
    Pr{let z ← (simulateQ spec.randomOracle (scanKeys isZero [1, 2])).run ∅}[z.1 = none] =
      1 / 2 * (2 / 3) := by
  have one : Pr{let u ← $ᵗ spec.Range 1}[isZero 1 u = false] = 1 / 2 := by
    simp only [isZero, decide_eq_false_iff_not, SampleableType.prEvent_uniformSample]
    change ((Finset.univ.filter fun u : Fin 2 => ¬u.val = 0).card : ℝ≥0∞) /
      (Fintype.card (Fin 2) : ℝ≥0∞) = 1 / 2
    rw [show (Finset.univ.filter fun u : Fin 2 => ¬u.val = 0).card = 1 by decide,
      Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat]
  have two : Pr{let u ← $ᵗ spec.Range 2}[isZero 2 u = false] = 2 / 3 := by
    simp only [isZero, decide_eq_false_iff_not, SampleableType.prEvent_uniformSample]
    change ((Finset.univ.filter fun u : Fin 3 => ¬u.val = 0).card : ℝ≥0∞) /
      (Fintype.card (Fin 3) : ℝ≥0∞) = 2 / 3
    rw [show (Finset.univ.filter fun u : Fin 3 => ¬u.val = 0).card = 2 by decide,
      Fintype.card_fin, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [prEvent_scanKeys_eq_none isZero [1, 2] (by decide) ∅ (by simp)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [one, two]

end VCVioTest.RandomOracleDependentScan
