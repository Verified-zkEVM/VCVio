/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R, Devon Tuma
-/

module
public import LatticeCrypto.MLDSA.UniformMatrix

/-!
# Tests for the unit entries of a uniform ML-DSA matrix

- The modulus is the prime `8380417`.
- The inverse transform of the element with every NTT coordinate `1` is a unit.
- A matrix with no rows has no entry, so the event is certain; the bound is `1` there.
- At ML-DSA-44 the probability that a uniform matrix has no unit entry is below `2^-239`.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto MLDSA

namespace MLDSA.UniformMatrixTest

example : Nat.Prime 8380417 := modulus_prime

example : IsUnit (Concrete.invNTT ⟨polyBackend.build fun _ => 1⟩) :=
  Concrete.isUnit_invNTT_of_coeff_ne_zero _ fun i => by
    have : Fact (Nat.Prime modulus) := ⟨modulus_prime⟩
    simp

example (l : ℕ) : ((ringDegree : ℝ≥0∞) / modulus) ^ (0 * l) = 1 := by simp

example :
    Pr{let A ← $ᵗ (TqMatrix mldsa44.k mldsa44.l)}[¬ ∃ i j,
        IsUnit (Concrete.concreteNTTRingOps.fromHat ((A.get i).get j))] ≤
      ENNReal.ofReal ((2 : ℝ) ^ 239)⁻¹ :=
  (prEvent_uniformSample_not_exists_isUnit_le_ofReal mldsa44.k mldsa44.l).trans
    (ENNReal.ofReal_le_ofReal noUnitEntry_mldsa44_lt.le)

end MLDSA.UniformMatrixTest
