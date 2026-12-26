/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module
public import LatticeCrypto.MLKEM.Correctness.FailureCertificate

/-!
# Decryption-failure certificate: ML-KEM-512

The packed noise distribution of one coefficient of the ML-KEM-512 K-PKE decryption noise
(`k = 2`, `η1 = 3`, `η2 = 2`, `d_u = 10`, `d_v = 4`) has digit width `w = 17300`, which exceeds
`log₂ D ≈ 17270`. The certificate checks three facts:

* `noiseTotal512_lt`: the total mass `D` is below `2^w − 1`. This is the no-carry condition.
* `packed512_mod`: the packed value is congruent to `D` modulo `2^w − 1`.
* `failMass512_le`: the failing mass computed by `rangeMass` is at most `D`.

By the argument in `CoefficientModel`, the first fact makes the digits of `packed512` the counts of
the model and the range extraction of `rangeMass` exact. That argument is not formalized in Lean.
The other two facts are consistency checks that follow from the first.

`certificate512` is the exact `ℕ` inequality `(256 · F)^5 · 2^694 ≤ (2 · D)^5` for the failing mass
`F = failMass 17300 packed512`. `failureRatio512` converts it into `256 · F / D ≤ 2 · 2^(-694/5)`,
which is twice the numerical threshold for ML-KEM-512 in FIPS 203, Table 1.

All four `ℕ` facts are proved by one kernel evaluation, `checks512`, so the 7 MB packed
distribution is computed once. The named theorems are its projections.
-/

public section

open scoped ENNReal

namespace MLKEM
namespace Correctness
namespace FailureCertificate

/-- The packed ML-KEM-512 noise distribution of one coefficient, with digit width `17300`.
It is only evaluated by the kernel and has no compiled code, which would compute it when the
module loads. -/
@[expose] noncomputable def packed512 : ℕ := packedNoise 17300 2 3 2 10 4

set_option exponentiation.threshold 600 in
/-- The four `ℕ` facts behind the ML-KEM-512 certificate, checked by one kernel evaluation. -/
theorem checks512 :
    noiseTotal 2 3 2 10 4 < 2 ^ 17300 - 1 ∧
      packed512 % (2 ^ 17300 - 1) = noiseTotal 2 3 2 10 4 ∧
      failMass 17300 packed512 ≤ noiseTotal 2 3 2 10 4 ∧
      (256 * failMass 17300 packed512) ^ 5 * 2 ^ 694 ≤ (2 * noiseTotal 2 3 2 10 4) ^ 5 := by
  decide +kernel

/-- The total mass `D` of the ML-KEM-512 noise is below `2^17300 − 1`. This is the no-carry
condition for `packed512`; `CoefficientModel` gives the argument, not formalized in Lean, that it
makes the range extraction exact. -/
theorem noiseTotal512_lt : noiseTotal 2 3 2 10 4 < 2 ^ 17300 - 1 :=
  checks512.1

/-- The packed ML-KEM-512 distribution reduces modulo `2^17300 − 1` to the total mass `D`. -/
theorem packed512_mod : packed512 % (2 ^ 17300 - 1) = noiseTotal 2 3 2 10 4 :=
  checks512.2.1

/-- The failing mass that `failMass` computes from `packed512` is at most the total mass `D`. -/
theorem failMass512_le : failMass 17300 packed512 ≤ noiseTotal 2 3 2 10 4 :=
  checks512.2.2.1

/-- The ML-KEM-512 certificate `(256 · F)^5 · 2^694 ≤ (2 · D)^5` with `F` the failing mass. -/
theorem certificate512 :
    (256 * failMass 17300 packed512) ^ 5 * 2 ^ 694 ≤ (2 * noiseTotal 2 3 2 10 4) ^ 5 :=
  checks512.2.2.2

/-- Failure ratio for ML-KEM-512, `256 · F / D ≤ 2 · 2^(-694/5)`. The factor `256` accounts for the
union over all coefficients, and `F` adds the failing masses of both bit values. -/
theorem failureRatio512 :
    ((256 : ℕ) : ℝ≥0∞) * (failMass 17300 packed512 : ℝ≥0∞) / (noiseTotal 2 3 2 10 4 : ℝ≥0∞)
      ≤ 2 * fips203FailureBound 694 :=
  div_le_two_mul_fips203FailureBound certificate512

end FailureCertificate
end Correctness
end MLKEM
