/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module
public import LatticeCrypto.MLKEM.Correctness.FailureCertificate

/-!
# Decryption-failure certificate: ML-KEM-768

The packed noise distribution of one coefficient of the ML-KEM-768 K-PKE decryption noise
(`k = 3`, `η1 = 2`, `η2 = 2`, `d_u = 10`, `d_v = 4`) has digit width `w = 21300`, which exceeds
`log₂ D ≈ 21289`. The certificate checks three facts:

* `noiseTotal768_lt`: the total mass `D` is below `2^w − 1`. This is the no-carry condition.
* `packed768_mod`: the packed value is congruent to `D` modulo `2^w − 1`.
* `failMass768_le`: the failing mass computed by `rangeMass` is at most `D`.

By the argument in `CoefficientModel`, the first fact makes the digits of `packed768` the counts of
the model and the range extraction of `rangeMass` exact. That argument is not formalized in Lean.
The other two facts are consistency checks that follow from the first.

`certificate768` is the exact `ℕ` inequality `(256 · F)^5 · 2^824 ≤ (2 · D)^5` for the failing mass
`F = failMass 21300 packed768`. `failureRatio768` converts it into `256 · F / D ≤ 2 · 2^(-824/5)`,
which is twice the numerical threshold for ML-KEM-768 in FIPS 203, Table 1.

All four `ℕ` facts are proved by one kernel evaluation, `checks768`, so the packed distribution is
computed once. The named theorems are its projections.
-/

public section

open scoped ENNReal

namespace MLKEM
namespace Correctness
namespace FailureCertificate

/-- The packed ML-KEM-768 noise distribution of one coefficient, with digit width `21300`.
It is only evaluated by the kernel and has no compiled code, which would compute it when the
module loads. -/
@[expose] noncomputable def packed768 : ℕ := packedNoise 21300 3 2 2 10 4

set_option exponentiation.threshold 800 in
/-- The four `ℕ` facts behind the ML-KEM-768 certificate, checked by one kernel evaluation. -/
theorem checks768 :
    noiseTotal 3 2 2 10 4 < 2 ^ 21300 - 1 ∧
      packed768 % (2 ^ 21300 - 1) = noiseTotal 3 2 2 10 4 ∧
      failMass 21300 packed768 ≤ noiseTotal 3 2 2 10 4 ∧
      (256 * failMass 21300 packed768) ^ 5 * 2 ^ 824 ≤ (2 * noiseTotal 3 2 2 10 4) ^ 5 := by
  decide +kernel

/-- The total mass `D` of the ML-KEM-768 noise is below `2^21300 − 1`. This is the no-carry
condition for `packed768`; `CoefficientModel` gives the argument, not formalized in Lean, that it
makes the range extraction exact. -/
theorem noiseTotal768_lt : noiseTotal 3 2 2 10 4 < 2 ^ 21300 - 1 :=
  checks768.1

/-- The packed ML-KEM-768 distribution reduces modulo `2^21300 − 1` to the total mass `D`. -/
theorem packed768_mod : packed768 % (2 ^ 21300 - 1) = noiseTotal 3 2 2 10 4 :=
  checks768.2.1

/-- The failing mass that `failMass` computes from `packed768` is at most the total mass `D`. -/
theorem failMass768_le : failMass 21300 packed768 ≤ noiseTotal 3 2 2 10 4 :=
  checks768.2.2.1

/-- The ML-KEM-768 certificate `(256 · F)^5 · 2^824 ≤ (2 · D)^5` with `F` the failing mass. -/
theorem certificate768 :
    (256 * failMass 21300 packed768) ^ 5 * 2 ^ 824 ≤ (2 * noiseTotal 3 2 2 10 4) ^ 5 :=
  checks768.2.2.2

/-- Failure ratio for ML-KEM-768, `256 · F / D ≤ 2 · 2^(-824/5)`. The factor `256` accounts for the
union over all coefficients, and `F` adds the failing masses of both bit values. -/
theorem failureRatio768 :
    ((256 : ℕ) : ℝ≥0∞) * (failMass 21300 packed768 : ℝ≥0∞) / (noiseTotal 3 2 2 10 4 : ℝ≥0∞)
      ≤ 2 * fips203FailureBound 824 :=
  div_le_two_mul_fips203FailureBound certificate768

end FailureCertificate
end Correctness
end MLKEM
