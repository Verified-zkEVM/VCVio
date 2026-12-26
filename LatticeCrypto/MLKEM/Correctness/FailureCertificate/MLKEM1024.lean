/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module
public import LatticeCrypto.MLKEM.Correctness.FailureCertificate

/-!
# Decryption-failure certificate: ML-KEM-1024

The packed noise distribution of one coefficient of the ML-KEM-1024 K-PKE decryption noise
(`k = 4`, `η1 = 2`, `η2 = 2`, `d_u = 11`, `d_v = 5`) has digit width `w = 28400`, which exceeds
`log₂ D ≈ 28381`. The certificate checks three facts:

* `noiseTotal1024_lt`: the total mass `D` is below `2^w − 1`. This is the no-carry condition.
* `packed1024_mod`: the packed value is congruent to `D` modulo `2^w − 1`.
* `failMass1024_le`: the failing mass computed by `rangeMass` is at most `D`.

By the argument in `CoefficientModel`, the first fact makes the digits of `packed1024` the counts
of the model and the range extraction of `rangeMass` exact. That argument is not formalized in
Lean. The other two facts are consistency checks that follow from the first.

`certificate1024` is the exact `ℕ` inequality `(256 · F)^5 · 2^874 ≤ (2 · D)^5` for the failing mass
`F = failMass 28400 packed1024`. `failureRatio1024` converts it into
`256 · F / D ≤ 2 · 2^(-874/5)`, which is twice the numerical threshold for ML-KEM-1024 in FIPS 203,
Table 1.

All four `ℕ` facts are proved by one kernel evaluation, `checks1024`, so the packed distribution is
computed once. The named theorems are its projections.
-/

public section

open scoped ENNReal

namespace MLKEM
namespace Correctness
namespace FailureCertificate

/-- The packed ML-KEM-1024 noise distribution of one coefficient, with digit width `28400`.
It is only evaluated by the kernel and has no compiled code, which would compute it when the
module loads. -/
@[expose] noncomputable def packed1024 : ℕ := packedNoise 28400 4 2 2 11 5

set_option exponentiation.threshold 1100 in
/-- The four `ℕ` facts behind the ML-KEM-1024 certificate, checked by one kernel evaluation. -/
theorem checks1024 :
    noiseTotal 4 2 2 11 5 < 2 ^ 28400 - 1 ∧
      packed1024 % (2 ^ 28400 - 1) = noiseTotal 4 2 2 11 5 ∧
      failMass 28400 packed1024 ≤ noiseTotal 4 2 2 11 5 ∧
      (256 * failMass 28400 packed1024) ^ 5 * 2 ^ 874 ≤ (2 * noiseTotal 4 2 2 11 5) ^ 5 := by
  decide +kernel

/-- The total mass `D` of the ML-KEM-1024 noise is below `2^28400 − 1`. This is the no-carry
condition for `packed1024`; `CoefficientModel` gives the argument, not formalized in Lean, that it
makes the range extraction exact. -/
theorem noiseTotal1024_lt : noiseTotal 4 2 2 11 5 < 2 ^ 28400 - 1 :=
  checks1024.1

/-- The packed ML-KEM-1024 distribution reduces modulo `2^28400 − 1` to the total mass `D`. -/
theorem packed1024_mod : packed1024 % (2 ^ 28400 - 1) = noiseTotal 4 2 2 11 5 :=
  checks1024.2.1

/-- The failing mass that `failMass` computes from `packed1024` is at most the total mass `D`. -/
theorem failMass1024_le : failMass 28400 packed1024 ≤ noiseTotal 4 2 2 11 5 :=
  checks1024.2.2.1

/-- The ML-KEM-1024 certificate `(256 · F)^5 · 2^874 ≤ (2 · D)^5` with `F` the failing mass. -/
theorem certificate1024 :
    (256 * failMass 28400 packed1024) ^ 5 * 2 ^ 874 ≤ (2 * noiseTotal 4 2 2 11 5) ^ 5 :=
  checks1024.2.2.2

/-- Failure ratio for ML-KEM-1024, `256 · F / D ≤ 2 · 2^(-874/5)`. The factor `256` accounts for the
union over all coefficients, and `F` adds the failing masses of both bit values. -/
theorem failureRatio1024 :
    ((256 : ℕ) : ℝ≥0∞) * (failMass 28400 packed1024 : ℝ≥0∞) / (noiseTotal 4 2 2 11 5 : ℝ≥0∞)
      ≤ 2 * fips203FailureBound 874 :=
  div_le_two_mul_fips203FailureBound certificate1024

end FailureCertificate
end Correctness
end MLKEM
