/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.AbortProbability
public import LatticeCrypto.MLDSA.LowPartBound
public import LatticeCrypto.MLDSA.UniformMaskProduct
public import LatticeCrypto.MLDSA.MaskUnit
public import Extern.MLDSA.Laws

/-!
# Abort gates at the FIPS 204 parameter sets

The concrete challenge sampler supplies the sparsity bound for the low-part product gate on
every valid ML-DSA-65 or ML-DSA-87 key. Integer comparisons enclose the response-gate
passing probability at all three parameter sets to ten decimal places. For ML-DSA-65,
estimates for LowBits and hint weight alone bound the remaining rejection probability.
At the concrete NTT, the uniform-matrix LowBits failure bound applies to a fixed mask with a
unit coordinate with no extra term. For the mask that the scheme samples at ML-DSA-44, the extra
term is at most `2^-40`.
-/

public section

namespace MLDSA.AbortProbabilityTest

open LatticeCrypto Concrete

example {pk : MatrixPublicKey mldsa65 (concretePrimitives mldsa65)} {sk : SecretKey mldsa65}
    (hkey : MatrixKeyMaterial mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps pk sk)
    (c : CommitHashBytes mldsa65) :
    polyVecNorm (concreteNTTRingOps.coeffScalarVecMul (sampleInBall mldsa65 c) sk.t0) <
      mldsa65.gamma2 :=
  polyVecNorm_sampleInBall_smul_matrix_t0_lt_mldsa65
    (concretePrimitives_laws _ (Or.inr (Or.inl rfl))) hkey c (sampleInBall_l1Norm _ _)

example {pk : MatrixPublicKey mldsa87 (concretePrimitives mldsa87)} {sk : SecretKey mldsa87}
    (hkey : MatrixKeyMaterial mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps pk sk)
    (c : CommitHashBytes mldsa87) :
    polyVecNorm (concreteNTTRingOps.coeffScalarVecMul (sampleInBall mldsa87 c) sk.t0) <
      mldsa87.gamma2 :=
  polyVecNorm_sampleInBall_smul_matrix_t0_lt_mldsa87
    (concretePrimitives_laws _ (Or.inr (Or.inr rfl))) hkey c (sampleInBall_l1Norm _ _)

open OracleComp OracleSpec
open scoped ENNReal

/-- The residual hypothesis can be supplied directly as a joint probability bound through
ordinary imports. -/
example {p : Params} {prims : Primitives p} {nttOps : NTTRingOps} [NeZero p.gamma1]
    (pk : MatrixPublicKey p prims) (r : ℝ≥0∞)
    (h : Pr{
      let c ← $ᵗ (CommitHashBytes p)
      let z ← sampleMaskVec p.l p.gamma1}[polyVecNorm z < p.gamma1 - p.beta ∧
        hvzkSimOutMatrix p prims nttOps pk c z = none] ≤ r) :
    MatrixRemainingRejectionBound p prims nttOps pk r := h

section
local notation "prims" => concretePrimitives mldsa65
local notation "ntt" => concreteNTTRingOps

/-- On a valid ML-DSA-65 key the product gate contributes zero. Bounds on the other two
gate failures, restricted to masks that pass the response gate, suffice. -/
example {pk : MatrixPublicKey mldsa65 prims} {sk : SecretKey mldsa65}
    (hkey : MatrixKeyMaterial mldsa65 prims ntt pk sk) {rLow rHint : ℝ≥0∞}
    (hLow : Pr{
      let c ← $ᵗ (CommitHashBytes mldsa65)
      let z ← sampleMaskVec mldsa65.l mldsa65.gamma1
      let w := computeWApprox mldsa65 prims ntt pk.aHat (sampleInBall mldsa65 c) z pk.fpk.pk.t1
      let ct₀ := concreteNTTRingOps.coeffScalarVecMul
        (sampleInBall mldsa65 c) pk.fpk.t0}[polyVecNorm z <
        mldsa65.gamma1 - mldsa65.beta ∧
        mldsa65.gamma2 - mldsa65.beta ≤
          polyVecNorm ((concretePrimitives mldsa65).lowBitsVec (w - ct₀))] ≤ rLow)
    (hHint : Pr{
      let c ← $ᵗ (CommitHashBytes mldsa65)
      let z ← sampleMaskVec mldsa65.l mldsa65.gamma1
      let w := computeWApprox mldsa65 prims ntt pk.aHat (sampleInBall mldsa65 c) z pk.fpk.pk.t1
      let ct₀ := concreteNTTRingOps.coeffScalarVecMul (sampleInBall mldsa65 c) pk.fpk.t0
      let h := (concretePrimitives mldsa65).makeHintVec (-ct₀) w}[polyVecNorm z <
        mldsa65.gamma1 - mldsa65.beta ∧
        mldsa65.omega < (concretePrimitives mldsa65).hintWeight h] ≤ rHint) :
    MatrixRemainingRejectionBound mldsa65 prims ntt pk (rLow + rHint) := by
  have hProd (c : CommitHashBytes mldsa65) : ¬ pk.lowPartRejects ntt c := by
    unfold MatrixPublicKey.lowPartRejects
    rw [hkey.low_eq]
    exact not_le.mpr (polyVecNorm_sampleInBall_smul_matrix_t0_lt_mldsa65
      (concretePrimitives_laws _ (Or.inr (Or.inl rfl))) hkey c (sampleInBall_l1Norm _ _))
  simpa only [add_zero] using MatrixRemainingRejectionBound.of_gate_bounds mldsa65 prims ntt pk
    hLow (rProd := 0) (by simp [hProd, prEvent_norm]) hHint

end

private lemma responseGate_bounds (p : Params) (a b : ℕ)
    (hb : 0 < b) (hγ : 0 < p.gamma1)
    (hlo : a * (2 * p.gamma1) ^ (ringDegree * p.l) ≤
      (2 * (p.gamma1 - p.beta) - 1) ^ (ringDegree * p.l) * b)
    (hhi : (2 * (p.gamma1 - p.beta) - 1) ^ (ringDegree * p.l) * b ≤
      (a + 1) * (2 * p.gamma1) ^ (ringDegree * p.l)) :
    (a : ℝ≥0∞) / b ≤ responseGateAcceptance p ∧
      responseGateAcceptance p ≤ ((a + 1 : ℕ) : ℝ≥0∞) / b := by
  simp only [responseGateAcceptance, ← Nat.cast_pow]
  exact ⟨ENNReal.div_le_div_of_mul_le (pow_pos (by omega) _) hlo,
    ENNReal.div_le_div_of_mul_le hb hhi⟩

/-- The response-norm gate passing probability at ML-DSA-44 to ten decimal places. -/
theorem responseGateAcceptance_mldsa44_bounds :
    (5414714311 : ℝ≥0∞) / 10000000000 ≤ responseGateAcceptance mldsa44 ∧
    responseGateAcceptance mldsa44 ≤ (5414714312 : ℝ≥0∞) / 10000000000 := by
  simpa only [Nat.cast_ofNat, Nat.reduceAdd] using
    responseGate_bounds mldsa44 5414714311 10000000000 (by decide) (by decide) (by decide +kernel)
      (by decide +kernel)

/-- The response-norm gate passing probability at ML-DSA-65 to ten decimal places. -/
theorem responseGateAcceptance_mldsa65_bounds :
    (6188909136 : ℝ≥0∞) / 10000000000 ≤ responseGateAcceptance mldsa65 ∧
    responseGateAcceptance mldsa65 ≤ (6188909137 : ℝ≥0∞) / 10000000000 := by
  simpa only [Nat.cast_ofNat, Nat.reduceAdd] using
    responseGate_bounds mldsa65 6188909136 10000000000 (by decide) (by decide) (by decide +kernel)
      (by decide +kernel)

/-- The response-norm gate passing probability at ML-DSA-87 to ten decimal places. -/
theorem responseGateAcceptance_mldsa87_bounds :
    (6623821841 : ℝ≥0∞) / 10000000000 ≤ responseGateAcceptance mldsa87 ∧
    responseGateAcceptance mldsa87 ≤ (6623821842 : ℝ≥0∞) / 10000000000 := by
  simpa only [Nat.cast_ofNat, Nat.reduceAdd] using
    responseGate_bounds mldsa87 6623821841 10000000000 (by decide) (by decide) (by decide +kernel)
      (by decide +kernel)

section UniformMatrixLowBits

open OracleComp ENNReal

/-- At the concrete NTT, a fixed mask with a unit coordinate fails the LowBits gate over a uniform
matrix with at most the failure probability on a uniform coefficient vector: the no-unit term of
`prEvent_uniformMatrix_lowBits_failure_le` vanishes. -/
theorem uniformMatrix_lowBits_failure_le_of_unit (prims : Primitives mldsa65)
    (y : RqVec mldsa65.l) (b : RqVec mldsa65.k) (j₀ : Fin mldsa65.l) (hy : IsUnit (y.get j₀)) :
    Pr{let y' ← (pure y : ProbComp (RqVec mldsa65.l)); let A ← $ᵗ (TqMatrix mldsa65.k mldsa65.l)}[
      mldsa65.gamma2 - mldsa65.beta ≤
        polyVecNorm (prims.lowBitsVec (concreteNTTRingOps.coeffMatVecMul A y' - b))] ≤
    Pr{let w ← $ᵗ (RqVec mldsa65.k)}[
      mldsa65.gamma2 - mldsa65.beta ≤ polyVecNorm (prims.lowBitsVec w)] := by
  let : NTTRingLaws concreteNTTRingOps := concreteNTTRingLaws
  have h := prEvent_uniformMatrix_lowBits_failure_le prims concreteNTTRingOps
    (pure y : ProbComp (RqVec mldsa65.l)) b
  have h0 : Pr{let y' ← (pure y : ProbComp (RqVec mldsa65.l))}[¬ ∃ j, IsUnit (y'.get j)] = 0 := by
    simpa using ⟨j₀, hy⟩
  rwa [h0, add_zero] at h

/-- At ML-DSA-44 and the concrete NTT, the mask that the identification scheme samples fails the
LowBits gate over a uniform matrix with at most the failure probability on a uniform vector plus
`2^-40`. The bound and the parameter-set evaluation compose through ordinary imports. -/
example (prims : Primitives mldsa44) (b : RqVec mldsa44.k) :
    Pr{let y ← sampleMaskVec mldsa44.l mldsa44.gamma1;
        let A ← $ᵗ (TqMatrix mldsa44.k mldsa44.l)}[
      mldsa44.gamma2 - mldsa44.beta ≤
        polyVecNorm (prims.lowBitsVec (concreteNTTRingOps.coeffMatVecMul A y - b))] ≤
    Pr{let w ← $ᵗ (RqVec mldsa44.k)}[
      mldsa44.gamma2 - mldsa44.beta ≤ polyVecNorm (prims.lowBitsVec w)] + ((2 : ℝ≥0∞) ^ 40)⁻¹ := by
  let : NTTRingLaws concreteNTTRingOps := concreteNTTRingLaws
  have h := prEvent_uniformMatrix_sampleMaskVec_lowBits_failure_le prims concreteNTTRingOps
    (by norm_num [mldsa44, ParameterSet.params, modulus]) b
  rwa [maskNoUnit_mldsa44_eq] at h

end UniformMatrixLowBits

end MLDSA.AbortProbabilityTest
