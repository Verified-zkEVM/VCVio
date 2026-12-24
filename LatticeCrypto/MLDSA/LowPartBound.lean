/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import LatticeCrypto.MLDSA.SecurityMatrix

/-!
# The ML-DSA low-part product gate

At a valid key, every coefficient of the secret low part `t₀` has centered absolute value at
most `2^(d - 1)`. Negacyclic multiplication bounds `‖c · t₀‖∞` by `‖c‖₁ · 2^(d - 1)`.
For ML-DSA-65 and ML-DSA-87, the challenge bound `‖SampleInBall(c̃)‖₁ ≤ τ` makes the
product strictly smaller than `γ₂` for every challenge.

The abstract primitive interface takes the challenge's `ℓ₁` bound as a premise. The concrete
sampler satisfies this premise over any SHAKE backend, by
`MLDSA.Concrete.Shake.sampleInBall_l1Norm`.
-/

public section

namespace MLDSA

open LatticeCrypto

/-- The low part of a power-of-two rounded vector has infinity norm at most `2^(d - 1)`. -/
theorem polyVecNorm_power2RoundVec_snd_le {p : Params} {prims : Primitives p}
    {nttOps : NTTRingOps} (laws : prims.Laws nttOps) {k : ℕ} (t : RqVec k) :
    polyVecNorm (prims.power2RoundVec t).2 ≤ 2 ^ (droppedBits - 1) := by
  rw [polyVecNorm, LatticeCrypto.PolyVec.cInfNorm_le_iff]
  intro j
  change polyNorm ((prims.power2RoundVec t).2.get j) ≤ _
  simpa only [Primitives.power2RoundVec, Vector.get_map] using laws.power2Round_bound (t.get j)

/-- At a valid matrix key the low-part product gate passes for each challenge of centered
`ℓ₁` norm at most `τ`, provided `τ · 2^(d - 1) < γ₂`. -/
theorem polyVecNorm_sampleInBall_smul_matrix_t0_lt {p : Params} {prims : Primitives p}
    {nttOps : NTTRingOps} (laws : prims.Laws nttOps)
    {pk : MatrixPublicKey p prims} {sk : SecretKey p}
    (hkey : MatrixKeyMaterial p prims nttOps pk sk) (cTilde : CommitHashBytes p)
    (hc : l1Norm (prims.sampleInBall cTilde) ≤ p.tau)
    (hparam : p.tau * 2 ^ (droppedBits - 1) < p.gamma2) :
    polyVecNorm (nttOps.coeffScalarVecMul (prims.sampleInBall cTilde) sk.t0) < p.gamma2 := by
  have ht0 : polyVecNorm sk.t0 ≤ 2 ^ (droppedBits - 1) := by
    have hround := congrArg Prod.snd hkey.rounded
    change _ = sk.t0 at hround
    rw [← hround]
    exact polyVecNorm_power2RoundVec_snd_le laws _
  refine lt_of_le_of_lt ?_ hparam
  rw [polyVecNorm, LatticeCrypto.PolyVec.cInfNorm_le_iff]
  intro j
  rw [TransformOps.coeffScalarVecMul_get (laws := laws.transform)]
  change polyNorm _ ≤ _
  have hj : cInfNorm (sk.t0.get j) ≤ 2 ^ (droppedBits - 1) := by
    rw [← polyNorm_eq_cInfNorm]
    exact (LatticeCrypto.PolyVec.component_cInfNorm_le normOps sk.t0 j).trans ht0
  rw [polyNorm_eq_cInfNorm]
  exact (cInfNorm_mul_le (prims.sampleInBall cTilde) (sk.t0.get j)).trans (Nat.mul_le_mul hc hj)

/-- The low-part product gate passes at each valid ML-DSA-65 matrix key for every challenge
satisfying the sampler's centered `ℓ₁` bound. -/
theorem polyVecNorm_sampleInBall_smul_matrix_t0_lt_mldsa65 {prims : Primitives mldsa65}
    {nttOps : NTTRingOps} (laws : prims.Laws nttOps)
    {pk : MatrixPublicKey mldsa65 prims} {sk : SecretKey mldsa65}
    (hkey : MatrixKeyMaterial mldsa65 prims nttOps pk sk) (cTilde : CommitHashBytes mldsa65)
    (hc : l1Norm (prims.sampleInBall cTilde) ≤ mldsa65.tau) :
    polyVecNorm (nttOps.coeffScalarVecMul (prims.sampleInBall cTilde) sk.t0) < mldsa65.gamma2 := by
  refine polyVecNorm_sampleInBall_smul_matrix_t0_lt laws hkey cTilde hc ?_
  norm_num [mldsa65, ParameterSet.params, droppedBits, modulus]

/-- The low-part product gate passes at each valid ML-DSA-87 matrix key for every challenge
satisfying the sampler's centered `ℓ₁` bound. -/
theorem polyVecNorm_sampleInBall_smul_matrix_t0_lt_mldsa87 {prims : Primitives mldsa87}
    {nttOps : NTTRingOps} (laws : prims.Laws nttOps)
    {pk : MatrixPublicKey mldsa87 prims} {sk : SecretKey mldsa87}
    (hkey : MatrixKeyMaterial mldsa87 prims nttOps pk sk) (cTilde : CommitHashBytes mldsa87)
    (hc : l1Norm (prims.sampleInBall cTilde) ≤ mldsa87.tau) :
    polyVecNorm (nttOps.coeffScalarVecMul (prims.sampleInBall cTilde) sk.t0) < mldsa87.gamma2 := by
  refine polyVecNorm_sampleInBall_smul_matrix_t0_lt laws hkey cTilde hc ?_
  norm_num [mldsa87, ParameterSet.params, droppedBits, modulus]

end MLDSA
