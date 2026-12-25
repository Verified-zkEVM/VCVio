/-
Copyright (c) 2026 Quang Dao, Oleksandr Vovkotrub, alpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Oleksandr Vovkotrub, alpharush
-/

module

public import LatticeCrypto.MLDSA.Concrete.Instance
public import LatticeCrypto.MLDSA.Concrete.LawBounds

/-!
# Concrete ML-DSA Primitive Laws Over an Arbitrary SHAKE Backend

Proves all thirteen fields of `MLDSA.Primitives.Laws` for `Shake.primitives xof p` at every
approved FIPS 204 parameter set, parametrically in the SHAKE backend `xof : Shake`. None of the
proofs depend on properties of SHAKE itself; they assemble the algebraic rounding, NTT, encoding,
and fuel-recursive sampler bounds from `LawBounds.lean`, `Rounding.lean`, `Encoding.lean`, and
`Sampling.lean`.
-/

public section

namespace MLDSA.Concrete.Shake

open MLDSA LatticeCrypto

variable (xof : Shake) (p : Params)

/-- `Primitives.Laws.high_low_decomp` for `xof.primitives p`. -/
theorem primitives_high_low_decomp (r : Rq) :
    (xof.primitives p).highBitsShift ((xof.primitives p).highBits r)
      + (xof.primitives p).lowBits r = r :=
  concreteRounding_high_low_decomp p r

/-- `Primitives.Laws.lowBits_bound` for `xof.primitives p` (approved parameters). -/
theorem primitives_lowBits_bound (hp : p.isApproved) (r : Rq) :
    polyNorm ((xof.primitives p).lowBits r) ≤ p.gamma2 := by
  rw [polyNorm_eq_cInfNorm]
  exact concreteRounding_lowBits_bound p (by rcases hp with rfl | rfl | rfl <;> decide)
    (by rcases hp with rfl | rfl | rfl <;> decide) r

/-- `Primitives.Laws.hide_low` for `xof.primitives p` (approved parameters). -/
theorem primitives_hide_low (hp : p.isApproved) (r s : Rq) (b : ℕ)
    (hs : polyNorm s ≤ b)
    (hlow : polyNorm ((xof.primitives p).lowBits r) + b < p.gamma2) :
    (xof.primitives p).highBits (r + s) = (xof.primitives p).highBits r := by
  apply concreteRounding_hide_low_of_isApproved p hp r s b
  · rwa [← polyNorm_eq_cInfNorm]
  · rw [← polyNorm_eq_cInfNorm]; exact hlow

/-- `Primitives.Laws.highBitsShift_injective` for `xof.primitives p` (approved parameters). -/
theorem primitives_highBitsShift_injective (hp : p.isApproved) :
    Function.Injective (xof.primitives p).highBitsShift :=
  highBitsShift_injective_of_isApproved p hp

/-- `Primitives.Laws.useHint_makeHint` for `xof.primitives p` (approved parameters). -/
theorem primitives_useHint_makeHint (hp : p.isApproved) (z r : Rq) (hz : polyNorm z ≤ p.gamma2) :
    (xof.primitives p).useHint ((xof.primitives p).makeHint z r) r
      = (xof.primitives p).highBits (r + z) := by
  apply concreteRounding_useHint_correct_of_isApproved p hp z r
  rwa [← polyNorm_eq_cInfNorm]

/-- `Primitives.Laws.power2Round_decomp` for `xof.primitives p`. -/
theorem primitives_power2Round_decomp (r : Rq) :
    (xof.primitives p).power2RoundShift ((xof.primitives p).power2Round r).1
      + ((xof.primitives p).power2Round r).2 = r :=
  concretePower2Round_high_low_decomp r

/-- `Primitives.Laws.power2Round_bound` for `xof.primitives p`. -/
theorem primitives_power2Round_bound (r : Rq) :
    polyNorm ((xof.primitives p).power2Round r).2 ≤ 2 ^ (droppedBits - 1) := by
  rw [polyNorm_eq_cInfNorm]
  change LatticeCrypto.cInfNorm (power2RoundLow r) ≤ 2 ^ (droppedBits - 1)
  rw [← concretePower2Round_remainder_eq_low]
  exact concretePower2Round_bound r

/-- `Primitives.Laws.expandMask_bound` for `xof.primitives p` at any approved parameter set:
every coefficient lies in `[-γ₁ + 1, γ₁]`. -/
theorem primitives_expandMask_bound (hp : p.isApproved) (rhoDoublePrime : Bytes 64) (kappa : ℕ) :
    maskBounded ((xof.primitives p).expandMask rhoDoublePrime kappa) p.gamma1 := fun j i =>
  xof.expandMask_get_coeff_mem p hp rhoDoublePrime kappa j i

/-- `Primitives.Laws.w1Encode_injective` for `xof.primitives p` at any approved parameter set. -/
theorem primitives_w1Encode_injOn (hp : p.isApproved) :
    Set.InjOn (xof.primitives p).w1Encode
      { w : Vector (xof.primitives p).High p.k |
          ∀ i : Fin p.k, w.get i ∈ Set.range (xof.primitives p).highBits } := by
  apply Set.InjOn.mono (s₂ := { w : Vector High p.k | ∀ i : Fin p.k, ∀ c : Fin ringDegree,
      ((w.get i).get c).val
        < 2 ^ MLDSA.Concrete.simpleWidth ((modulus - 1) / (2 * p.gamma2) - 1) })
  · intro w hw i c
    obtain ⟨r, hr⟩ := hw i
    rw [show w.get i = MLDSA.Concrete.highBits p r from hr.symm]
    exact highBits_coeff_val_lt_width p hp r c
  · exact MLDSA.Concrete.w1Encode_injOn p

/-- `Primitives.Laws.sampleInBall_norm` for `xof.primitives p`. -/
theorem primitives_sampleInBall_norm (cTilde : CommitHashBytes p) :
    polyNorm ((xof.primitives p).sampleInBall cTilde) ≤ 1 :=
  xof.sampleInBall_norm p cTilde

/-- `Primitives.Laws.expandS_bound` for `xof.primitives p`. -/
theorem primitives_expandS_bound (rhoPrime : Bytes 64) :
    polyVecBounded ((xof.primitives p).expandS rhoPrime).1 p.eta ∧
      polyVecBounded ((xof.primitives p).expandS rhoPrime).2 p.eta :=
  xof.expandS_bound rhoPrime p

/-- `Primitives.Laws.sampleInBall_smul_bound` for `xof.primitives p`. -/
theorem primitives_sampleInBall_smul_bound
    (cTilde : CommitHashBytes p) {k : ℕ} (s : RqVec k)
    (hs : polyVecBounded s p.eta) :
    polyVecNorm (concreteNTTRingOps.coeffScalarVecMul
      ((xof.primitives p).sampleInBall cTilde) s) ≤ p.beta := by
  rw [polyVecNorm, LatticeCrypto.PolyVec.cInfNorm_le_iff]
  intro j
  rw [LatticeCrypto.TransformOps.coeffScalarVecMul_get (laws := concreteNTTRingLaws)]
  change polyNorm _ ≤ p.beta
  rw [polyNorm_eq_cInfNorm]
  have hc : (xof.primitives p).sampleInBall cTilde = xof.sampleInBall p cTilde := rfl
  rw [hc]
  refine le_trans
    (LatticeCrypto.cInfNorm_mul_le (xof.sampleInBall p cTilde) (s.get j)) ?_
  have hl1 : LatticeCrypto.l1Norm (xof.sampleInBall p cTilde) ≤ p.tau :=
    xof.sampleInBall_l1Norm p cTilde
  have hsj : LatticeCrypto.cInfNorm (s.get j) ≤ p.eta := by
    have := (LatticeCrypto.PolyVec.cInfNorm_le_iff (ops := normOps)).mp hs j
    rwa [← polyNorm_eq_cInfNorm]
  calc LatticeCrypto.l1Norm (xof.sampleInBall p cTilde)
        * LatticeCrypto.cInfNorm (s.get j)
      ≤ p.tau * p.eta := Nat.mul_le_mul hl1 hsj
    _ = p.beta := rfl

/-- `Primitives.Laws` for `xof.primitives p` at every approved parameter set. -/
theorem primitives_laws (hp : p.isApproved) :
    Primitives.Laws (xof.primitives p) concreteNTTRingOps where
  sampleInBall_norm        := xof.primitives_sampleInBall_norm p
  expandS_bound            := xof.primitives_expandS_bound p
  expandMask_bound         := xof.primitives_expandMask_bound p hp
  transform                := concrete_transform
  high_low_decomp          := xof.primitives_high_low_decomp p
  lowBits_bound            := xof.primitives_lowBits_bound p hp
  hide_low                 := xof.primitives_hide_low p hp
  highBitsShift_injective  := xof.primitives_highBitsShift_injective p hp
  useHint_makeHint         := xof.primitives_useHint_makeHint p hp
  power2Round_decomp       := xof.primitives_power2Round_decomp p
  power2Round_bound        := xof.primitives_power2Round_bound p
  w1Encode_injective       := xof.primitives_w1Encode_injOn p hp
  sampleInBall_smul_bound  := xof.primitives_sampleInBall_smul_bound p

end MLDSA.Concrete.Shake
