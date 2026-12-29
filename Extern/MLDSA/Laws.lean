/-
Copyright (c) 2026 Quang Dao, Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Oleksandr Vovkotrub
-/

module

public import Extern.MLDSA.Instance
public import LatticeCrypto.MLDSA.Concrete.Laws

/-!
# Concrete ML-DSA Primitive Laws (Native SHAKE Backend)

Specializes the backend-parametric theorems of `LatticeCrypto/MLDSA/Concrete/Laws.lean` to
`nativeShake` so every existing `concrete_*` and `concretePrimitives_laws` declaration keeps
its name and signature.
-/

public section

namespace MLDSA.Concrete

open MLDSA LatticeCrypto

variable (p : Params)

/-- `Primitives.Laws.high_low_decomp` for the concrete instance. -/
theorem concrete_high_low_decomp (r : Rq) :
    (concretePrimitives p).highBitsShift ((concretePrimitives p).highBits r)
      + (concretePrimitives p).lowBits r = r :=
  nativeShake.primitives_high_low_decomp p r

/-- `Primitives.Laws.lowBits_bound` for the concrete instance (approved parameters). -/
theorem concrete_lowBits_bound (hp : p.isApproved) (r : Rq) :
    polyNorm ((concretePrimitives p).lowBits r) ≤ p.gamma2 :=
  nativeShake.primitives_lowBits_bound p hp r

/-- `Primitives.Laws.hide_low` for the concrete instance (approved parameters). -/
theorem concrete_hide_low (hp : p.isApproved) (r s : Rq) (b : ℕ)
    (hs : polyNorm s ≤ b)
    (hlow : polyNorm ((concretePrimitives p).lowBits r) + b < p.gamma2) :
    (concretePrimitives p).highBits (r + s) = (concretePrimitives p).highBits r :=
  nativeShake.primitives_hide_low p hp r s b hs hlow

/-- `Primitives.Laws.highBitsShift_injective` for the concrete instance (approved parameters). -/
theorem concrete_highBitsShift_injective (hp : p.isApproved) :
    Function.Injective (concretePrimitives p).highBitsShift :=
  nativeShake.primitives_highBitsShift_injective p hp

/-- `Primitives.Laws.useHint_makeHint` for the concrete instance (approved parameters). -/
theorem concrete_useHint_makeHint (hp : p.isApproved) (z r : Rq) (hz : polyNorm z ≤ p.gamma2) :
    (concretePrimitives p).useHint ((concretePrimitives p).makeHint z r) r
      = (concretePrimitives p).highBits (r + z) :=
  nativeShake.primitives_useHint_makeHint p hp z r hz

/-- `Primitives.Laws.power2Round_decomp` for the concrete instance. -/
theorem concrete_power2Round_decomp (r : Rq) :
    (concretePrimitives p).power2RoundShift ((concretePrimitives p).power2Round r).1
      + ((concretePrimitives p).power2Round r).2 = r :=
  nativeShake.primitives_power2Round_decomp p r

/-- `Primitives.Laws.power2Round_bound` for the concrete instance. -/
theorem concrete_power2Round_bound (r : Rq) :
    polyNorm ((concretePrimitives p).power2Round r).2 ≤ 2 ^ (droppedBits - 1) :=
  nativeShake.primitives_power2Round_bound p r

/-- `Primitives.Laws.expandMask_bound` for the concrete instance, at any approved parameter set. -/
theorem concrete_expandMask_bound (hp : p.isApproved) (rhoDoublePrime : Bytes 64) (kappa : ℕ) :
    maskBounded ((concretePrimitives p).expandMask rhoDoublePrime kappa) p.gamma1 :=
  nativeShake.primitives_expandMask_bound p hp rhoDoublePrime kappa

/-- `Primitives.Laws.w1Encode_injective` for the concrete instance (approved parameters). -/
theorem concrete_w1Encode_injOn (hp : p.isApproved) :
    Set.InjOn (concretePrimitives p).w1Encode
      { w : Vector (concretePrimitives p).High p.k |
          ∀ i : Fin p.k, w.get i ∈ Set.range (concretePrimitives p).highBits } :=
  nativeShake.primitives_w1Encode_injOn p hp

/-- `Primitives.Laws.sampleInBall_norm` for the concrete instance. -/
theorem concrete_sampleInBall_norm (cTilde : CommitHashBytes p) :
    polyNorm ((concretePrimitives p).sampleInBall cTilde) ≤ 1 :=
  nativeShake.primitives_sampleInBall_norm p cTilde

/-- `Primitives.Laws.expandS_bound` for the concrete instance. -/
theorem concrete_expandS_bound (rhoPrime : Bytes 64) :
    polyVecBounded ((concretePrimitives p).expandS rhoPrime).1 p.eta ∧
      polyVecBounded ((concretePrimitives p).expandS rhoPrime).2 p.eta :=
  nativeShake.primitives_expandS_bound p rhoPrime

/-- `Primitives.Laws.sampleInBall_smul_bound` for the concrete instance. -/
theorem concrete_sampleInBall_smul_bound
    (cTilde : CommitHashBytes p) {k : ℕ} (s : RqVec k)
    (hs : polyVecBounded s p.eta) :
    polyVecNorm (concreteNTTRingOps.coeffScalarVecMul
      ((concretePrimitives p).sampleInBall cTilde) s) ≤ p.beta :=
  nativeShake.primitives_sampleInBall_smul_bound p cTilde s hs

/-- `Primitives.Laws` for the concrete FIPS 204 primitives at every approved parameter set. -/
theorem concretePrimitives_laws (hp : p.isApproved) :
    Primitives.Laws (concretePrimitives p) concreteNTTRingOps :=
  nativeShake.primitives_laws p hp

end MLDSA.Concrete
