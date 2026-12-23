/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import Extern.Hashing
public import LatticeCrypto.MLDSA.Concrete.Sampling

/-!
# Native SHAKE Sampling and Hash Wiring for ML-DSA

This file instantiates the FIPS 204 sampling and hashing algorithms of
`LatticeCrypto/MLDSA/Concrete/Sampling.lean` at the native SHAKE-128 / SHAKE-256 bindings:

- ExpandSeed
- SampleInBall
- ExpandA
- ExpandS
- ExpandMask
- message / commitment hash wrappers

Each definition is the `Shake` definition of the same name at `nativeShake`, and each bound is the
corresponding bound of that file.
-/

public section


namespace MLDSA.Concrete

open MLDSA

/-! ## Native SHAKE backend -/

/-- The SHAKE backend of the native FIPS 202 bindings. -/
@[expose]
def nativeShake : Shake where
  shake128 input outLen := FFI.Hashing.shake128 input outLen.toUSize
  shake256 input outLen := FFI.Hashing.shake256 input outLen.toUSize

/-- Materialize a SHAKE-256 output stream as a fixed-length byte vector. -/
@[expose]
def shake256Vector (input : ByteArray) (outLen : Nat) : Vector Byte outLen :=
  nativeShake.shake256Vector input outLen

/-- Hash a byte array to 64 bytes with SHAKE-256. -/
@[expose]
def hashBytes64 (input : ByteArray) : Bytes 64 :=
  nativeShake.hashBytes64 input

/-! ## Samplers -/

/-- FIPS 204 ExpandSeed, returning `(ρ, ρ', K)` from a 32-byte seed and the parameter tags. -/
@[expose]
def expandSeed (seed : Bytes 32) (p : Params) : Bytes 32 × Bytes 64 × Bytes 32 :=
  nativeShake.expandSeed seed p

/-- FIPS 204 Algorithm 30. -/
@[expose]
def rejNTTPoly (input : ByteArray) : Tq :=
  nativeShake.rejNTTPoly input

/-- FIPS 204 Algorithm 32: `ExpandA(ρ)`. -/
@[expose]
def expandA (rho : Bytes 32) (p : Params) : TqMatrix p.k p.l :=
  nativeShake.expandA rho p

/-- FIPS 204 Algorithm 31 (RejBoundedPoly): sample a polynomial with coefficients in
`[-η, η]` by rejection from the SHAKE-256 stream of `seed ‖ nonce`. -/
@[expose]
def sampleEtaPoly (eta : Nat) (seed : Bytes 64) (nonce : Nat) : Rq :=
  nativeShake.sampleEtaPoly eta seed nonce

/-- FIPS 204 Algorithm 33. -/
@[expose]
def expandS (rhoPrime : Bytes 64) (p : Params) : RqVec p.l × RqVec p.k :=
  nativeShake.expandS rhoPrime p

/-- FIPS 204 Algorithm 34. -/
@[expose]
def expandMask (rhoPrime : Bytes 64) (kappa : ℕ) (p : Params) : RqVec p.l :=
  nativeShake.expandMask rhoPrime kappa p

/-- FIPS 204 Algorithm 29. -/
@[expose]
def sampleInBall (p : Params) (seed : CommitHashBytes p) : Rq :=
  nativeShake.sampleInBall p seed

/-! ## Structural output bounds -/

/-- Every component produced by `expandMask` lies in the FIPS-204 `z` window for an approved
parameter set. -/
theorem expandMask_get_cInfNorm_le (p : Params) (hp : p.isApproved) (rhoPrime : Bytes 64)
    (kappa : ℕ) (j : Fin p.l) :
    LatticeCrypto.cInfNorm ((expandMask rhoPrime kappa p).get j) ≤ p.gamma1 :=
  nativeShake.expandMask_get_cInfNorm_le p hp rhoPrime kappa j

/-- Every coefficient produced by `expandMask` has centered representative in the FIPS-204 `z`
window `[-γ₁ + 1, γ₁]`, for an approved parameter set. -/
theorem expandMask_get_coeff_mem (p : Params) (hp : p.isApproved) (rhoPrime : Bytes 64)
    (kappa : ℕ) (j : Fin p.l) (i : Fin ringDegree) :
    -(p.gamma1 : ℤ) < LatticeCrypto.centeredRepr (((expandMask rhoPrime kappa p).get j).get i) ∧
      LatticeCrypto.centeredRepr (((expandMask rhoPrime kappa p).get j).get i) ≤ p.gamma1 :=
  nativeShake.expandMask_get_coeff_mem p hp rhoPrime kappa j i

/-- Every coefficient of `sampleInBall` lies in `{0, 1, -1}`. -/
theorem sampleInBall_coeff_mem (p : Params) (seed : CommitHashBytes p) (i : Fin ringDegree) :
    (sampleInBall p seed).get i = 0 ∨ (sampleInBall p seed).get i = 1 ∨
      (sampleInBall p seed).get i = -1 :=
  nativeShake.sampleInBall_coeff_mem p seed i

/-- `sampleInBall` has centered infinity norm at most `1` (coefficients in `{-1, 0, +1}`). -/
theorem sampleInBall_norm (p : Params) (seed : CommitHashBytes p) :
    polyNorm (sampleInBall p seed) ≤ 1 :=
  nativeShake.sampleInBall_norm p seed

/-- `sampleInBall` has centered `ℓ₁` norm at most `τ` (it writes at most `τ` nonzero `±1`
coefficients). This is the count needed for the challenge-product bound `‖c · s‖∞ ≤ τ · η`. -/
theorem sampleInBall_l1Norm (p : Params) (seed : CommitHashBytes p) :
    LatticeCrypto.l1Norm (sampleInBall p seed) ≤ p.tau :=
  nativeShake.sampleInBall_l1Norm p seed

/-- Every coefficient of `sampleEtaPoly eta seed nonce` has centered infinity norm at most `eta`. -/
theorem sampleEtaPoly_norm (eta : ℕ) (seed : Bytes 64) (nonce : ℕ) :
    polyNorm (sampleEtaPoly eta seed nonce) ≤ eta :=
  nativeShake.sampleEtaPoly_norm eta seed nonce

/-- `expandS` produces secret vectors with every coefficient bounded by `η`. -/
theorem expandS_bound (rhoPrime : Bytes 64) (p : Params) :
    polyVecBounded (expandS rhoPrime p).1 p.eta ∧
      polyVecBounded (expandS rhoPrime p).2 p.eta :=
  nativeShake.expandS_bound rhoPrime p

/-! ## Hash wrappers -/

/-- Hash the transcript and message into the 64-byte `μ` value used by ML-DSA. -/
@[expose]
def hashMessage (tr : Bytes 64) (msg : List Byte) : Bytes 64 :=
  nativeShake.hashMessage tr msg

/-- Hash the secret key material and `μ` into the seed used during signing. -/
@[expose]
def hashPrivateSeed (key rnd : Bytes 32) (mu : Bytes 64) : Bytes 64 :=
  nativeShake.hashPrivateSeed key rnd mu

/-- Hash `μ` and the encoded `w₁` bytes into the challenge seed `c̃`. -/
@[expose]
def hashCommitmentBytes (mu : Bytes 64) (w1 : ByteArray) (p : Params) : CommitHashBytes p :=
  nativeShake.hashCommitmentBytes mu w1 p

/-- Hash an encoded public key into the transcript prefix `tr`. -/
@[expose]
def hashPublicKeyBytes (pkBytes : ByteArray) : Bytes 64 :=
  nativeShake.hashPublicKeyBytes pkBytes

end MLDSA.Concrete
