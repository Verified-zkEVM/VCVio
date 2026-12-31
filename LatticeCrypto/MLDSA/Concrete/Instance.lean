/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.Encoding
public import LatticeCrypto.MLDSA.Concrete.Rounding
public import LatticeCrypto.MLDSA.Concrete.NTT
public import LatticeCrypto.MLDSA.Concrete.Sampling
public import LatticeCrypto.MLDSA.Concrete.Encoding

/-!
# Concrete ML-DSA Instance

Wires the concrete rounding, NTT, sampling, hashing, and byte encoding layers into the
abstract `Primitives` and `Encoding` bundles used by the ML-DSA specification, over a `Shake`
backend.
-/

public section


namespace MLDSA.Concrete

open MLDSA

/-- The total number of `true` entries in a vector of hint polynomials, summing
`MLDSA.Concrete.hintWeight` over its components. This is the `hintWeight` of
`Shake.primitives`, which signing (FIPS 204 Algorithm 7) and verification compare against `ω`. -/
def hintWeightVec {k : Nat} (h : Vector Hint k) : Nat :=
  h.toList.foldl (fun acc hi => acc + MLDSA.Concrete.hintWeight hi) 0

/-- Concrete ML-DSA primitives obtained by wiring the concrete FIPS 204 algorithms over the SHAKE
backend `xof` into the abstract `Primitives` interface. -/
@[expose]
def Shake.primitives (xof : Shake) (p : Params) : Primitives p where
  High := High
  Power2High := Power2High
  Hint := Hint
  expandSeed := fun seed => xof.expandSeed seed p
  expandA := fun rho => xof.expandA rho p
  expandS := fun rhoPrime => xof.expandS rhoPrime p
  expandMask := fun rhoPrime kappa => xof.expandMask rhoPrime kappa p
  sampleInBall := fun cTilde => xof.sampleInBall p cTilde
  hashMessage := xof.hashMessage
  hashPrivateSeed := xof.hashPrivateSeed
  hashCommitment := fun mu w1 =>
    xof.hashCommitmentBytes mu (ByteArray.mk w1.toArray) p
  hashPublicKey := fun rho t1 =>
    xof.hashPublicKeyBytes (MLDSA.Concrete.pkEncode p rho t1)
  highBits := MLDSA.Concrete.highBits p
  highBitsShift := MLDSA.Concrete.highBitsShift p
  lowBits := MLDSA.Concrete.lowBits p
  makeHint := MLDSA.Concrete.makeHint p
  useHint := MLDSA.Concrete.useHint p
  power2Round := MLDSA.Concrete.power2Round
  power2RoundShift := MLDSA.Concrete.power2RoundShift
  w1Encode := MLDSA.Concrete.w1Encode p
  hintWeight := hintWeightVec

/-- Concrete ML-DSA byte encoding bundle for a parameter set, over the primitives of the SHAKE
backend `xof`. -/
@[expose]
def Shake.encoding (xof : Shake) (p : Params) : Encoding p (xof.primitives p) where
  EncodedPK := ByteArray
  EncodedSK := ByteArray
  EncodedSig := ByteArray
  pkEncode := MLDSA.Concrete.pkEncode p
  pkDecode := MLDSA.Concrete.pkDecode p
  skEncode := MLDSA.Concrete.skEncode p
  skDecode := MLDSA.Concrete.skDecode p
  sigEncode := MLDSA.Concrete.sigEncode p
  sigDecode := MLDSA.Concrete.sigDecode p

end MLDSA.Concrete
