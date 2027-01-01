/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush
-/

module
import all LatticeCrypto.MLDSA.Concrete.Encoding
public import LatticeCrypto.MLDSA.Concrete.Instance
public import LatticeCrypto.MLDSA.Signature

/-!
# ML-DSA verification on byte inputs

FIPS 204 verification takes a public key and a signature as byte strings. This file states
verification on those bytes over a `Shake` backend: it decodes both inputs, rejects an input that
does not decode, and runs `MLDSA.fipsVerify` on the rest. The equality below relates the
byte interface to that typed verifier. Both use the finite SHAKE buffers in
`MLDSA.Concrete.Shake.rejNTTPoly` and `MLDSA.Concrete.Shake.sampleInBall`.

## Main definitions

* `MLDSA.Concrete.pkDecodeChecked`: public-key decoding that rejects an input of the wrong
  length.
* `MLDSA.Concrete.Shake.verifyInternalBytes`: Algorithm 8 on an encoded public key and signature.

## Main statements

* `MLDSA.Concrete.Shake.verifyInternalBytes_eq_fipsVerify`: on inputs that decode, the byte
  verifier is `MLDSA.fipsVerify` at `MLDSA.Concrete.Shake.primitives`.
* `MLDSA.Concrete.Shake.verifyInternalBytes_eq_false_of_publicKey_size_ne`,
  `MLDSA.Concrete.Shake.verifyInternalBytes_eq_false_of_signature_size_ne`: a public key or a
  signature of the wrong length is rejected.
-/

public section

namespace MLDSA.Concrete

open MLDSA

/-! ## Checked public-key decoding -/

/-- FIPS 204 Algorithm 23 with its length requirement: decode `ρ ‖ t₁` from an input of exactly
`p.publicKeyBytes` bytes, and reject every other length. `MLDSA.Concrete.pkDecode` pads a short
input with zeros and ignores the tail of a long one. -/
@[expose]
def pkDecodeChecked (p : Params) (bytes : ByteArray) :
    Option (Bytes 32 × Vector Power2High p.k) :=
  if bytes.size = p.publicKeyBytes then some (pkDecode p bytes) else none

/-- An input of the wrong length is not a public key. -/
theorem pkDecodeChecked_eq_none_of_size_ne (p : Params) (bytes : ByteArray)
    (h : bytes.size ≠ p.publicKeyBytes) : pkDecodeChecked p bytes = none := by
  simp [pkDecodeChecked, h]

/-- On an input of the right length, checked decoding is `MLDSA.Concrete.pkDecode`. -/
theorem pkDecodeChecked_eq_some_of_size_eq (p : Params) (bytes : ByteArray)
    (h : bytes.size = p.publicKeyBytes) :
    pkDecodeChecked p bytes = some (pkDecode p bytes) := by
  simp [pkDecodeChecked, h]

/-- The size check used by the decoder agrees with the public parameter API. -/
theorem signatureBytes_eq_packed (p : Params) :
    p.signatureBytes = p.lambda / 4 + p.l * polyZPackedBytes p + (p.omega + p.k) := by
  have h : ((p.gamma1 : ℤ) - (-(p.gamma1 : ℤ) + 1)).toNat = 2 * p.gamma1 - 1 := by omega
  simp only [Params.signatureBytes, polyZPackedBytes, ringDegree, rangeWidth, h]
  rw [show 256 = 8 * 32 by rfl, Nat.mul_assoc 8, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  ring

/-! ## Verification on byte inputs -/

namespace Shake

variable (xof : Shake)

/-- FIPS 204 Algorithm 8 (`ML-DSA.Verify_internal`) on byte inputs: decode the public key with
`pkDecodeChecked` and the signature with `MLDSA.Concrete.sigDecode`, then run `MLDSA.fipsVerify`
at `xof.primitives`. The caller supplies the formatted message `M′`. For pure ML-DSA,
Algorithm 3 prefixes the message with `0`, the context length in bytes and the context.
An input that fails to decode is rejected. -/
@[expose]
def verifyInternalBytes (p : Params) (publicKey : ByteArray) (message : List Byte)
    (signature : ByteArray) : Bool :=
  match pkDecodeChecked p publicKey, sigDecode p signature with
  | some (rho, t1), some (cTilde, z, h) =>
      MLDSA.fipsVerify p (xof.primitives p) concreteNTTRingOps ⟨rho, t1⟩ message ⟨cTilde, z, h⟩
  | _, _ => false

/-- On inputs that decode, the byte verifier is `MLDSA.fipsVerify` at `xof.primitives`. -/
theorem verifyInternalBytes_eq_fipsVerify (p : Params) (publicKey : ByteArray)
    (message : List Byte) (signature : ByteArray)
    {rho : Bytes 32} {t1 : Vector Power2High p.k}
    {cTilde : CommitHashBytes p} {z : RqVec p.l} {h : Vector Hint p.k}
    (hpk : pkDecodeChecked p publicKey = some (rho, t1))
    (hsig : sigDecode p signature = some (cTilde, z, h)) :
    xof.verifyInternalBytes p publicKey message signature =
      MLDSA.fipsVerify p (xof.primitives p) concreteNTTRingOps ⟨rho, t1⟩ message
        ⟨cTilde, z, h⟩ := by
  simp [verifyInternalBytes, hpk, hsig]

/-- A public key whose length is not `p.publicKeyBytes` is rejected. -/
theorem verifyInternalBytes_eq_false_of_publicKey_size_ne (p : Params) (publicKey : ByteArray)
    (message : List Byte) (signature : ByteArray) (h : publicKey.size ≠ p.publicKeyBytes) :
    xof.verifyInternalBytes p publicKey message signature = false := by
  simp [verifyInternalBytes, pkDecodeChecked_eq_none_of_size_ne p publicKey h]

/-- A signature that `MLDSA.Concrete.sigDecode` rejects is rejected. This covers a hint whose
indices are not strictly increasing, whose count exceeds `ω`, or whose padding is not zero. -/
theorem verifyInternalBytes_eq_false_of_sigDecode_eq_none (p : Params) (publicKey : ByteArray)
    (message : List Byte) (signature : ByteArray) (h : sigDecode p signature = none) :
    xof.verifyInternalBytes p publicKey message signature = false := by
  unfold verifyInternalBytes
  rw [h]
  cases pkDecodeChecked p publicKey <;> rfl

/-- A signature whose length is not `λ/4 + ℓ · |z| + ω + k` bytes is rejected. -/
theorem verifyInternalBytes_eq_false_of_signature_size_ne (p : Params) (publicKey : ByteArray)
    (message : List Byte) (signature : ByteArray)
    (h : signature.size ≠ p.lambda / 4 + p.l * polyZPackedBytes p + (p.omega + p.k)) :
    xof.verifyInternalBytes p publicKey message signature = false := by
  apply verifyInternalBytes_eq_false_of_sigDecode_eq_none
  simp [sigDecode, h]

end Shake

end MLDSA.Concrete
