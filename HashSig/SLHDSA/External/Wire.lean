/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush
-/

module

public import HashSig.SLHDSA.Codec
public import HashSig.SLHDSA.External

/-!
# SLH-DSA verification on wire inputs

FIPS 205 verification takes a public key and a signature as byte strings. This file composes the
strict decoders of `HashSig.SLHDSA.Codec` with the verifiers of `HashSig.SLHDSA.GeneralScheme` and
`HashSig.SLHDSA.External`, so that a statement about verification can quantify over the bytes a
verifier receives. A public key or a signature of the wrong length does not decode and is rejected.

## Main definitions

* `SLHDSA.External.verifyInternalWire`: Algorithm 20 on an encoded public key and signature.
* `SLHDSA.External.verifyPureWire`: Algorithm 24 on an encoded public key and signature.

## Main statements

* `SLHDSA.External.verifyPureWire_eq_true_iff`: the wire verifier accepts exactly the canonical
  encodings of a public key and a signature that `SLHDSA.External.verifyPure` accepts.
* `SLHDSA.External.verifyPureWire_eq_ite`: Algorithm 24 is Algorithm 20 on the framed message, for a
  context of at most 255 bytes.
* `SLHDSA.External.verifyPureWire_eq_false_of_publicKey_length_ne`,
  `SLHDSA.External.verifyPureWire_eq_false_of_signature_length_ne`: a public key or a signature
  of the wrong length is rejected.
* `SLHDSA.External.verifyPureWire_signPureWithRandomizer`: the encoding of an honest signature
  verifies under the encoding of the matching public key.

## References

- NIST FIPS 205, Section 9.3, Algorithm 20, and Section 10.3, Algorithm 24
-/

public section

namespace SLHDSA.External

variable (vp : ValidatedParams) (prims : Primitives vp.params) [DecidableEq prims.Y]
  (codec : CoreWireCodec vp.params prims.core)

/-- Algorithm 20 on wire inputs: decode the public key and the signature with the strict codecs,
then run `GeneralScheme.verifyInternal`. An input that fails to decode is rejected. -/
@[expose] def verifyInternalWire (publicKey message signature : List Byte) : Bool :=
  match decodePublicKey codec publicKey, decodeSignature vp codec signature with
  | .ok pk, .ok sig => GeneralScheme.verifyInternal vp prims message sig pk
  | _, _ => false

/-- Algorithm 24 on wire inputs: decode the public key and the signature with the strict codecs,
then run `verifyPure`. An input that fails to decode is rejected. The public key comes first, as in
`SignatureAlg.verify`; `verifyPure` takes it last. -/
@[expose] def verifyPureWire (publicKey message context signature : List Byte) : Bool :=
  match decodePublicKey codec publicKey, decodeSignature vp codec signature with
  | .ok pk, .ok sig => verifyPure vp prims message sig context pk
  | _, _ => false

/-- On canonical encodings, the wire verifier is `GeneralScheme.verifyInternal`. -/
@[simp] theorem verifyInternalWire_encode (pk : PublicKeyCore prims.core)
    (message : List Byte) (sig : SignatureCore vp.params prims.core) :
    verifyInternalWire vp prims codec (encodePublicKey codec pk) message
        (encodeSignature vp codec sig) =
      GeneralScheme.verifyInternal vp prims message sig pk := by
  simp [verifyInternalWire]

/-- On canonical encodings, the wire verifier is `verifyPure`. -/
@[simp] theorem verifyPureWire_encode (pk : PublicKeyCore prims.core)
    (message context : List Byte) (sig : SignatureCore vp.params prims.core) :
    verifyPureWire vp prims codec (encodePublicKey codec pk) message context
        (encodeSignature vp codec sig) =
      verifyPure vp prims message sig context pk := by
  simp [verifyPureWire]

/-- The wire verifier of Algorithm 20 accepts exactly the canonical encodings of a public key and
a signature that `GeneralScheme.verifyInternal` accepts. -/
theorem verifyInternalWire_eq_true_iff (publicKey message signature : List Byte) :
    verifyInternalWire vp prims codec publicKey message signature = true ↔
      ∃ pk sig, publicKey = encodePublicKey codec pk ∧
        signature = encodeSignature vp codec sig ∧
        GeneralScheme.verifyInternal vp prims message sig pk = true := by
  cases hpk : decodePublicKey codec publicKey <;>
    cases hsig : decodeSignature vp codec signature <;>
    simp [verifyInternalWire, hpk, hsig, ← decodePublicKey_eq_ok_iff, ← decodeSignature_eq_ok_iff]

/-- The wire verifier of Algorithm 24 accepts exactly the canonical encodings of a public key and
a signature that `verifyPure` accepts. -/
theorem verifyPureWire_eq_true_iff (publicKey message context signature : List Byte) :
    verifyPureWire vp prims codec publicKey message context signature = true ↔
      ∃ pk sig, publicKey = encodePublicKey codec pk ∧
        signature = encodeSignature vp codec sig ∧
        verifyPure vp prims message sig context pk = true := by
  cases hpk : decodePublicKey codec publicKey <;>
    cases hsig : decodeSignature vp codec signature <;>
    simp [verifyPureWire, hpk, hsig, ← decodePublicKey_eq_ok_iff, ← decodeSignature_eq_ok_iff]

/-- Algorithm 24 is Algorithm 20 on the framed message, for a context of at most 255 bytes. -/
theorem verifyPureWire_eq_ite (publicKey message context signature : List Byte) :
    verifyPureWire vp prims codec publicKey message context signature =
      if context.length ≤ 255 then
        verifyInternalWire vp prims codec publicKey
          ([0, UInt8.ofNat context.length] ++ context ++ message) signature
      else false := by
  unfold verifyPureWire verifyInternalWire
  by_cases h : context.length ≤ 255
  · split <;> simp [verifyPure, encodePureMessage_eq_ok context message h, h]
  · split <;> simp [verifyPure_eq_false_of_contextTooLong, Nat.lt_of_not_ge h, h]

/-- A public key whose length is not `2n` is rejected. -/
theorem verifyInternalWire_eq_false_of_publicKey_length_ne
    (publicKey message signature : List Byte) (h : publicKey.length ≠ vp.params.publicKeyBytes) :
    verifyInternalWire vp prims codec publicKey message signature = false := by
  simp [verifyInternalWire, decodePublicKey, WireCodec.decode_eq_error_of_length_ne _ _ h]

/-- A signature whose length is not the signature width of the parameter set is rejected. -/
theorem verifyInternalWire_eq_false_of_signature_length_ne
    (publicKey message signature : List Byte) (h : signature.length ≠ vp.params.signatureBytes) :
    verifyInternalWire vp prims codec publicKey message signature = false := by
  simp [verifyInternalWire, decodeSignature, WireCodec.decode_eq_error_of_length_ne _ _ h]

/-- A public key whose length is not `2n` is rejected. -/
theorem verifyPureWire_eq_false_of_publicKey_length_ne
    (publicKey message context signature : List Byte)
    (h : publicKey.length ≠ vp.params.publicKeyBytes) :
    verifyPureWire vp prims codec publicKey message context signature = false := by
  simp [verifyPureWire_eq_ite, verifyInternalWire_eq_false_of_publicKey_length_ne, h]

/-- A signature whose length is not the signature width of the parameter set is rejected. -/
theorem verifyPureWire_eq_false_of_signature_length_ne
    (publicKey message context signature : List Byte)
    (h : signature.length ≠ vp.params.signatureBytes) :
    verifyPureWire vp prims codec publicKey message context signature = false := by
  simp [verifyPureWire_eq_ite, verifyInternalWire_eq_false_of_signature_length_ne, h]

/-- A context longer than 255 bytes is rejected, for every public key and signature. -/
theorem verifyPureWire_eq_false_of_contextTooLong
    (publicKey message context signature : List Byte) (h : 255 < context.length) :
    verifyPureWire vp prims codec publicKey message context signature = false := by
  simp [verifyPureWire_eq_ite, h]

/-- Completeness on the wire: under the FIPS 205 context bound, the encoding of a signature that
pure-mode signing produces under an honestly generated key verifies under the encoding of the
matching public key. -/
theorem verifyPureWire_signPureWithRandomizer (message context : List Byte)
    (skSeed : prims.SkSeed) (skPrf : prims.SkPrf) (pkSeed : prims.PkSeed) (addrnd : prims.Y)
    (hcontext : context.length ≤ 255) :
    (signPureWithRandomizer vp prims message context
        (keygenWithSeeds vp prims skSeed skPrf pkSeed).1 addrnd).map
      (fun sig => verifyPureWire vp prims codec
        (encodePublicKey codec (keygenWithSeeds vp prims skSeed skPrf pkSeed).2) message context
        (encodeSignature vp codec sig)) = .ok true := by
  simpa only [verifyPureWire_encode] using
    verifyPure_signPureWithRandomizer vp prims message context skSeed skPrf pkSeed addrnd
      hcontext

end SLHDSA.External
