/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.CryptoFoundations.SignatureAlg.SigningView

/-!
# Request parsing and signature encoding for a signing view

`SignatureAlg.SigningView.rejectingEncoding alg frame encode decode` wraps a signature scheme
`alg` with messages `Msg` and signatures `Sig` as a signing view on requests `Request` and wire
signatures `WireSig`. The partial parser `frame : Request → Option Msg` reads a request as a
message. Signing returns `none` on a request that does not parse, and otherwise signs the message
with `alg.sign` under the given keys and returns `some` of the signature encoded by `encode`.
Verification returns `false` when the request or the wire signature (parsed by `decode`) does not
parse, and otherwise runs `alg.verify`. Key generation is that of `alg`.

The reply type `Option WireSig` records a rejected request as `none`, apart from the signatures,
and `readback` is `id`.

## Main definitions

* `SignatureAlg.SigningView.Encoding.sign`: sign a request, rejecting one that does not parse.
* `SignatureAlg.SigningView.Encoding.verify`: verify a wire signature, rejecting a request or
  signature that does not parse.
* `SignatureAlg.SigningView.rejectingEncoding`: the signing view built from these two.
-/

public section

universe v

namespace SignatureAlg.SigningView.Encoding

/-- Sign a request: return `none` when `frame` does not parse it, and otherwise sign the parsed
message with `signer sk` and return `some` of the encoded signature. -/
@[expose] def sign {m : Type → Type v} [Monad m] {Request Msg SK Sig WireSig : Type}
    (frame : Request → Option Msg) (encode : Sig → WireSig) (signer : SK → Msg → m Sig)
    (sk : SK) (request : Request) : m (Option WireSig) :=
  match frame request with
  | none => pure none
  | some message => (some ∘ encode) <$> signer sk message

/-- Verify a wire signature: return `false` when `frame` does not parse the request or `decode`
does not parse the signature, and otherwise run `verifier` on the parsed message and
signature. -/
@[expose] def verify {m : Type → Type v} [Monad m] {Request Msg PK Sig WireSig : Type}
    (frame : Request → Option Msg) (decode : WireSig → Option Sig)
    (verifier : PK → Msg → Sig → m Bool) (pk : PK) (request : Request) (wire : WireSig) : m Bool :=
  match frame request with
  | none => pure false
  | some message => match decode wire with
    | none => pure false
    | some signature => verifier pk message signature

end SignatureAlg.SigningView.Encoding

namespace SignatureAlg.SigningView

/-- The signing view of `alg` on requests parsed by `frame` and signatures encoded by `encode`
and parsed by `decode`. Its replies are `Option WireSig`: `none` for a request that does not
parse, and `some` of the encoded signature otherwise. `readback` is `id`. It models a signing
service that rejects malformed requests. -/
@[expose] def rejectingEncoding {m : Type → Type v} [Monad m]
    {Request Msg PK SK Sig WireSig : Type} (alg : SignatureAlg m Msg PK SK Sig)
    (frame : Request → Option Msg) (encode : Sig → WireSig) (decode : WireSig → Option Sig) :
    SignatureAlg.SigningView m Request PK SK WireSig (Option WireSig) where
  keygen := alg.keygen
  sign pk sk request := Encoding.sign frame encode (fun key message => alg.sign pk key message)
    sk request
  verify := Encoding.verify frame decode alg.verify
  readback := id

/-- The key generation of `rejectingEncoding alg ...` is `alg.keygen`. -/
@[simp] theorem rejectingEncoding_keygen {m : Type → Type v} [Monad m]
    {Request Msg PK SK Sig WireSig : Type} (alg : SignatureAlg m Msg PK SK Sig)
    (frame : Request → Option Msg) (encode : Sig → WireSig) (decode : WireSig → Option Sig) :
    (rejectingEncoding alg frame encode decode).keygen = alg.keygen := rfl

/-- Signing returns `none` on a request that does not parse, and otherwise the encoded signature
that `alg.sign` returns under the given public and secret keys. -/
@[simp] theorem rejectingEncoding_sign {m : Type → Type v} [Monad m]
    {Request Msg PK SK Sig WireSig : Type} (alg : SignatureAlg m Msg PK SK Sig)
    (frame : Request → Option Msg) (encode : Sig → WireSig) (decode : WireSig → Option Sig)
    (pk : PK) (sk : SK) (request : Request) :
    (rejectingEncoding alg frame encode decode).sign pk sk request =
      match frame request with
      | none => pure none
      | some message => (some ∘ encode) <$> alg.sign pk sk message := rfl

/-- Verification returns `false` on a request or signature that does not parse, without running
`alg.verify`. -/
@[simp] theorem rejectingEncoding_verify {m : Type → Type v} [Monad m]
    {Request Msg PK SK Sig WireSig : Type} (alg : SignatureAlg m Msg PK SK Sig)
    (frame : Request → Option Msg) (encode : Sig → WireSig) (decode : WireSig → Option Sig)
    (pk : PK) (request : Request) (wire : WireSig) :
    (rejectingEncoding alg frame encode decode).verify pk request wire =
      match frame request with
      | none => pure false
      | some message => match decode wire with
        | none => pure false
        | some signature => alg.verify pk message signature := rfl

/-- The readback of `rejectingEncoding alg ...` is `id`: the reply `some w` reads back as the wire
signature `w`, and `none` as no signature. -/
@[simp] theorem rejectingEncoding_readback {m : Type → Type v} [Monad m]
    {Request Msg PK SK Sig WireSig : Type} (alg : SignatureAlg m Msg PK SK Sig)
    (frame : Request → Option Msg) (encode : Sig → WireSig) (decode : WireSig → Option Sig) :
    (rejectingEncoding alg frame encode decode).readback = id := rfl

end SignatureAlg.SigningView
