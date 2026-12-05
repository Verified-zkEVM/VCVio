/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Crypto.Computational.ElGamal.ProbComp

public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
public import PolyFunFrontier.Realizability.Adequacy.Monomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Honest ElGamal programs over a bounded exponent sampler

A request supplies a security parameter and a group description. Its response is the natural
exponent returned by the bounded fair-coin sampler. The honest algorithms compose these draws
with deterministic operations on encoded group elements and framed words.

Each honest algorithm has a derivation that follows its program, at the sampler's encodings
(`boundary`) and over the exponents the sampler can return. An answered request is encoded as the
request beside its exponent (`PFunctor.encMonomialIdx`). The sampler answers every request in
strict PPT, so `sample_access` gives everything that a draw needs
(`SigmaAccess.of_isPPTOn_monomial`), including the handler's certificate that the derivations need
to conclude strict PPT (`sample_access.isPPTOn`). The draw is `isPolyRealizableOn_monomialLift`,
an operation on the result that reads the input is `IsPolyRealizableOn.mapWith`, and a draw at a
projection of the input is `IsPolyRealizableOn.precomp`. Their rules decide equality of requests,
so the derivations take decidable equality of group descriptions.
-/

public section

namespace VCVioFrontier.ElGamal.Honest

open PFunctor PFunctor.DynSystem.DynComputation Turing.MultiTapeTM Cslib.Crypto

variable (F : PrimeOrderGroupFamily)

/-- An exponent request specifies its precision parameter and the group order to sample modulo. -/
abbrev signature := monomial (ℕ × F.Desc) ℕ

/-- Realize each request with Frontier's bounded fair-coin sampler. -/
@[expose, simps] noncomputable def sample : Handler Cslib.ProbComp (signature F) where
  toFun q := F.sampleExp q.1 q.2

/-! ## The sampler's encodings -/

/-- A request is encoded as its unary precision beside its group description. -/
abbrev encRequest : (ℕ × F.Desc) ↪ List Bool := encPair encUnary F.encDesc

/-- The sampler's interface at the given input and output encodings. -/
abbrev boundary {α β : Type} (input : α ↪ List Bool) (out : β ↪ List Bool) :
    Boundary StepClass.multiTapePolyTime (signature F) α β :=
  ⟨input, out, encRequest F, encMonomialIdx (encRequest F) encNat⟩

/-- The exponents the sampler can return at a request. -/
abbrev sampleAnswers : ∀ q, (signature F).B q → Prop := fun q a =>
  a ∈ (Cslib.ProbComp.eval (sample F q)).support

/-- The sampler answers every request in strict PPT, so its draws have everything they need at
these encodings. -/
theorem sample_access : SigmaAccess .punitSigma (fun _ => encRequest F) (fun _ => encNat) (sample F)
    (encRequest F) (encMonomialIdx (encRequest F) encNat) :=
  .of_isPPTOn_monomial (F.isPPTOn_sampleExp (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.snd _ _))

variable (desc : ℕ → F.Desc)

/-- Draw the exponent for a single operation in the group selected at security parameter `n`. -/
@[expose] def exponent (n : ℕ) : (signature F).FreeM ℕ :=
  FreeM.lift (P := signature F) (n, desc n)

/-- Draw a secret exponent and derive its framed public key and encoded secret key. -/
@[expose] def keygen (n : ℕ) : (signature F).FreeM (List Bool × List Bool) :=
  (fun a => (encPair F.encDesc encBits (desc n, F.encodeElGamalPublicKey (desc n, a)), encNat a))
    <$> exponent F desc n

/-- Draw fresh randomness and mask the input group-element word under the supplied public key. -/
@[expose] def encrypt (n : ℕ) (pk msg : List Bool) : (signature F).FreeM (List Bool) :=
  (fun b => encPair encBits encBits (F.encodeElGamalEncrypt (desc n, dropFrame pk, msg, b)))
    <$> exponent F desc n

/-- Unpack the ciphertext and secret exponent, then return the recovered group-element word. -/
@[expose] def decrypt (n : ℕ) (sk ct : List Bool) : (signature F).FreeM (Option (List Bool)) :=
  pure (some (F.elGamalDecryptDet desc n sk ct))

/-- A sampler request receives exactly the answer supplied at its precision and description. -/
theorem liftM_exponent {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : Handler m (signature F)) (n : ℕ) :
    (exponent F desc n).liftM H = H (n, desc n) :=
  FreeM.liftM_lift (P := signature F) H (n, desc n)

/-- Handling key generation yields Frontier's bounded key generator as a program. -/
theorem liftM_keygen (n : ℕ) :
    (keygen F desc n).liftM (sample F) = F.elGamalKeyGenProb desc n := by
  simp only [keygen, FreeM.liftM_map, liftM_exponent,
    PrimeOrderGroupFamily.elGamalKeyGenProb, sample_apply, bind_pure_comp]

/-- Handling encryption yields Frontier's bounded encryptor, including framing. -/
theorem liftM_encrypt (n : ℕ) (pk msg : List Bool) :
    (encrypt F desc n pk msg).liftM (sample F) =
      F.elGamalEncryptProb (fun _ m => m) desc n pk msg := by
  simp only [encrypt, FreeM.liftM_map, liftM_exponent,
    PrimeOrderGroupFamily.elGamalEncryptProb, sample_apply, bind_pure_comp]

/-- Decryption is independent of each sampling request. -/
theorem liftM_decrypt (n : ℕ) (sk ct : List Bool) :
    (decrypt F desc n sk ct).liftM (sample F) = pure (some (F.elGamalDecryptDet desc n sk ct)) :=
  FreeM.liftM_pure _ _

/-- Install a caller-supplied exponent in a deterministic run of an honest algorithm. -/
@[expose, simps] def fixedExponent (a : ℕ) : Handler Id (signature F) where
  toFun _ := a

/-- With a chosen exponent the generator returns its encoded key pair. -/
theorem keygen_fixedExponent (n a : ℕ) :
    (keygen F desc n).liftM (fixedExponent F a) =
      (encPair F.encDesc encBits (desc n, F.encodeElGamalPublicKey (desc n, a)), encNat a) := by
  rw [keygen, FreeM.liftM_map, liftM_exponent]
  rfl

/-- With a chosen nonce the encryptor returns its deterministic framed ciphertext. -/
theorem encrypt_fixedExponent (n b : ℕ) (pk msg : List Bool) :
    (encrypt F desc n pk msg).liftM (fixedExponent F b) =
      encPair encBits encBits (F.encodeElGamalEncrypt (desc n, dropFrame pk, msg, b)) := by
  rw [encrypt, FreeM.liftM_map, liftM_exponent]
  rfl

/-- Installing exponents `a` and `b` in the key generator and encryptor recovers the message
after decryption, for *all* natural exponents, independently of the law used to draw them. -/
theorem decrypt_encrypt_fixedExponent (n a b : ℕ) (m : F.Carrier (desc n)) :
    let keys := (keygen F desc n).liftM (fixedExponent F a)
    let ct := (encrypt F desc n keys.1 (F.encode (desc n) m)).liftM (fixedExponent F b)
    (decrypt F desc n keys.2 ct).liftM (fixedExponent F a) = some (F.encode (desc n) m) := by
  dsimp only
  rw [keygen_fixedExponent, encrypt_fixedExponent, decrypt, FreeM.liftM_pure]
  change some (F.elGamalDecryptDet _ _ _ _) = _
  simp only [PrimeOrderGroupFamily.elGamalDecryptDet, PrimeOrderGroupFamily.encodeElGamalEncrypt,
    ofBits_encNat, unframe_encPair_encBits, dropFrame_encPair_encBits]
  exact congrArg some (F.decodeElGamal_encodeElGamalEncrypt (desc n) a b m)

variable {desc} (hd : ComputableInPolyTime desc encUnary F.encDesc)
include hd

/-- A sampler request is one call, made in polynomial time from the security parameter for a
polynomial-time family of group descriptions. -/
theorem exponent_realized [DecidableEq F.Desc] :
    IsPolyRealizableOn StepClass.multiTapePolyTime (boundary F encUnary encNat) (sampleAnswers F)
      Set.univ (exponent F desc) :=
  isPolyRealizableOn_monomialLift (sample_access F) (ComputableInPolyTime.id'.prod hd)

/-- Key generation draws its exponent, then derives the public key and encodes the secret key. -/
theorem keygen_realized [DecidableEq F.Desc] :
    IsPolyRealizableOn StepClass.multiTapePolyTime (boundary F encUnary (encPair encBits encBits))
      (sampleAnswers F) Set.univ (keygen F desc) := by
  let hd' := hd.comp' (ComputableInPolyTime.fst encUnary encNat)
  let ha := ComputableInPolyTime.snd encUnary encNat
  -- Draw the exponent, then build the key pair from the security parameter and the exponent.
  exact (exponent_realized F hd).mapWith ((hd'.prod
    (F.computableInPolyTime_encodeElGamalPublicKey.comp' (hd'.prod ha))).encoding_comp.prod
      ha.encoding_comp)

/-- Encryption draws its nonce, then builds the framed ciphertext. -/
theorem encrypt_realized [DecidableEq F.Desc] :
    IsPolyRealizableOn StepClass.multiTapePolyTime (boundary F (encKeyedInput encBits) encBits)
      (sampleAnswers F) Set.univ
      (fun p : ℕ × List Bool × List Bool => encrypt F desc p.1 p.2.1 p.2.2) := by
  let ein := encKeyedInput encBits
  let hn := ComputableInPolyTime.fst encUnary (encPair encBits encBits)
  let hp := ComputableInPolyTime.fst ein encNat
  let hb := ComputableInPolyTime.snd ein encNat
  -- Draw the nonce at the security parameter, then mask the message under the public key.
  exact ((exponent_realized F hd).precomp hn).mapWith
    (F.computableInPolyTime_encodeElGamalEncrypt.comp'
      ((hd.comp' hp.fst').prod ((ComputableInPolyTime.dropFrame.comp' hp.snd'.fst').prod
        (hp.snd'.snd'.prod hb)))).encoding_comp

/-- Decryption draws nothing and returns the option-valued plaintext. -/
theorem decrypt_realized [DecidableEq F.Desc] :
    IsPolyRealizableOn StepClass.multiTapePolyTime
      (boundary F (encKeyedInput encBits) (encOption encBits)) (sampleAnswers F) Set.univ
      (fun p : ℕ × List Bool × List Bool => decrypt F desc p.1 p.2.1 p.2.2) :=
  isPolyRealizableOn_ofFn ((ComputableInPolyTime.optionSome encBits).comp'
    (F.computableInPolyTime_elGamalDecryptDet hd))

end VCVioFrontier.ElGamal.Honest
