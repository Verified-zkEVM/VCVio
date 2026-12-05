/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Crypto.Computational.ElGamal

public import CslibFrontier.Crypto.Computational.ElGamal
public import PolyFunFrontier.PFunctor.Free.Realization
public import Examples.ElGamal.Basic
public import VCVioFrontierExamples.ElGamal.Choice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import PolyFun.Realizability.PolyRunClosure
import PolyFunFrontier.Realizability.Adequacy.Sigma

/-!
# The one-time ElGamal reduction as a program with three requests

The distinguisher receives a DDH tuple, calls the adversary to obtain messages and saved state,
flips its own fair challenge bit and calls the adversary again. Both adversary stages run under
one family of machine certificates. The program returns whether the adversary guessed the bit.

`ddhReduction_isPPT` certifies the distinguisher by a derivation that follows `reductionSource`.
`presentation` presents the requests by three kinds, each with its own payload and answer
encodings. `SigmaAccess.of_isPPTOn` gives the certificate of the indexed sum from those of the
adversary stages and the fair coin, and `SigmaAccess.of_equiv` carries it to `runRequest`. The
derivation makes one `IsPolyRealizableOn.bindWith` per bind and one
`isPolyRealizableOn_handledCall` per request, each with a polynomial-time payload map, and
`isPolyRealizableOn_ofFn` scores the guess. `AdversaryRealization.machine` chooses its machine and
clock from the certificate.
-/

public section

namespace VCVioFrontier.ElGamal

open Turing.MultiTapeTM Cslib.Crypto Cslib.Probability PFunctor

/-- The three operations of the encoded reduction. -/
inductive Request where
  | choose (n : ℕ) (pk : List Bool)
  | coin
  | guess (n : ℕ) (state ct : List Bool)
  deriving DecidableEq

/-- The first response contains both challenge messages and the saved adversary state. -/
abbrev signature : PFunctor := ⟨Request, fun
  | .choose _ _ => Encryption.ChoiceOut (List Bool)
  | .coin | .guess .. => Bool⟩

/-- Close the adversary ports with their installed procedures and the coin port with a fair bit. -/
@[expose, simps -isSimp] noncomputable def runRequest (adv : Encryption.WordAdversary) :
    Handler Cslib.ProbComp signature where
  toFun
  | .choose n pk => adv.choose n pk
  | .coin => Cslib.ProbComp.uniform Bool
  | .guess n st ct => adv.guess n st ct

/-! ## Requests by kind -/

/-- The three kinds of request. -/
private inductive Kind
  | choose
  | coin
  | guess

private instance Kind.instFinite : Finite Kind := .of_surjective ![.choose, .coin, .guess] fun
  | .choose => ⟨0, rfl⟩ | .coin => ⟨1, rfl⟩ | .guess => ⟨2, rfl⟩

/-- The payload of each kind: the parameter and public key, nothing, or the parameter, saved state
and challenge ciphertext. -/
private abbrev Kind.Payload : Kind → Type
  | .choose => ℕ × List Bool
  | .coin => Unit
  | .guess => ℕ × List Bool × List Bool

/-- The answer to each kind: both messages and the saved state, or a bit. -/
private abbrev Kind.Answer : Kind → Type
  | .choose => Encryption.ChoiceOut (List Bool)
  | .coin | .guess => Bool

/-- Payloads as the adversary stages and the coin read them, with the parameter in unary. -/
private def Kind.encPayload : ∀ t : Kind, t.Payload ↪ List Bool
  | .choose => encPair encUnary encBits
  | .coin => encUnit
  | .guess => Encryption.encGuessInput

/-- Answers as the adversary stages and the coin write them. -/
private def Kind.encAnswer : ∀ t : Kind, t.Answer ↪ List Bool
  | .choose => Encryption.encChoiceOut encBits
  | .coin | .guess => encBool

/-- Requests by kind and payload, with the same answers. -/
private def presentation :
    PFunctor.sigma (fun t : Kind => monomial t.Payload t.Answer) ≃ₚ signature where
  equivA :=
    { toFun := fun
        | ⟨.choose, input⟩ => .choose input.1 input.2
        | ⟨.coin, _⟩ => .coin
        | ⟨.guess, input⟩ => .guess input.1 input.2.1 input.2.2
      invFun := fun
        | .choose n pk => ⟨.choose, (n, pk)⟩
        | .coin => ⟨.coin, ()⟩
        | .guess n state ct => ⟨.guess, (n, state, ct)⟩
      left_inv := by rintro ⟨_ | _ | _, _⟩ <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }
  equivB
    | ⟨.choose, _⟩ | ⟨.coin, _⟩ | ⟨.guess, _⟩ => Equiv.refl _

variable (F : PrimeOrderGroupFamily)

/-- Public key passed to message selection on the first component of a DDH tuple. -/
@[expose] def publicKey (x : F.DDHInput) : List Bool :=
  encPair F.encDesc encBits (x.groupParameters, F.encode x.groupParameters x.leftPublic)

/-- Mask the selected message by the third DDH element and frame the ciphertext. -/
@[expose] def challenge (x : F.DDHInput) (choice : Encryption.ChoiceOut (List Bool))
    (b : Bool) : List Bool :=
  let (first, second, _) := oneTimeChoice id choice
  encPair encBits encBits (F.encode x.groupParameters x.rightPublic,
    F.add (x.groupParameters, F.encode x.groupParameters x.candidateShared,
      if b then first else second))

/-- Encoded one-time DDH reduction, with separate message selection, coin and guess requests. -/
@[expose] def reductionSource (x : F.DDHInput) : signature.FreeM Bool :=
  elGamalAsymmEnc.oneTimeDDHReductionWith
    (FreeM.lift (P := signature) (Request.choose x.secParam (publicKey F x)))
    (FreeM.lift (P := signature) Request.coin)
    fun choice b => FreeM.lift (P := signature)
      (Request.guess x.secParam (Encryption.ChoiceOut.state choice) (challenge F x choice b))

/-- The source tree interpreted by the word adversary and independent fair coins. -/
@[expose] noncomputable def ddhReduction (adv : Encryption.WordAdversary) : F.DDHDistinguisher :=
  fun n d u v w => (reductionSource F ⟨⟨n, d, u, v⟩, w⟩).liftM (runRequest adv)

/-- Operational equation for the implemented distinguisher, exposing the saved word and challenge
bit in the order in which the original adversary procedures observe them. -/
theorem ddhReduction_eq (adv : Encryption.WordAdversary) (n : ℕ) (d : F.Desc)
    (u v w : F.Carrier d) : ddhReduction F adv n d u v w = (do
      let choice ← adv.choose n (encPair F.encDesc encBits (d, F.encode d u))
      let b ← Cslib.ProbComp.uniform Bool
      let (first, second, state) := oneTimeChoice id choice
      let g ← adv.guess n state (encPair encBits encBits (F.encode d v,
        F.add (d, F.encode d w, if b then first else second)))
      return b == g) := by
  have h (q : Request) :
      (FreeM.lift (P := signature) q).liftM (runRequest adv) = runRequest adv q :=
    FreeM.liftM_lift (P := signature) (runRequest adv) q
  simp only [ddhReduction, reductionSource, elGamalAsymmEnc.oneTimeDDHReductionWith,
    FreeM.liftM_bind, h, FreeM.liftM_pure]
  rfl

/-- For a fixed hidden bit the encoded challenge is exactly that of frontier's typed-message
reducer. Mixing the fixed-bit games also compares the guess with the actual challenge bit. -/
theorem eval_ddhReduction_fixedBits (adv : Encryption.WordAdversary) (n : ℕ) (d : F.Desc)
    (u v w : F.Carrier d) :
    Cslib.ProbComp.eval (ddhReduction F adv n d u v w) =
      (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun bit =>
        (Cslib.ProbComp.eval (F.elGamalMsgToDDHDistinguisher (fun _ _ _ _ => true)
          (fun _ m => m) adv bit n d u v w)).map (fun out => bit == out) := by
  rw [ddhReduction_eq]
  simp only [oneTimeChoice, id_eq, PrimeOrderGroupFamily.elGamalMsgToDDHDistinguisher,
    PrimeOrderGroupFamily.elGamalMsgToDDHDistinguisherWith, ite_true,
    Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure, Cslib.ProbComp.eval_uniform, PMF.map_bind]
  exact PMF.bind_comm _ _ _

/-! ## The reduction as a derivation -/

/-- Encoded DDH challenges as input, and requests and answered requests by kind through
`presentation`. -/
private noncomputable abbrev boundary {β : Type} (out : β ↪ List Bool) :
    DynSystem.DynComputation.Boundary StepClass.multiTapePolyTime signature F.DDHInput β :=
  ⟨F.encDDHInput, out,
    encOfEquiv presentation.equivA.symm (encSigma (encFinite Kind) Kind.encPayload),
    encOfEquiv presentation.idxEquiv.symm
      (encSigmaIdx (encSigma (encFinite Kind) Kind.encPayload) Kind.encAnswer)⟩

open DynSystem.DynComputation in
open scoped PrimeOrderGroupFamily in
/-- The compiled open source implements a strict uniform DDH distinguisher. The derivation makes
one step per bind and per request of `reductionSource`, and each step after the first reads the
results before it beside the DDH input. -/
theorem ddhReduction_isPPT {adv : Encryption.WordAdversary} (hA : adv.IsPPT) :
    (ddhReduction F adv).IsPPT := by
  -- The adversary stages answer their kinds of request and a fair bit answers the coin.
  have access := (SigmaAccess.of_isPPTOn (encFinite Kind) (encPayload := Kind.encPayload)
    (encAnswer := Kind.encAnswer) (procedure := fun
      | .choose => ⟨fun input => adv.choose input.1 input.2⟩
      | .coin => ⟨fun _ => Cslib.ProbComp.uniform Bool⟩
      | .guess => ⟨fun input => adv.guess input.1 input.2.1 input.2.2⟩) fun
      | .choose => hA.choose.on
      | .coin => isPPTOn_uniform_bool encUnit
      | .guess => hA.guess).of_equiv presentation (runRequest adv) fun
    | ⟨.choose, _⟩ | ⟨.coin, _⟩ | ⟨.guess, _⟩ => congrArg Cslib.ProbComp.eval (id_map _).symm
  refine IsPolyRealizableOn.isPPTOn (bd := boundary F encBool) (program := reductionSource F) _
    access.isPPTOn ?_
  -- Choose on the parameter and the public key.
  refine IsPolyRealizableOn.bindWith (isPolyRealizableOn_handledCall
    (bd := boundary F (Encryption.encChoiceOut encBits)) access Kind.choose
    (payload := fun x => (x.secParam, publicKey F x)) (by unfold publicKey; fun_prop)
    (ComputableInPolyTime.snd _ _)) ?_
  -- Flip the coin, beside the choice and the DDH input.
  refine IsPolyRealizableOn.bindWith (isPolyRealizableOn_handledCall
    (bd := (boundary F (Encryption.encChoiceOut encBits)).strongMid encBool) access Kind.coin
    (.const ()) (ComputableInPolyTime.snd _ _)) ?_
  -- Guess on the saved state and the challenge ciphertext, beside the coin.
  refine IsPolyRealizableOn.bindWith (isPolyRealizableOn_handledCall
    (bd := ((boundary F (Encryption.encChoiceOut encBits)).strongMid encBool).strongMid encBool)
    access Kind.guess (payload := fun p => (p.2.2.secParam, p.2.1.2, challenge F p.2.2 p.2.1 p.1))
    (by unfold challenge oneTimeChoice; fun_prop) (ComputableInPolyTime.snd _ _)) ?_
  -- Compare the guess with the coin.
  exact isPolyRealizableOn_ofFn (show ComputableInPolyTime _ _ _ by fun_prop)

end VCVioFrontier.ElGamal
