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
import PolyFunFrontier.Realizability.Adequacy

/-!
# The one-time ElGamal reduction as a program with three requests

The distinguisher receives a DDH tuple, calls the adversary to obtain messages and saved state,
flips its own fair challenge bit and calls the adversary again. Both adversary stages run under
one family of machine certificates. The program returns whether the adversary guessed the bit.

`ddhReduction_isPPT` certifies the distinguisher through a polynomial run. Requests are encoded
by tag and payload (`encRequest`), and answered requests by tag, payload and answer (`encIndex`).
One handler certificate covers the three kinds of request (`runRequest_isPPTOn`). The run makes
the three calls in sequence: the first two calls keep their input beside their result, and the last
call scores the guess. `PolyRun.isPPTOn` turns the run into the distinguisher's certificate, and
`AdversaryRealization.machine` chooses its machine and clock from that certificate.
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

/-! ## Encoded requests and the handler certificate -/

/-- A request as its tag and payload: the parameter and public key, nothing, or the parameter,
saved state and challenge ciphertext. -/
private def Request.equivSum :
    Request ≃ (ℕ × List Bool) ⊕ (Unit ⊕ (ℕ × List Bool × List Bool)) where
  toFun
    | .choose n pk => .inl (n, pk)
    | .coin => .inr (.inl ())
    | .guess n state ct => .inr (.inr (n, state, ct))
  invFun
    | .inl (n, pk) => .choose n pk
    | .inr (.inl ()) => .coin
    | .inr (.inr (n, state, ct)) => .guess n state ct
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟩ | _) <;> rfl

/-- Requests are encoded by tag and payload, with the parameter in unary as in
`Encryption.encGuessInput`. -/
def encRequest : Request ↪ List Bool :=
  encOfEquiv Request.equivSum
    (encSum (encPair encUnary encBits) (encSum encUnit Encryption.encGuessInput))

/-- An answered request as its tag, payload and answer. -/
private def indexEquivSum : signature.Idx ≃
    ((ℕ × List Bool) × Encryption.ChoiceOut (List Bool)) ⊕
      (Bool ⊕ ((ℕ × List Bool × List Bool) × Bool)) where
  toFun
    | ⟨.choose n pk, choice⟩ => .inl ((n, pk), choice)
    | ⟨.coin, bit⟩ => .inr (.inl bit)
    | ⟨.guess n state ct, bit⟩ => .inr (.inr ((n, state, ct), bit))
  invFun
    | .inl ((n, pk), choice) => ⟨.choose n pk, choice⟩
    | .inr (.inl bit) => ⟨.coin, bit⟩
    | .inr (.inr ((n, state, ct), bit)) => ⟨.guess n state ct, bit⟩
  left_inv := by rintro ⟨_ | _ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

/-- Answered requests are encoded by tag, payload and answer. -/
def encIndex : signature.Idx ↪ List Bool :=
  encOfEquiv indexEquivSum
    (encSum (encPair (encPair encUnary encBits) (Encryption.encChoiceOut encBits))
      (encSum encBool (encPair Encryption.encGuessInput encBool)))

/-- The three kinds of request. -/
private inductive RequestKind where
  | choose
  | coin
  | guess

private instance RequestKind.instFinite : Finite RequestKind :=
  Finite.of_surjective ![.choose, .coin, .guess] fun
    | .choose => ⟨0, rfl⟩
    | .coin => ⟨1, rfl⟩
    | .guess => ⟨2, rfl⟩

/-- The kind of a request. -/
private def Request.kind (q : Request) : RequestKind :=
  (Request.equivSum q).elim (fun _ => .choose) (Sum.elim (fun _ => .coin) fun _ => .guess)

/-- The payload of each kind of request. -/
private abbrev RequestKind.Payload : RequestKind → Type
  | .choose => ℕ × List Bool
  | .coin => Unit
  | .guess => ℕ × List Bool × List Bool

/-- The answer to each kind of request. -/
private abbrev RequestKind.Answer : RequestKind → Type
  | .choose => Encryption.ChoiceOut (List Bool)
  | .coin | .guess => Bool

/-- Payloads are encoded as inside `encRequest`. -/
private def RequestKind.encPayload : (t : RequestKind) → t.Payload ↪ List Bool
  | .choose => encPair encUnary encBits
  | .coin => encUnit
  | .guess => Encryption.encGuessInput

/-- Answers are encoded as inside `encIndex`. -/
private def RequestKind.encAnswer : (t : RequestKind) → t.Answer ↪ List Bool
  | .choose => Encryption.encChoiceOut encBits
  | .coin | .guess => encBool

/-- The payload of a request of kind `t`, with a fixed value at requests of other kinds. -/
private def Request.payload : (t : RequestKind) → Request → t.Payload
  | .choose, q => (Request.equivSum q).elim id fun _ => (0, [])
  | .coin, _ => ()
  | .guess, q =>
    (Request.equivSum q).elim (fun _ => (0, [], [])) (Sum.elim (fun _ => (0, [], [])) id)

/-- The answered request of kind `t` at a request and an answer. -/
private def Request.reply : (t : RequestKind) → Request → t.Answer → signature.Idx
  | .choose, q, choice => indexEquivSum.symm (.inl (q.payload .choose, choice))
  | .coin, _, bit => indexEquivSum.symm (.inr (.inl bit))
  | .guess, q, bit => indexEquivSum.symm (.inr (.inr (q.payload .guess, bit)))

/-- Each kind of request is answered by an adversary stage or by a fair bit. -/
private noncomputable def RequestKind.procedure (adv : Encryption.WordAdversary) :
    (t : RequestKind) → t.Payload → Cslib.ProbComp t.Answer
  | .choose, input => adv.choose input.1 input.2
  | .coin, _ => Cslib.ProbComp.uniform Bool
  | .guess, input => adv.guess input.1 input.2.1 input.2.2

/-- The handler is strict PPT on encoded requests and answered requests when the word adversary
is. It answers the adversary stages with the adversary and the coin with a fair bit. -/
theorem runRequest_isPPTOn {adv : Encryption.WordAdversary} (hA : adv.IsPPT) :
    IsPPTOn encRequest encIndex fun position =>
      (fun answer => (⟨position, answer⟩ : signature.Idx)) <$> runRequest adv position := by
  have hview : ComputableInPolyTime Request.equivSum encRequest
      (encSum (encPair encUnary encBits) (encSum encUnit Encryption.encGuessInput)) :=
    .of_eq fun _ => rfl
  have hpayload (t : RequestKind) :
      ComputableInPolyTime (Request.payload t) encRequest t.encPayload := by
    cases t
    · exact (ComputableInPolyTime.sumElim .id' (.const _)).comp hview
    · exact .const ()
    · exact (ComputableInPolyTime.sumElim (.const _) (.sumElim (.const _) .id')).comp hview
  refine (runRequest adv).isPPTOn_of_finite_cases (tagEncoding := encFinite RequestKind)
    (payloadEncoding := RequestKind.encPayload) (answerEncoding := RequestKind.encAnswer)
    (tag := Request.kind) (payload := Request.payload) (procedure := RequestKind.procedure adv)
    (reply := Request.reply)
    ((ComputableInPolyTime.sumElim (.const _) (.sumElim (.const _) (.const _))).comp hview)
    hpayload (fun t => ?_) (fun t => ?_) fun position => by cases position <;> rfl
  · cases t
    · exact hA.choose.on
    · exact isPPTOn_uniform_bool encUnit
    · exact hA.guess
  · cases t
    · exact ((ComputableInPolyTime.sumInl _ (encSum encBool (encPair Encryption.encGuessInput
        encBool))).comp (((hpayload .choose).comp
        (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))).of_enc_eq
          fun _ => rfl
    · exact ((ComputableInPolyTime.sumInr (encPair (encPair encUnary encBits)
        (Encryption.encChoiceOut encBits)) _).comp ((ComputableInPolyTime.sumInl _
          (encPair Encryption.encGuessInput encBool)).comp
            (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
    · exact ((ComputableInPolyTime.sumInr (encPair (encPair encUnary encBits)
        (Encryption.encChoiceOut encBits)) _).comp ((ComputableInPolyTime.sumInr encBool _).comp
        (((hpayload .guess).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl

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

/-- Message selection reads the parameter and the public key, computed in polynomial time from
the encoded DDH input. -/
private theorem computableInPolyTime_chooseInput :
    ComputableInPolyTime (fun x : F.DDHInput => (x.secParam, publicKey F x)) F.encDDHInput
      (encPair encUnary encBits) :=
  (F.encDDHInput_secParam_polyTime .id').prod
    ((F.encDDHInput_groupParameters_polyTime .id').prod
      (F.encDDHInput_leftPublic_polyTime .id')).encoding_comp

/-- Guessing reads the parameter, the saved state and the challenge ciphertext, computed in
polynomial time from a computed DDH input, choice and bit. -/
private theorem computableInPolyTime_guessInput {γ : Type} {enc : γ ↪ List Bool}
    {x : γ → F.DDHInput} {choice : γ → Encryption.ChoiceOut (List Bool)} {b : γ → Bool}
    (hx : ComputableInPolyTime x enc F.encDDHInput)
    (hchoice : ComputableInPolyTime choice enc (Encryption.encChoiceOut encBits))
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => ((x a).secParam, (choice a).2,
      challenge F (x a) (choice a) (b a))) enc Encryption.encGuessInput := by
  refine (F.encDDHInput_secParam_polyTime hx).prod
    (((ComputableInPolyTime.snd _ _).comp hchoice).prod ?_)
  unfold challenge oneTimeChoice
  apply ComputableInPolyTime.encoding_comp
  exact (F.encDDHInput_rightPublic_polyTime hx).prod (F.computableInPolyTime_add.comp
    ((F.encDDHInput_groupParameters_polyTime hx).prod
      ((F.encDDHInput_candidateShared_polyTime hx).prod (ComputableInPolyTime.ite hb
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hchoice))
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hchoice))))))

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

/-! ## The reduction as a polynomial run -/

/-- The reduction reads an encoded DDH challenge and returns a bit, over encoded requests and
answered requests. -/
private abbrev reductionBoundary :
    DynSystem.DynComputation.Boundary StepClass.multiTapePolyTime signature F.DDHInput Bool :=
  ⟨F.encDDHInput, encBool, encRequest, encIndex⟩

open DynSystem.DynComputation in
/-- The compiled open source implements a strict uniform DDH distinguisher. Its machine makes the
three calls in sequence: the first two calls keep their input beside their result, and the last
call scores the guess. -/
theorem ddhReduction_isPPT {adv : Encryption.WordAdversary} (hA : adv.IsPPT) :
    (ddhReduction F adv).IsPPT := by
  have hhandler := runRequest_isPPTOn hA
  let allows : ∀ position, signature.B position → Prop := fun position answer =>
    answer ∈ (Cslib.ProbComp.eval (runRequest adv position)).support
  let bd₁ := (reductionBoundary F).withOut (Encryption.encChoiceOut encBits)
  let bd₂ := bd₁.strongMid encBool
  let bd₃ := bd₂.strongMid encBool
  -- The tag test of every call reads the request of an answered request.
  have hidx : ComputableInPolyTime indexEquivSum encIndex
      (encSum (encPair (encPair encUnary encBits) (Encryption.encChoiceOut encBits))
        (encSum encBool (encPair Encryption.encGuessInput encBool))) := .of_eq fun _ => rfl
  have hfst : ComputableInPolyTime (fun index : signature.Idx => index.1) encIndex encRequest :=
    ((ComputableInPolyTime.sumElim
      ((ComputableInPolyTime.sumInl _ (encSum encUnit Encryption.encGuessInput)).comp
        (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.sumElim
        ((ComputableInPolyTime.sumInr (encPair encUnary encBits) _).comp
          ((ComputableInPolyTime.sumInl _ Encryption.encGuessInput).comp (.const ())))
        ((ComputableInPolyTime.sumInr (encPair encUnary encBits) _).comp
          ((ComputableInPolyTime.sumInr encUnit _).comp (ComputableInPolyTime.fst _ _))))).comp
      hidx).of_enc_eq (by rintro ⟨_ | _ | _, _⟩ <;> rfl)
  -- Message selection on the parameter and public key.
  have hq₁ : ComputableInPolyTime (fun x : F.DDHInput => Request.choose x.secParam (publicKey F x))
      F.encDDHInput encRequest :=
    ((ComputableInPolyTime.sumInl _ (encSum encUnit Encryption.encGuessInput)).comp
      (computableInPolyTime_chooseInput F)).of_enc_eq fun _ => rfl
  have ha₁ : ComputableInPolyTime (fun p : F.DDHInput × signature.Idx =>
      (indexEquivSum p.2).elim Prod.snd fun _ => (([], []), []))
      (encPair F.encDDHInput encIndex) (Encryption.encChoiceOut encBits) := by
    fun_prop
  have ht₁ := Lens.isAdmissible_id_multiTapePolyTime bd₁ hfst
  -- The coin, reading nothing.
  have ha₂ : ComputableInPolyTime (fun p : (Encryption.ChoiceOut (List Bool) × F.DDHInput) ×
      signature.Idx => (indexEquivSum p.2).elim (fun _ => false) (Sum.elim id fun _ => false))
      (encPair (encPair (Encryption.encChoiceOut encBits) F.encDDHInput) encIndex) encBool := by
    fun_prop
  have ht₂ := Lens.isAdmissible_id_multiTapePolyTime bd₂ hfst
  -- The guess on the saved state and the challenge ciphertext, scored against the coin.
  let EB := encPair encBool (encPair (Encryption.encChoiceOut encBits) F.encDDHInput)
  have hq₃ : ComputableInPolyTime
      (fun p : Bool × (Encryption.ChoiceOut (List Bool) × F.DDHInput) =>
        Request.guess p.2.2.secParam p.2.1.2 (challenge F p.2.2 p.2.1 p.1)) EB encRequest :=
    ((ComputableInPolyTime.sumInr (encPair encUnary encBits) _).comp
      ((ComputableInPolyTime.sumInr encUnit _).comp (computableInPolyTime_guessInput F
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.fst _ _)))).of_enc_eq fun _ => rfl
  have ha₃ : ComputableInPolyTime
      (fun p : (Bool × (Encryption.ChoiceOut (List Bool) × F.DDHInput)) × signature.Idx =>
        p.1.1 == (indexEquivSum p.2).elim (fun _ => false)
          (Sum.elim (fun _ => false) Prod.snd))
      (encPair EB encIndex) encBool := by
    fun_prop
  have ht₃ := Lens.isAdmissible_id_multiTapePolyTime bd₃ hfst
  -- Each result has polynomial size at every answer the handler can give.
  have ho₁ := PolyRun.exists_size_answer_le_of_isPPTOn bd₁ _ hhandler hq₁ ha₁
  have ho₂ := PolyRun.exists_size_answer_le_of_isPPTOn bd₂ _ hhandler (.const Request.coin) ha₂
  have ho₃ := PolyRun.exists_size_answer_le_of_isPPTOn bd₃ _ hhandler hq₃ ha₃
  let R₁ : PolyRun _ bd₁ allows := PolyRun.call hq₁ ha₁ ht₁ ho₁
  let R₂ : PolyRun _ bd₂ allows := PolyRun.call (.const Request.coin) ha₂ ht₂ ho₂
  let R₃ : PolyRun _ bd₃ allows := PolyRun.call hq₃ ha₃ ht₃ ho₃
  exact PolyRun.isPPTOn (bd := reductionBoundary F) (program := reductionSource F) (runRequest adv)
    hhandler (R₁.seqCompWithInput (R₂.seqCompWithInput R₃))
    (R₁.implements_seqCompWithInput _ (PolyRun.implements_call hq₁ ha₁ ht₁ ho₁)
      (R₂.implements_seqCompWithInput R₃ (PolyRun.implements_call _ ha₂ ht₂ ho₂)
        (PolyRun.implements_call hq₃ ha₃ ht₃ ho₃)))

end VCVioFrontier.ElGamal
