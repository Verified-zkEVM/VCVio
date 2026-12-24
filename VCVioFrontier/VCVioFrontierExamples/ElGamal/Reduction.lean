/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Crypto.Computational.ElGamal

public import CslibFrontier.Crypto.Computational.ElGamal
public import PolyFun.PFunctor.Handler
public import Examples.ElGamal.Basic
public import VCVioFrontierExamples.ElGamal.Choice
import CslibFrontier.Tactic.PPT

/-!
# The one-time ElGamal reduction as a program with three requests

The distinguisher receives a DDH tuple, calls the adversary to obtain messages and saved state,
flips its own fair challenge bit and calls the adversary again. Both adversary stages run under
one family of machine certificates. The program returns whether the adversary guessed the bit.

`ddhReduction_isPPT` certifies the distinguisher. Handled by `runRequest`, the source is the
do-block of `ddhReduction_eq`, and cslib-frontier's `ppt` certifies that block from the adversary's
certificates.
-/

public section

namespace VCVioFrontier.ElGamal

open Turing.MultiTapeTM Cslib.Crypto Cslib.Probability PFunctor

/-- The three operations of the encoded reduction. -/
inductive Request where
  | choose (n : ℕ) (pk : List Bool)
  | coin
  | guess (n : ℕ) (state ct : List Bool)

/-- The first response contains both challenge messages and the saved adversary state. -/
abbrev signature : PFunctor := ⟨Request, fun
  | .choose _ _ => Encryption.ChoiceOut (List Bool)
  | .coin | .guess .. => Bool⟩

/-- Close the adversary ports with their installed procedures and the coin port with a fair bit. -/
@[expose] noncomputable def runRequest (adv : Encryption.WordAdversary) :
    Handler Cslib.ProbComp signature where
  toFun
  | .choose n pk => adv.choose n pk
  | .coin => Cslib.ProbComp.uniform Bool
  | .guess n st ct => adv.guess n st ct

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

/-- For a fixed hidden bit the encoded challenge is exactly that of cslib-frontier's typed-message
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

/-! ## Strict PPT -/

open scoped PrimeOrderGroupFamily in
/-- The distinguisher is strict PPT whenever the adversary is. -/
theorem ddhReduction_isPPT {adv : Encryption.WordAdversary} (hA : adv.IsPPT) :
    (ddhReduction F adv).IsPPT := by
  unfold PrimeOrderGroupFamily.DDHDistinguisher.IsPPT
  simp only [ddhReduction_eq, oneTimeChoice, id_eq]
  ppt

end VCVioFrontier.ElGamal
