/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.ForgeryFrameDomain
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOverlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.RandomizerDomain
import VCVio.EvalDist.Monad.UniformTable

/-!
# Drawing a memoized randomizer at its first signing request

Before signing a fixed frame for the first time, every executed reference step is
independent of that frame's memo cell. The arrival instrument retains the digest
history and the complete incoming workspace. Resampling the cell at this point
preserves the law of any subsequent observation using the updated memo.
-/

public section

open Quantum OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumComp ShareGame

variable {X : Type} [Fintype X] [DecidableEq X]

private def selectsFrame (frame : Bytes) : (referenceSpec X).Port → Bool
  | .inl _ => false
  | .inr request => decide (request.frame = some frame)

/-- Stop immediately before the first signing request with the specified valid frame.
Earlier classical and coherent calls run against the canonical reference table. -/
noncomputable def firstSigningFramePrefix {L : LocalSig} (I : L.Interp)
    (address : X → Bytes) (setup : Setup) (base : Bytes → HashOutput) (memo : Bytes → Digest)
    {Z : QReg → Type} {A : QReg} (x : QuantumComp L (referenceSpec X) Z A)
    (served : List HashOutput) (frame : Bytes) :
    ArrivalInstrument (spec := referenceSpec X) (H := List HashOutput) A (QReg.of Unit) :=
  rankPrefix _ (selectsFrame frame) (fun _ _ h => h) (referenceLedger X)
    (fun o _ => (I o).frame Unit)
    (fun i E e h => (referenceRuntime address base memo setup h).queryStep i E e) x served 0

/-- Changing only the queried frame's memo cell preserves the whole first-arrival
instrument, including the mass of a branch whose later continuation loses trace. -/
theorem firstSigningFramePrefix_eq_of_agree {L : LocalSig} (I : L.Interp)
    (address : X → Bytes) (setup : Setup) (base : Bytes → HashOutput) (left right : Bytes → Digest)
    {Z : QReg → Type} {A : QReg} (x : QuantumComp L (referenceSpec X) Z A)
    (served : List HashOutput) (frame : Bytes) (agree : ∀ f, f ≠ frame → left f = right f) :
    firstSigningFramePrefix I address setup base left x served frame =
      firstSigningFramePrefix I address setup base right x served frame := by
  unfold firstSigningFramePrefix
  apply rankPrefix_zero_eq_of_agree
  intro U i E e h hi
  cases i with
  | inl _ => rfl
  | inr request =>
    have draw :
        drawSigningDigest (reference setup h base) setup.pk left request =
          drawSigningDigest (reference setup h base) setup.pk right request := by
      unfold drawSigningDigest
      cases hf : request.frame with
      | none => rfl
      | some f =>
        have ne : f ≠ frame := by simpa [selectsFrame, hf] using hi
        simp only [Option.map_some, agree f ne]
    have step :
        (referenceRuntime address base left setup h).step (.inr request) =
          (referenceRuntime address base right setup h).step (.inr request) :=
      congrArg (fun d => SubInstrument.pure (d, assembleSignature setup d)) draw
    unfold QuantumRuntime.queryStep
    rw [step]

/-- The randomizer function read by the independent-memo signer, including its fallback. -/
noncomputable def signingTapeMemo (S : Finset Bytes) (t : S → HashOutput) : Bytes → Digest :=
  Hashing.truncate ∘ OracleComp.extendTable (R := fun _ : Bytes => HashOutput) S t

private theorem signingTapeMemo_update (S : Finset Bytes) (t : S → HashOutput) (f : S)
    (raw : HashOutput) :
    signingTapeMemo S (Function.update t f raw) =
      Function.update (signingTapeMemo S t) f.val (Hashing.truncate raw) := by
  funext x
  by_cases h : x = f.val
  · subst x
    simp only [signingTapeMemo, Function.comp_apply, extendTable_subtype, Function.update_self]
  · simp only [signingTapeMemo, Function.comp_apply, extendTable_update,
      Function.update_of_ne h]

/-- A uniformly sampled signing tape permits redrawing one nonce after any observation
invariant under changing just that frame. Later calls use the updated memo. -/
theorem signingTapeMemo_resample {V : Type*} {α : Type}
    (S : Finset Bytes) (frame : S) (visit : (Bytes → Digest) → V)
    (invariant : ∀ (memo : Bytes → Digest) (nonce : Digest),
      visit (Function.update memo frame.val nonce) = visit memo)
    (observe : V → (Bytes → Digest) → Digest → ProbComp α) :
    (do
      let tape ← $ᵗ (S → HashOutput)
      let memo := signingTapeMemo S tape
      observe (visit memo) memo (memo frame))
    =ᵈ (do
      let nonce ← $ᵗ Digest
      let tape ← $ᵗ (S → HashOutput)
      let memo := signingTapeMemo S tape
      observe (visit memo)
        (Function.update memo frame.val nonce) nonce) := by
  classical
  let : MeasurableSpace α := ⊤
  let use := fun (t : S → HashOutput) (word : HashOutput) =>
    observe (visit (signingTapeMemo S t)) (signingTapeMemo S t) (Hashing.truncate word)
  have law := EvalDistEq.of_evalDist_eq (evalDist_bind_cell_extract
    ($ᵗ HashOutput : ProbComp _) ($ᵗ (S → HashOutput) : ProbComp _)
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample frame use)
  let consume := fun nonce => do
    let t ← $ᵗ (S → HashOutput)
    let memo := signingTapeMemo S t
    observe (visit memo) (Function.update memo frame.val nonce) nonce
  have changeNonce := KeygenUniform.truncate_uniform.bind_left consume
  rw [bind_map_left] at changeNonce
  refine EvalDistEq.trans ?_ (law.trans (EvalDistEq.trans ?_ changeNonce))
  · apply EvalDistEq.bind_right
    intro t
    simp only [use, signingTapeMemo, Function.comp_apply, extendTable_subtype]
    exact EvalDistEq.refl _
  · apply EvalDistEq.bind_right
    intro raw
    apply EvalDistEq.bind_right
    intro t
    simp only [use, signingTapeMemo_update, invariant]
    exact EvalDistEq.refl _

/-- A first signing nonce can be drawn independently of the incoming instrument at
that frame. The continuation receives the updated memo, so all later accesses,
including repeats of the same frame, use that nonce. The base table is held fixed. -/
theorem firstSigningFramePrefix_uniform {L : LocalSig} (I : L.Interp)
    (address : X → Bytes) (setup : Setup) (base : Bytes → HashOutput)
    {Z : QReg → Type} {A : QReg} (x : QuantumComp L (referenceSpec X) Z A)
    (served : List HashOutput) (S : Finset Bytes) (frame : S) {α : Type}
    (observe : ArrivalInstrument (spec := referenceSpec X) (H := List HashOutput) A (QReg.of Unit) →
      (Bytes → Digest) → Digest → ProbComp α) :
    (do
      let tape ← $ᵗ (S → HashOutput)
      let memo := signingTapeMemo S tape
      observe (firstSigningFramePrefix I address setup base memo x served frame) memo (memo frame))
    =ᵈ (do
      let nonce ← $ᵗ Digest
      let tape ← $ᵗ (S → HashOutput)
      let memo := signingTapeMemo S tape
      observe (firstSigningFramePrefix I address setup base memo x served frame)
        (Function.update memo frame.val nonce) nonce) :=
  signingTapeMemo_resample S frame (fun memo => firstSigningFramePrefix I address setup base memo
    x served frame) (fun _ _ => firstSigningFramePrefix_eq_of_agree I address setup base _ _ x
      served frame (fun _ ne => Function.update_of_ne ne _ _)) observe

/-- On a publicly separated setup, signing reads the digest from the raw base table.
For a fixed memo and frame, the nonce, digest and encoded signature are independent
of how many other disclosures intervened. -/
theorem signingResult_of_frame (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (base : Bytes → HashOutput) (memo : Bytes → Digest) (served : List HashOutput)
    (request : Message) (frame : Bytes) (hf : request.frame = some frame) :
    let nonce := memo frame
    let draw := some (nonce, base (Hashing.messageInput nonce setup.pk frame))
    signingResult memo setup (reference setup served base) request =
      (draw, assembleSignature setup draw) := by
  have clear : openAt setup served (Hashing.messageInput (memo frame) setup.pk frame) = none :=
    ServedAgreement.openCache_messageInput_eq_none setup.publicSeed _ setup.pk frame separated
      _ setup.table
  simp only [signingResult, drawSigningDigest, hf, Option.map_some, reference, clear,
    Option.getD_none]

/-- For the compiled wire adversary, expose the unnormalized incoming state and the
honest signing result at a covered frame's first request. An independent nonce gives
the same joint law, with the raw digest read at its encoded address in the fixed
base table and the nonce installed in the memo for subsequent calls. -/
theorem wire_firstSigningRead_uniform {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (base : Bytes → HashOutput) (frame : referenceSigningFrames a)
    (arrival : QueryArrival (referenceSpec (QuantumGame.Address B)) (List HashOutput))
    (request : Message) (port : arrival.port = .inr request) (hf : request.frame = some frame.val)
    {α : Type} (observe : SubState (arrival.input × Unit) → SigningResult →
      (Bytes → Digest) → ProbComp α) :
    let S := RandomizerGate.suffixDomain (forgeryFrameDomain a)
    let arrivals := fun memo => firstSigningFramePrefix .instruments QuantumGame.Address.bytes
      setup base memo (wireProgram (a.main (Bridge.pkMap setup.pk)) []) [] frame.val
    let initial := a.initial.prod (SubState.basis ())
    let reply (memo : Bytes → Digest) (i : (referenceSpec (QuantumGame.Address B)).Port) :=
      match i with
      | .inl _ => (none, none)
      | .inr m => signingResult memo setup (reference setup arrival.history base) m
    (do
      let tape ← $ᵗ (S → HashOutput)
      let memo := signingTapeMemo S tape
      observe ((arrivals memo).post initial arrival) (reply memo arrival.port) memo)
    =ᵈ (do
      let nonce ← $ᵗ Digest
      let tape ← $ᵗ (S → HashOutput)
      let memo := signingTapeMemo S tape
      let draw := some (nonce, base (Hashing.messageInput nonce setup.pk frame.val))
      observe ((arrivals memo).post initial arrival) (draw, assembleSignature setup draw)
        (Function.update memo frame.val nonce)) := by
  intro S arrivals initial reply
  have sub : RandomizerGate.suffixDomain (signingFrameDomain a) ⊆ S :=
    Finset.image_subset_image (signingFrameDomain_subset_forgeryFrameDomain a)
  let index : S :=
    ⟨frame.val, sub (mem_suffixDomain_of_mem_referenceSigningFrames a frame.property)⟩
  rw [port]
  simp only [reply, signingResult_of_frame setup separated base _ arrival.history request _ hf]
  exact firstSigningFramePrefix_uniform .instruments QuantumGame.Address.bytes setup base
    (wireProgram (a.main (Bridge.pkMap setup.pk)) []) [] S index
    (fun pre future nonce =>
      let draw := some (nonce, base (Hashing.messageInput nonce setup.pk frame.val))
      observe (pre.post initial arrival) (draw, assembleSignature setup draw) future)

end SLHDSA.SHAKE128s.CanonicalOverlay
