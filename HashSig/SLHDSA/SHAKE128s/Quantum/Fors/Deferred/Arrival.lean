/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Sampling
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.FirstFrameSigning
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Transport
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls

/-!
# First signing arrivals with the compressed database

The selected prefix uses the same port instruments as the compiled wire program.
Its output retains the complete live database, adversary workspace and disclosure
ledger just before the first request at a specified frame.
-/

public section

open Quantum OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame QuantumComp ForsCoverage RandomizerGate

variable {B : ℕ} (D : Finset Bytes) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup)

/-- The first arrival at a signing frame under the compiled program's compressed
steps. Local operations frame the full private database. -/
noncomputable def compressedFirstFramePrefix (memo : Bytes → Digest) {S : QReg → Type}
    {A : QReg} (x : QuantumComp LocalSig.instruments (referenceSpec (QuantumGame.Address B)) S A)
    (served : List HashOutput) (frame : Bytes) :
    ArrivalInstrument (spec := referenceSpec (QuantumGame.Address B)) (H := List HashOutput)
      A (compressedRuntime D DigestBits).D :=
  let R := compressedRuntime D DigestBits
  rankPrefix R.D (selectsFrame frame) (fun _ _ h => h) (referenceLedger _)
    (fun o _ => (LocalSig.Interp.instruments o).frame R.D)
    (fun i E e h => R.run₂ .instruments (coveragePort D inside setup memo i E e h)) x served 0

/-- Up to this arrival the compressed database and the workspace are jointly
invariant under changing the selected memo cell. -/
theorem compressedFirstFramePrefix_eq_of_agree (left right : Bytes → Digest) {S : QReg → Type}
    {A : QReg} (x : QuantumComp LocalSig.instruments (referenceSpec (QuantumGame.Address B)) S A)
    (served : List HashOutput) (frame : Bytes) (agree : ∀ f, f ≠ frame → left f = right f) :
    compressedFirstFramePrefix D inside setup left x served frame =
      compressedFirstFramePrefix D inside setup right x served frame := by
  unfold compressedFirstFramePrefix
  apply rankPrefix_zero_eq_of_agree
  intro U i E e ledger hi
  cases i with
  | inl u => cases u; rfl
  | inr request =>
    have sign : coverageSign D (QReg.of (Unit × E)) setup left request =
        coverageSign D (QReg.of (Unit × E)) setup right request := by
      unfold coverageSign
      cases hf : request.frame with
      | none => rfl
      | some f =>
        have ne : f ≠ frame := by simpa [selectsFrame, hf] using hi
        simp only [agree f ne]
    simp only [coveragePort, sign]

/-- At a frame's first request in the stock compressed coverage program, the nonce
can be drawn independently of the complete arrival instrument. The observer receives
the same nonce in the future memo, including for subsequent requests at this frame. -/
theorem compressedWire_firstFrame_uniform {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (frame : referenceSigningFrames a)
    {α : Type} (observe : ArrivalInstrument (spec := referenceSpec (QuantumGame.Address B))
      (H := List HashOutput) (QReg.of (Workspace B E)) (compressedRuntime D DigestBits).D →
      (Bytes → Digest) → Digest → ProbComp α) :
    let S := suffixDomain (forgeryFrameDomain a)
    let visit := fun memo => compressedFirstFramePrefix D inside setup memo
      (wireProgram (a.main (Bridge.pkMap setup.pk)) []) [] frame.val
    (do
      let tape ← $ᵗ (S → HashOutput)
      let memo := signingTapeMemo S tape
      observe (visit memo) memo (memo frame.val))
    =ᵈ (do
      let nonce ← $ᵗ Digest
      let tape ← $ᵗ (S → HashOutput)
      let memo := signingTapeMemo S tape
      observe (visit memo) (Function.update memo frame.val nonce) nonce) := by
  intro S visit
  have sub : suffixDomain (signingFrameDomain a) ⊆ S :=
    Finset.image_subset_image (signingFrameDomain_subset_forgeryFrameDomain a)
  let index : S :=
    ⟨frame.val, sub (mem_suffixDomain_of_mem_referenceSigningFrames a frame.property)⟩
  exact signingTapeMemo_resample S index visit (fun _ _ =>
    compressedFirstFramePrefix_eq_of_agree D inside setup _ _ _ [] frame.val
      (fun _ ne => Function.update_of_ne ne _ _)) observe

end SLHDSA.SHAKE128s.CanonicalOverlay
