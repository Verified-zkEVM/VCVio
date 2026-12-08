/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Structural.ForgeryFrameDomain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Domain
import VCVio.EvalDist.Monad.UniformTable

/-!
# Drawing a memoized randomizer at its first signing request

The independent-memo signer reads each frame's randomizer from a uniformly sampled signing
tape (`signingTapeMemo`). For any observation that does not depend on one frame's memo cell,
`signingTapeMemo_resample` redraws that frame's nonce independently and installs it in the memo
used by every later call. `signingResult_of_frame` gives the signing result at a frame on a
publicly separated setup.
-/

public section

open Quantum OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalOverlay

/-- The randomizer function read by the independent-memo signer, including its fallback. -/
noncomputable def signingTapeMemo (S : Finset Bytes) (t : S → HashOutput) : Bytes → Digest :=
  Hashing.truncate ∘ OracleComp.extendTable (R := fun _ : Bytes => HashOutput) S t

/-- The signing-tape memo truncates the tape extended by the fallback table. -/
theorem signingTapeMemo_eq (S : Finset Bytes) (t : S → HashOutput) :
    signingTapeMemo S t =
      Hashing.truncate ∘ OracleComp.extendTable (R := fun _ : Bytes => HashOutput) S t := by
  unfold signingTapeMemo
  rfl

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
  rw [signingResult_reference_eq_base setup separated]
  simp only [signingResult, drawSigningDigest, hf, Option.map_some]

end SLHDSA.SHAKE128s.CanonicalOverlay
