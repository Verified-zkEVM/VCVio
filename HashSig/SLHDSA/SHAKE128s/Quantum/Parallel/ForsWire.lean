/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Proof.SignatureCanonical
public import HashSig.SLHDSA.SHAKE128s.Quantum.FiniteDomain
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsRecords
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsWork
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Sampling
public import HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Domain

/-!
# Finite public programs for the projected parallel experiment

A program sees the public batch ports and classical optional signature bytes.
The nonce cache, digest ledger and signing log are kept by the experiment.
All local instruments have finitely many outcomes and may decrease trace.
The domain includes every bounded direct input and every nonce at any
signing or terminal frame reached through canonical signature replies.
-/

public section

open Quantum IPFunctor
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp ForsCoverage

/-- Arbitrary dependent local instruments with finite outcome sets. -/
abbrev operations : LocalSig where
  Op A := {o : LocalSig.instruments.{0}.Op A // Finite (LocalSig.instruments.Outcome o)}
  Outcome o := LocalSig.instruments.Outcome o.val
  next o := LocalSig.instruments.next o.val

/-- Coherent width-indexed hash ports and a classical optional byte reply per request. -/
abbrev ports (B : ℕ) : QuantumOracleSpec where
  Port := ℕ ⊕ Message
  In := Sum.elim (fun k => QReg.of (Fin k → QuantumGame.Address B × DigestBits))
    (fun _ => QReg.of Unit)
  Out := Sum.elim (fun k => QReg.of (Fin k → QuantumGame.Address B × DigestBits))
    (fun _ => QReg.of Unit)
  Result := Sum.elim (fun _ => Unit) (fun _ => Option Bytes)

/-- An adaptive public computation with a terminal byte forgery. -/
abbrev Program (B : ℕ) := QuantumComp operations (ports B) (fun _ => Game.Forgery)

/-- Number of coherent calls, including empty batches. -/
@[expose] def rounds : ℕ ⊕ Message → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

/-- Number of direct oracle evaluations. -/
@[expose] def points : ℕ ⊕ Message → ℕ := Sum.elim id (fun _ => 0)

/-- Zero budget for this charge forbids batches wider than the chosen limit. -/
@[expose] def widthExcess (P : ℕ) (i : ℕ ⊕ Message) : ℕ := points i - P

/-- Number of classical requests, including repeats and invalid frames. -/
@[expose] def requests : ℕ ⊕ Message → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

variable {B : ℕ} {A : QReg}

noncomputable section
/-- The finite set of canonical replies also includes signing failure. -/
local instance : Fintype (Option Signature) := Fintype.ofFinite _

/-- Frames reachable from a public program over every canonical signing reply,
including failure. Local support is overapproximated by all outcomes. -/
@[expose] def frames (p : Program B A) : Finset Bytes :=
  IFreeM.fold (P := QuantumComp.toIPFunctor operations (ports B))
    (D := fun _ => Finset Bytes)
    (fun _ y => y.message.frame.toList.toFinset)
    (fun _ cmd next => match cmd with
      | .prim o =>
        letI : Finite (operations.Outcome o) := o.property
        letI := Fintype.ofFinite (operations.Outcome o)
        Finset.univ.biUnion fun z : operations.Outcome o => next (.up z)
      | .query (.inl _) _ _ => next (.up ())
      | .query (.inr m) _ _ => m.frame.toList.toFinset ∪
          Finset.univ.biUnion fun z : Option Signature => next (.up (z.map Signature.toBytes))) p

/-- The frames after any local outcome belong to the frame set of the entire operation. -/
theorem frames_prim (o : operations.Op A) (next : ∀ z, Program B (operations.next o z))
    (z : operations.Outcome o) : frames (next z) ⊆ frames (primBind o next) := by
  let : Finite (operations.Outcome o) := o.property
  let := Fintype.ofFinite (operations.Outcome o)
  exact Finset.subset_biUnion_of_mem (fun b => frames (next b)) (Finset.mem_univ z)

/-- A signing step covers the request frame, when present, and the frames reached after failure
or any serialized signature. -/
theorem frames_sign (m : Message) (W : QReg) (e : A ≃ Unit × W)
    (next : Option Bytes → Program B (QReg.of (Unit × W))) :
    frames (queryBind (.inr m) W e next) = m.frame.toList.toFinset ∪
      Finset.univ.biUnion (fun z : Option Signature => frames (next (z.map Signature.toBytes))) :=
  rfl

/-- A set covering the signing step contains its request frame, when present, and covers the
continuation of every allowed reply. -/
theorem sign_support {F : Finset Bytes} (setup : Setup) (m : Message) (W : QReg)
    (e : A ≃ Unit × W) (next : Option Bytes → Program B (QReg.of (Unit × W)))
    (cover : frames (queryBind (.inr m) W e next) ⊆ F) :
    (∀ f, m.frame = some f → f ∈ F) ∧
      ∀ z : SigningResult, ∀ c, cacheReplyAllowed setup (B := B) (.inr m) z c →
        frames (next z.2) ⊆ F := by
  rw [frames_sign] at cover
  refine ⟨fun f hf => cover (Finset.mem_union_left _ (by simp [hf])), ?_⟩
  intro z c allowed f hf
  obtain ⟨sig, eq⟩ : ∃ sig : Option Signature, sig.map Signature.toBytes = z.2 :=
    replyAllowed_of_cacheReplyAllowed setup (B := B) (.inr m) z c allowed
  exact cover (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨sig, Finset.mem_univ _, by rwa [eq]⟩))

/-- FIPS queries reachable after key generation, including all signing replies
in the support of each request and every local instrument outcome. -/
@[expose] def wireInputs (keys : SecretKeyCore FIPS205.core × PublicKeyCore FIPS205.core)
    (p : Program B A) : Finset Bytes :=
  IFreeM.fold (P := QuantumComp.toIPFunctor operations (ports B))
    (D := fun _ => Finset Bytes)
    (fun _ y => QuantumGame.phaseKeys (FIPS205.scheme.verify keys.2 y.message y.signature)
      (fun _ => ∅))
    (fun _ cmd next => match cmd with
      | .prim o =>
        letI : Finite (operations.Outcome o) := o.property
        letI := Fintype.ofFinite (operations.Outcome o)
        Finset.univ.biUnion fun z : operations.Outcome o => next (.up z)
      | .query (.inl _) _ _ => next (.up ())
      | .query (.inr m) _ _ => QuantumGame.phaseKeys (FIPS205.scheme.sign keys.1 m)
          (fun reply => next (.up reply))) p

/-- The raw inputs cover the canonical graph, all FIPS phases, direct inputs,
digest reads and one randomizer address for each reachable frame. -/
@[expose] def rawInputs (pk : PublicKey) (p : Program B A) : Finset Bytes :=
  ((canonicalDomain ∪ (frames p).image (Hashing.randomizerInput 0 0)) ∪
    QuantumGame.phaseKeys FIPS205.scheme.keygen (fun keys => wireInputs keys p)) ∪
    (Finset.univ.image (QuantumGame.Address.bytes (B := B)) ∪
      (frames p).biUnion (fun f => Finset.univ.image fun r => Hashing.messageInput r pk f))

/-- Closing the input set under framed randomizer queries embeds each slice in the table. -/
@[expose] def domain (pk : PublicKey) (p : Program B A) : Finset Bytes :=
  RandomizerGate.closeRandomizerDomain (rawInputs pk p)

/-- All canonical addresses are represented even when the direct window is small. -/
theorem canonical_subset_domain (pk : PublicKey) (p : Program B A) :
    canonicalDomain ⊆ domain pk p :=
  ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left).trans
    (RandomizerGate.subset_closeRandomizerDomain _)

/-- The program domain contains every direct query address in the finite input window. -/
theorem inside (pk : PublicKey) (p : Program B A) (x : QuantumGame.Address B) :
    x.bytes ∈ domain pk p :=
  RandomizerGate.subset_closeRandomizerDomain _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)))

/-- The same frame set suffices for the deferred nonce tape and raw signing addresses. -/
@[expose]
def scope (pk : PublicKey) (p : Program B A) : SigningScope (domain pk p) pk (frames p) where
  frames := frames p
  tape := Finset.Subset.refl _
  raw f hf r := RandomizerGate.subset_closeRandomizerDomain _ (Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨f, hf, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩)))

end
end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
