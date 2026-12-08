/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointAdvantage
public import VCVio.Quantum.Comp.PortSupport
import HashSig.SLHDSA.SHAKE128s.Proof.SignatureCanonical
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Adversary
import all HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Domain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay

/-!
# A finite suffix tape covering reference signing requests

A classical signing reply is either absent or the encoding of a finite signature.
Coins, basis reads and the wire adversary's local measurements also have finite
outcome types. Their adaptive continuations therefore use a finite set of frames,
uniformly over the memo, the base table and the disclosure history.
-/

public section

open Quantum OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame QuantumComp RandomizerGate

private abbrev Spec (B : ℕ) := referenceSpec (QuantumGame.Address B)

/-- A signing port may only request a valid frame in the finite support. -/
@[expose]
def frameAllowed {B : ℕ} (S : Finset Bytes) : (referenceSpec (QuantumGame.Address B)).Port → Prop
  | .inl _ => True
  | .inr msg => ∀ f, msg.frame = some f → f ∈ S

/-- Signing continuations accept invalid replies and canonically encoded signatures. -/
@[expose]
def replyAllowed {B : ℕ} : (i : (referenceSpec (QuantumGame.Address B)).Port) →
    (referenceSpec (QuantumGame.Address B)).Result i → Prop
  | .inl _, _ => True
  | .inr _, r => ∃ sig : Option Signature, sig.map Signature.toBytes = r.2

/-- Syntactic support of signing frames along possible source outcomes. -/
abbrev SigningFrameSupport {B : ℕ} {Z : QReg → Type} {A : QReg} (S : Finset Bytes)
    (x : QuantumComp LocalSig.instruments (referenceSpec (QuantumGame.Address B)) Z A) :=
  PortSupport (fun o b => (LocalSig.Interp.instruments o).branch b ≠ 0)
    replyAllowed (frameAllowed S) x

private abbrev Covered := @SigningFrameSupport

private theorem covered_mono {B : ℕ} {Z : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments (Spec B) Z A}
    {S T : Finset Bytes} (h : Covered S x) (sub : S ⊆ T) : Covered T x :=
  h.mono fun i => by
    cases i with
    | inl _ => exact id
    | inr msg => exact fun hp f hf => sub (hp f hf)

private abbrev HasCover {B : ℕ} {Z : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments (Spec B) Z A) := ∃ S : Finset Bytes, Covered S x

private theorem commonCover {B : ℕ} {Z : QReg → Type} {α : Type} [Finite α]
    {A : α → QReg} (k : (a : α) → QuantumComp LocalSig.instruments (Spec B) Z (A a))
    (hk : ∀ a, HasCover (k a)) : ∃ S, ∀ a, Covered S (k a) := by
  classical
  let := Fintype.ofFinite α
  choose sets hs using hk
  exact ⟨Finset.univ.biUnion sets, fun a => covered_mono (hs a)
    (Finset.subset_biUnion_of_mem sets (Finset.mem_univ a))⟩

private theorem coverAct {B : ℕ} {α β : Type} [Finite α] {A C D : QReg}
    (op : SubInstrument A C α) (k : α → QComp (Spec B) C D β)
    (hk : ∀ a, HasCover (k a)) : HasCover ((QComp.act op).bind k) := by
  obtain ⟨S, hs⟩ := commonCover k hk
  exact ⟨S, .primBind _ _ (fun a _ => hs a)⟩

private theorem measure_zero {B : ℕ} (msg : Message) (W : QReg) (r : SigningResult)
    (sig : Option Bytes) (hne : sig ≠ r.2) :
    (QComp.callBasisMeasure (spec := Spec B) (.inr msg) W (fun _ r => r.2) r).branch sig = 0 := by
  classical
  unfold QComp.callBasisMeasure SubInstrument.bind SubInstrument.pure
  erw [DSubInstrument.branch_bind_bind_unit_ret]
  rw [DSubInstrument.branch_frame_apply, DSubInstrument.classical,
    DSubInstrument.branch_map_apply_univ]
  simp only [hne.symm, ↓reduceDIte]
  rw [Finset.sum_const_zero, MatrixMap.amplify_zero, LinearMap.comp_zero]

private theorem coverSign {B : ℕ} {β : Type} {W D : QReg} (msg : Message)
    (k : Option Bytes → QComp (Spec B) W D β)
    (hk : ∀ sig : Option Signature, HasCover (k (sig.map Signature.toBytes))) :
    HasCover ((QComp.callBasis (spec := Spec B) (.inr msg) W () (fun _ r => r.2)).bind k) := by
  classical
  obtain ⟨S, hs⟩ := commonCover (fun sig : Option Signature => k (sig.map Signature.toBytes)) hk
  let T := msg.frame.toList.toFinset ∪ S
  refine ⟨T, ?_⟩
  simp only [QComp.callBasis, QComp.act_bind, QuantumComp₂.primBind_bind, QuantumComp₂.bind_assoc]
  refine PortSupport.primBind _ _ fun _ _ => ?_
  erw [QuantumComp₂.query_bind]
  refine PortSupport.queryBind _ _ _ _ ?_ ?_
  · intro f hf
    exact Finset.mem_union_left _ (by simp [hf])
  · intro r hr
    obtain ⟨sig, he⟩ := hr
    refine PortSupport.primBind _ _ fun out hnonzero => ?_
    by_cases hout : out = r.2
    · rw [hout, ← he]
      exact covered_mono (hs sig) Finset.subset_union_right
    · exact (hnonzero (measure_zero msg W r out hout)).elim

private theorem coverRead {B : ℕ} {β : Type} {W D : QReg} (a : QuantumGame.Address B)
    (k : FIPS205.Answer → QComp (Spec B) W D β) (hk : ∀ y, HasCover (k y)) :
    HasCover ((QComp.callBasis (spec := Spec B) (.inl ()) W (a, 0)
      (fun out _ => answerBits.symm out.2)).bind k) := by
  obtain ⟨S, hs⟩ := commonCover k hk
  refine ⟨S, ?_⟩
  simp only [QComp.callBasis, QComp.act_bind, QuantumComp₂.primBind_bind, QuantumComp₂.bind_assoc]
  refine .primBind _ _ fun _ _ => ?_
  erw [QuantumComp₂.query_bind]
  refine .queryBind _ _ _ _ trivial fun _ _ => ?_
  exact .primBind _ _ fun y _ => hs y

private theorem coverBlock {B : ℕ} {α β : Type} {E D : QReg}
    (p : OracleComp (Game.World FIPS205.Answer + Game.SigningSpec) α) (fits : Fits B p)
    (log : Game.SigningLog) (k : (α × Game.SigningLog) → QComp (Spec B)
      (QReg.of (Workspace B E)) D β) (hk : ∀ z, HasCover (k z)) :
    HasCover ((block E p fits log).bind k) := by
  induction p using OracleComp.inductionOn generalizing log with
  | pure a =>
    rw [block, OracleComp.construct_pure]
    exact hk _
  | query_bind t cont ih =>
    rcases t with (n | raw) | msg
    · rw [block, OracleComp.construct_query_bind]
      erw [QuantumComp₂.bind_assoc]
      exact coverAct (A := QReg.of (Workspace B E)) (C := QReg.of (Workspace B E))
        _ _ (fun a => ih a _ _)
    · rw [block, OracleComp.construct_query_bind]
      erw [QuantumComp₂.bind_assoc]
      exact coverRead _ _ (fun y => ih y _ _)
    · rw [block, OracleComp.construct_query_bind]
      erw [QuantumComp₂.bind_assoc]
      exact coverSign _ _ (fun y => ih (y.map Signature.toBytes) _ _)

private theorem coverProgramWith {B : ℕ} {E D : QReg} {β : Type}
    (p : Program B E) (log : Game.SigningLog)
    (k : Game.Forgery × Game.SigningLog → QComp (Spec B) (QReg.of (Workspace B E)) D β)
    (hk : ∀ z, HasCover (k z)) : HasCover ((wireProgram p log).bind k) := by
  induction p generalizing log with
  | finish g => exact hk (g, log)
  | block calls fits next ih =>
    rw [wireProgram]
    erw [QuantumComp₂.bind_assoc]
    exact coverBlock calls fits log _ fun z => ih z.1 z.2
  | hash next ih =>
    obtain ⟨S, hs⟩ := ih log
    rw [wireProgram]
    erw [QuantumComp₂.bind_assoc, QuantumComp₂.query_bind]
    refine ⟨S, .queryBind _ _ _ _ trivial (fun _ _ => ?_)⟩
    erw [QuantumComp₂.bind_assoc, QComp.act_bind]
    exact .primBind _ _ fun _ _ => hs
  | act op next ih =>
    rw [wireProgram]
    erw [QuantumComp₂.bind_assoc]
    exact coverAct (A := QReg.of (Workspace B E)) (C := QReg.of (Workspace B E))
      op _ fun b => ih b log

private theorem coverProgram {B : ℕ} {E : QReg} (p : Program B E) (log : Game.SigningLog) :
    HasCover (wireProgram p log) := by
  simpa only [QuantumComp₂.bind_pure] using
    coverProgramWith p log QuantumComp₂.pure (fun z => ⟨∅, .pure _⟩)

variable {B : ℕ} {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core))

/-- One finite set of signing frames covers the compiled adversary at every canonical
public key. -/
theorem exists_frameCover : ∃ S : Finset Bytes, ∀ pk : PublicKey,
    SigningFrameSupport S (wireProgram (a.main (Bridge.pkMap pk)) []) := by
  obtain ⟨S, hs⟩ := commonCover (fun t : Digest × Digest =>
    wireProgram (a.main (Bridge.pkMap ⟨t.1, t.2⟩)) []) (fun _ => coverProgram _ [])
  exact ⟨S, fun pk => hs (pk.seed, pk.root)⟩

/-- A finite set of signing frames covering the compiled adversary at every canonical public key. -/
@[expose]
noncomputable def referenceSigningFrames : Finset Bytes := (exists_frameCover a).choose

/-- A finite raw domain containing the stock and canonical inputs, a PRF encoding of each
covered signing frame, and all digest addresses of those frames. -/
noncomputable def signingFrameDomain : Finset Bytes :=
  canonicalDomain ∪ analysisDomain FIPS205.scheme a ∪
    ((referenceSigningFrames a).image (Hashing.randomizerInput 0 0) ∪
      ((referenceSigningFrames a) ×ˢ (Finset.univ : Finset (Digest × Digest × Digest))).image
        (fun ⟨frame, nonce, seed, root⟩ => Hashing.messageInput nonce ⟨seed, root⟩ frame))

/-- Every covered frame directly indexes the independent suffix tape. -/
theorem mem_suffixDomain_of_mem_referenceSigningFrames {frame : Bytes}
    (hf : frame ∈ referenceSigningFrames a) : frame ∈ suffixDomain (signingFrameDomain a) := by
  have h : Hashing.randomizerInput 0 0 frame ∈ signingFrameDomain a := by
    unfold signingFrameDomain
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    exact Finset.mem_image_of_mem _ hf
  simpa only [suffixDomain, prfSuffix_randomizerInput] using Finset.mem_image_of_mem prfSuffix h

/-- The signer's raw digest address is in the finite base domain for every nonce and key. -/
theorem messageInput_mem_of_mem_referenceSigningFrames {frame : Bytes}
    (hf : frame ∈ referenceSigningFrames a) (nonce : Digest) (pk : PublicKey) :
    Hashing.messageInput nonce pk frame ∈ signingFrameDomain a := by
  unfold signingFrameDomain
  apply Finset.mem_union_right
  apply Finset.mem_union_right
  rw [Finset.mem_image]
  refine ⟨(frame, nonce, pk.seed, pk.root), ?_, rfl⟩
  simpa only [Finset.mem_product, Finset.mem_univ, and_true] using hf

end SLHDSA.SHAKE128s.CanonicalOverlay
