/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.SigningFrameDomain
public import HashSig.SLHDSA.SHAKE128s.Quantum.Structural.TargetSearch
public import VCVio.Quantum.Comp.HistoryInvariant
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.SigningFrameDomain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Structural.ForgeryEvents

/-!
# Finite raw domains for reference forgeries

The actual independent-memo reference run has a finite set of terminal frames. Its
support certificate follows nonzero local outcomes and admits every encoded
signing reply. A marker at each terminal leaf records its frame in the support
proof for the original program.

The resulting raw domain contains direct coherent inputs, honest signing inputs and
every valid terminal digest address.
-/

public section

open Quantum IPFunctor OracleComp OracleSpec
open scoped ENNReal

namespace Quantum.QuantumComp
variable {L : LocalSig} {spec : QuantumOracleSpec}
  {H : Type} (localOK : ∀ {A : QReg} (o : L.Op A), L.Outcome o → Prop)
  (replyOK : ∀ i, spec.Result i → Prop) (allowed : spec.Port → Prop)

private theorem portSupportCheck_bind₂_historyValid (qh : ∀ i, spec.Result i → H → H)
    {A B C : QReg} {α β : Type} (x : QuantumComp₂ L spec A B α) :
    ∀ (k : α → QuantumComp₂ L spec B C β) h,
    PortSupportCheck localOK replyOK allowed (x.bind k) →
      HistoryValid (fun _ _ h => h) qh (fun o b _ => localOK o b) (fun i r _ => replyOK i r)
        (fun _ _ y => PortSupportCheck localOK replyOK allowed (k y.2)) x h := by
  intro k h cert
  let liftK (R : QReg) (y : QuantumComp₂.Leaf B α R) :
      QuantumComp L spec (QuantumComp₂.Leaf C β) R := y.casesOn (fun eq a => eq ▸ k a)
  have hx := historyValid_of_portSupportCheck_bind localOK replyOK (fun _ _ h => h) qh allowed
    x liftK h cert
  exact historyValid_mono _ _ _ _ _ _ (fun g R y hy => by
    obtain ⟨rfl, a⟩ := y
    exact hy) x h hx

end Quantum.QuantumComp

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame QuantumComp RandomizerGate

private noncomputable def forgeryMarker {B : ℕ} {E : QReg} (g : Game.Forgery × Game.SigningLog) :
    QComp (Spec B) (QReg.of (Workspace B E)) (QReg.of (Workspace B E)) Unit := by
  classical
  let e : Workspace B E ≃ Unit × Workspace B E :=
    ⟨fun x => ((), x), Prod.snd, fun _ => rfl, fun ⟨u, _⟩ => by cases u; rfl⟩
  exact QuantumComp₂.bind (QuantumComp₂.query (L := LocalSig.instruments)
    (spec := referenceSpec (QuantumGame.Address B)) (.inr g.1.message)
    (QReg.of (Workspace B E)) e) (fun _ => QComp.act (SubInstrument.relabel e.symm))

private theorem cover_forgeryMarker {B : ℕ} {E : QReg} (g : Game.Forgery × Game.SigningLog) :
    HasCover (forgeryMarker (B := B) (E := E) g) := by
  classical
  unfold forgeryMarker
  erw [QuantumComp₂.query_bind]
  refine ⟨g.1.message.frame.toList.toFinset, .queryBind _ _ _ _ ?_ (fun _ _ => ?_)⟩
  · intro f hf; simp [hf]
  · exact .primBind _ _ fun _ _ => .pure _

private theorem exists_forgeryFrameCover {B : ℕ} {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) :
    ∃ S : Finset Bytes, ∀ pk : PublicKey,
      Covered S ((wireProgram (a.main (Bridge.pkMap pk)) []).bind forgeryMarker) := by
  obtain ⟨S, hs⟩ := commonCover (fun t : Digest × Digest =>
    (wireProgram (a.main (Bridge.pkMap ⟨t.1, t.2⟩)) []).bind forgeryMarker)
    (fun _ => coverProgramWith _ [] forgeryMarker cover_forgeryMarker)
  exact ⟨S, fun pk => hs (pk.seed, pk.root)⟩

/-- A finite set containing the valid frames of every active terminal reference forgery,
uniformly over its public key, base table and independent memo. -/
noncomputable def referenceForgeryFrames {B : ℕ} {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) : Finset Bytes :=
  (exists_forgeryFrameCover a).choose

/-- Along every reference wire run with nonzero local outcomes and encoded signing replies,
each terminal forgery frame lies in `referenceForgeryFrames`. -/
theorem forgery_frames_valid {B : ℕ} {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (pk : PublicKey) (ledger : List HashOutput) :
    HistoryValid (fun _ _ h => h) (referenceLedger (QuantumGame.Address B))
      (fun o b _ => (LocalSig.Interp.instruments o).branch b ≠ 0)
      (fun i r _ => replyAllowed i r)
      (fun _ _ g => ∀ frame,
        g.2.1.message.frame = some frame → frame ∈ referenceForgeryFrames a)
      (wireProgram (a.main (Bridge.pkMap pk)) []) ledger := by
  have hc := ((exists_forgeryFrameCover a).choose_spec pk).portSupportCheck
  have hv := portSupportCheck_bind₂_historyValid
    (fun o b => (LocalSig.Interp.instruments o).branch b ≠ 0) replyAllowed
    (frameAllowed (referenceForgeryFrames a)) (referenceLedger (QuantumGame.Address B))
    (wireProgram (a.main (Bridge.pkMap pk)) []) forgeryMarker ledger hc
  apply historyValid_mono _ _ _ _ _ _ _ _ _ hv
  intro h C g hg
  change frameAllowed (referenceForgeryFrames a) (.inr g.2.1.message) ∧ _ at hg
  exact hg.1

variable {B : ℕ} {E : QReg}

open Classical in
/-- A raw domain containing the signing domain and every randomizer and public-key encoding
of each reachable terminal forgery frame. -/
noncomputable def forgeryFrameDomain
    (a : Adversary B E (PublicKeyCore FIPS205.core)) : Finset Bytes :=
  signingFrameDomain a ∪
    ((referenceForgeryFrames a) ×ˢ (Finset.univ : Finset (Digest × Digest × Digest))).image
      (fun ⟨frame, nonce, seed, root⟩ => Hashing.messageInput nonce ⟨seed, root⟩ frame)

/-- Every randomizer at a covered terminal frame has a raw address in the forgery domain. -/
theorem messageInput_mem_forgeryFrameDomain {a : Adversary B E (PublicKeyCore FIPS205.core)}
    {frame : Bytes} (hf : frame ∈ referenceForgeryFrames a) (nonce : Digest) (pk : PublicKey) :
    Hashing.messageInput nonce pk frame ∈ forgeryFrameDomain a := by
  classical
  apply Finset.mem_union_right
  rw [Finset.mem_image]
  refine ⟨(frame, nonce, pk.seed, pk.root), ?_, rfl⟩
  simpa only [Finset.mem_product, Finset.mem_univ, and_true] using hf

/-- The forgery domain retains every covered signing input. -/
theorem signingFrameDomain_subset_forgeryFrameDomain
    (a : Adversary B E (PublicKeyCore FIPS205.core)) :
    signingFrameDomain a ⊆ forgeryFrameDomain a := Finset.subset_union_left

/-- The forgery domain retains every canonical graph input. -/
theorem canonicalDomain_subset_forgeryFrameDomain (a : Adversary B E (PublicKeyCore FIPS205.core)) :
    canonicalDomain ⊆ forgeryFrameDomain a :=
  (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left

/-- The forgery domain retains the complete source-game analysis domain. -/
theorem analysisDomain_subset_forgeryFrameDomain (a : Adversary B E (PublicKeyCore FIPS205.core)) :
    analysisDomain FIPS205.scheme a ⊆ forgeryFrameDomain a :=
  (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left

/-- Every basis address of a direct coherent query belongs to the forgery domain. -/
theorem Address.mem_forgeryFrameDomain (a : Adversary B E (PublicKeyCore FIPS205.core))
    (x : QuantumGame.Address B) : x.bytes ∈ forgeryFrameDomain a :=
  analysisDomain_subset_forgeryFrameDomain a (Address.mem_analysisDomain FIPS205.scheme a x)

/-- Every covered signing frame and randomizer has its digest address in the forgery domain. -/
theorem messageInput_mem_forgeryFrameDomain_of_signingFrame
    (a : Adversary B E (PublicKeyCore FIPS205.core))
    {frame : Bytes} (hf : frame ∈ referenceSigningFrames a) (nonce : Digest) (pk : PublicKey) :
    Hashing.messageInput nonce pk frame ∈ forgeryFrameDomain a :=
  Finset.mem_union_left _ (messageInput_mem_of_mem_referenceSigningFrames a hf nonce pk)

/-- Stock strong-forgery advantage with its fresh covered-digest residual on a finite
uniform raw domain containing every active terminal digest address. -/
theorem advantage_le_forgeryFrameFreshDigestMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (q s : ℕ)
    (cap : ∀ pk, (a.main pk).Within q s) :
    advantage a ≤
      ((meanPrefixSeparatedFreshCoveredDigestMass a (forgeryFrameDomain a) +
          (((Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
            2 * (q : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) +
          (Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128 + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
        2 * (q : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) :=
  advantage_le_freshCoveredDigestMass a _ (canonicalDomain_subset_forgeryFrameDomain a)
    (analysisDomain_subset_forgeryFrameDomain a) q s cap

end SLHDSA.SHAKE128s.CanonicalOverlay
