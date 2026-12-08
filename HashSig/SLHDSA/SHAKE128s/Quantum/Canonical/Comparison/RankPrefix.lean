/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
public import VCVio.Quantum.Comp.RankPrefix
public import HashSig.SLHDSA.SHAKE128s.Quantum.Digests.ForsCoverage
import VCVio.Quantum.Comp.Simulation

/-!
# Redraw invariance at direct calls of the canonical reference

The direct port reads the open graph overlay with the full SHAKE response. Each signing
port draws a memoized digest and returns its assembled signature. The history records
the served digests, which determine which coordinates the oracle can read.
-/

public section

open Quantum
open scoped BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open CanonicalGraph

/-- The digest draw and returned bytes of an honest signing request. -/
abbrev SigningResult := Option (Digest × HashOutput) × Option Bytes

variable (X : Type) [Fintype X] [DecidableEq X]

/-- One selected direct port and one classical signing port per request. -/
abbrev referenceSpec : QuantumOracleSpec where
  Port := Unit ⊕ Message
  In := Sum.elim (fun _ => QReg.of (X × ForsCoverage.DigestBits)) (fun _ => QReg.of Unit)
  Out := Sum.elim (fun _ => QReg.of (X × ForsCoverage.DigestBits)) (fun _ => QReg.of Unit)
  Result := Sum.elim (fun _ => Unit) (fun _ => SigningResult)

/-- Direct calls spend a rank. Honest signing calls leave that rank unchanged. -/
def referenceDirect : (referenceSpec X).Port → Bool :=
  Sum.elim (fun _ => true) (fun _ => false)

/-- At a signing response the ledger extends by its optional digest draw. -/
def referenceLedger : (port : (referenceSpec X).Port) →
    (referenceSpec X).Result port → List HashOutput → List HashOutput
  | .inl _, _, served => served
  | .inr _, result, served => serveSigningDigest served result.1

/-- A direct call spends a rank. -/
@[simp]
theorem referenceDirect_inl (u : Unit) : referenceDirect X (.inl u) = true := by
  simp only [referenceDirect, Sum.elim_inl]

/-- A signing call leaves the rank unchanged. -/
@[simp]
theorem referenceDirect_inr (request : Message) : referenceDirect X (.inr request) = false := by
  simp only [referenceDirect, Sum.elim_inr]

/-- The direct calls are exactly the calls at the direct port. -/
theorem referenceDirect_eq_true_iff (i : (referenceSpec X).Port) :
    referenceDirect X i = true ↔ i = .inl () := by
  cases i with
  | inl u => simp [referenceDirect]
  | inr request => simp [referenceDirect]

/-- A direct call leaves the ledger unchanged. -/
@[simp]
theorem referenceLedger_inl (u : Unit) (result : (referenceSpec X).Result (.inl u))
    (served : List HashOutput) : referenceLedger X (.inl u) result served = served := by
  simp only [referenceLedger]

/-- A signing call extends the ledger by its digest draw. -/
@[simp]
theorem referenceLedger_inr (request : Message) (result : (referenceSpec X).Result (.inr request))
    (served : List HashOutput) :
    referenceLedger X (.inr request) result served = serveSigningDigest served result.1 := by
  simp only [referenceLedger]

/-- A coordinate available before a response stays available after the ledger update. -/
theorem referenceLedger_available (setup : Setup) (i : Node)
    (port : (referenceSpec X).Port) (result : (referenceSpec X).Result port)
    (served : List HashOutput) (h : available setup served i) :
    available setup (referenceLedger X port result served) i := by
  cases port with
  | inl u => exact h
  | inr msg =>
    refine CanonicalAvailability.available_mono setup.table.1 ?_ i h
    change ∀ d ∈ served, d ∈ serveSigningDigest served result.1
    cases result.1 <;> intro d hd <;> simp [serveSigningDigest, hd]

variable {X} (address : X → Bytes) (base : Bytes → HashOutput) (memo : Bytes → Digest)

/-- Read one raw table on the direct port and return deterministic signing responses. -/
noncomputable abbrev tableRuntime (table : Bytes → HashOutput)
    (sign : Message → SigningResult) : QuantumRuntime (referenceSpec X) where
  D := QReg.of Unit
  init := SubState.basis ()
  step
    | .inl _ => (oracleQuery (fun x => ForsCoverage.bitsEquiv (table (address x)))).frame Unit
    | .inr request => SubInstrument.pure (sign request)

/-- Read the open table coherently and assemble ordinary signatures from the canonical graph. -/
noncomputable abbrev referenceRuntime (setup : Setup) (served : List HashOutput) :
    QuantumRuntime (referenceSpec X) :=
  tableRuntime address (reference setup served base) fun request =>
    let draw := drawSigningDigest (reference setup served base) setup.pk memo request
    (draw, assembleSignature setup draw)

private theorem referenceRuntime_step_branch_redraw (setup : Setup) (served : List HashOutput)
    (i : Node) (v : Digest) (port : (referenceSpec X).Port)
    (r : (referenceSpec X).Result port)
    (hr : ¬ available setup (referenceLedger X port r served) i) :
    ((referenceRuntime address base memo (redraw setup i v) served).step port).branch r =
      ((referenceRuntime address base memo setup served).step port).branch r := by
  have hi : ¬ available setup served i :=
    fun ha => hr (referenceLedger_available X setup i port r served ha)
  have htable := reference_redraw setup served base i v hi
  cases port with
  | inl u =>
    simp only [referenceRuntime, htable]
  | inr request =>
    change SigningResult at r
    have hpk := pk_redraw setup served i v hi
    simp only [referenceRuntime, htable, hpk]
    let draw := drawSigningDigest (reference setup served base) setup.pk memo request
    change (SubInstrument.pure (draw, assembleSignature (redraw setup i v) draw)).branch r =
      (SubInstrument.pure (draw, assembleSignature setup draw)).branch r
    by_cases hd : r.1 = draw
    · change ¬ available setup (serveSigningDigest served r.1) i at hr
      rw [hd] at hr
      rw [assembleSignature_redraw setup served i v draw hr]
    · have hleft : r ≠ (draw, assembleSignature (redraw setup i v) draw) :=
        fun he => hd (congrArg Prod.fst he)
      have hright : r ≠ (draw, assembleSignature setup draw) :=
        fun he => hd (congrArg Prod.fst he)
      simp only [SubInstrument.branch_pure_of_ne hleft, SubInstrument.branch_pure_of_ne hright]

open QuantumComp in
/-- The exact incoming-state instrument for the direct call of the given rank. -/
noncomputable def referencePrefix {L : LocalSig} (I : L.Interp)
    {Z : QReg → Type} {A : QReg} (setup : Setup)
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (rank : ℕ) :
    ArrivalInstrument (spec := referenceSpec X) (H := List HashOutput) A (QReg.of Unit) :=
  rankPrefix _ (referenceDirect X) (fun _ _ h => h) (referenceLedger X)
    (fun o _ => (I o).frame Unit)
    (fun k E e h => (referenceRuntime address base memo setup h).queryStep k E e) x served rank

open QuantumComp in
/-- At a direct-call arrival whose ledger leaves a coordinate unavailable, redrawing it
preserves the complete incoming substate of the canonical reference program. -/
theorem referencePrefix_branch_redraw {L : LocalSig} (I : L.Interp)
    {Z : QReg → Type} {A : QReg} (setup : Setup)
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (served : List HashOutput) (rank : ℕ) (a : QueryArrival (referenceSpec X) (List HashOutput))
    (i : Node) (v : Digest) (hi : ¬ available setup a.history i) :
    (referencePrefix address base memo I (redraw setup i v) (x (redraw setup i v).pk)
      served rank).branch a =
    (referencePrefix address base memo I setup (x setup.pk) served rank).branch a := by
  rw [pk_redraw setup a.history i v hi]
  unfold referencePrefix
  refine rankPrefix_branch_eq_of_hidden _ _ _ _ _ _ _ _
    (fun h => ¬ available setup h i) (fun _ _ _ h => h)
    (fun k r h hj ha => hj (referenceLedger_available X setup i k r h ha))
    (fun _ _ _ _ => rfl) ?_ _ _ _ _ hi
  intro B k E e r h hr
  apply LinearMap.ext
  intro M
  rw [QuantumRuntime.queryStep_branch_apply, QuantumRuntime.queryStep_branch_apply,
    DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply]
  rw [referenceRuntime_step_branch_redraw address base memo setup h i v k r hr]

open Classical QuantumComp in
/-- Over uniformly sampled graph cells, each fixed family of arrivals of a setup-indexed arrival
instrument can be charged by the inverse digest cardinality, provided redrawing a coordinate
left unavailable by an arrival's ledger preserves that arrival's branch. The query weight can read
the whole arrival substate, including its unnormalized mass, through a nonnegative observation
fixed in advance. -/
theorem expect_prefix_unopenedMatch_le_of_redraw {A D : QReg} {H : Type*} [Fintype H]
    (prf publicSeed : Digest) (padding : Padding)
    (run : Setup → ArrivalInstrument (spec := referenceSpec X) (H := List HashOutput) A D)
    (run_redraw : ∀ setup a i v, ¬ available setup a.history i →
      (run (redraw setup i v)).branch a = (run setup).branch a)
    (arrival : H → QueryArrival (referenceSpec X) (List HashOutput))
    (initial : SubState (A × D))
    (weight : (h : H) → SubState ((arrival h).input × D) → X → ℝ)
    (nonneg : ∀ h state point, 0 ≤ weight h state point) :
    let setup : Cells → Setup := fun s => ⟨prf, publicSeed, (s, padding)⟩
    let mass := fun (s : Cells) (h : H) => weight h ((run (setup s)).post initial (arrival h))
    (𝔼 s : Cells, ∑ h, ∑ point,
      if HiddenRelease.UnopenedMatch (opened (setup s) (arrival h).history) s
          (locateGuess publicSeed (address point)) then mass s h point else 0) ≤
      (𝔼 s : Cells, ∑ h, ∑ point, mass s h point) / Fintype.card Digest := by
  intro setup mass
  apply HiddenRelease.expect_unopenedMatch_le_of_mask _ _ _ (fun _ h point => nonneg h _ point)
  · intro s h i v
    rw [show setup (Function.update s i v) = redraw (setup s) i v from
      (redraw_mk prf publicSeed s padding i v).symm]
    exact opened_redraw_self (setup s) (arrival h).history i v
  · intro s h i v hi
    have hi' : ¬ available (setup s) (arrival h).history i :=
      fun havailable => hi ((mem_opened ..).2 havailable)
    have hstate : (run (setup (Function.update s i v))).post initial (arrival h) =
        (run (setup s)).post initial (arrival h) := by
      apply SubState.ext
      rw [DSubInstrument.matrix_post, DSubInstrument.matrix_post,
        show setup (Function.update s i v) = redraw (setup s) i v from
          (redraw_mk prf publicSeed s padding i v).symm, run_redraw _ _ i v hi']
    exact congrArg (weight h) hstate

open Classical in
/-- Over uniformly sampled graph cells, each fixed family of arrivals can be charged by
the inverse digest cardinality. The query weight can read the whole arrival substate,
including its unnormalized mass, through a nonnegative observation fixed in advance. -/
theorem expect_referencePrefix_unopenedMatch_le {L : LocalSig} (I : L.Interp)
    {Z : QReg → Type} {A : QReg} {H : Type*} [Fintype H]
    (prf publicSeed : Digest) (padding : Padding)
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (served : List HashOutput) (rank : ℕ)
    (arrival : H → QueryArrival (referenceSpec X) (List HashOutput))
    (initial : SubState (A × Unit))
    (weight : (h : H) → SubState ((arrival h).input × Unit) → X → ℝ)
    (nonneg : ∀ h state point, 0 ≤ weight h state point) :
    let setup : Cells → Setup := fun s => ⟨prf, publicSeed, (s, padding)⟩
    let mass := fun (s : Cells) (h : H) =>
      weight h ((referencePrefix address base memo I (setup s) (x (setup s).pk) served rank).post
        initial (arrival h))
    (𝔼 s : Cells, ∑ h, ∑ point,
      if HiddenRelease.UnopenedMatch (opened (setup s) (arrival h).history) s
          (locateGuess publicSeed (address point)) then mass s h point else 0) ≤
      (𝔼 s : Cells, ∑ h, ∑ point, mass s h point) / Fintype.card Digest :=
  expect_prefix_unopenedMatch_le_of_redraw address prf publicSeed padding
    (fun setup => referencePrefix address base memo I setup (x setup.pk) served rank)
    (fun setup a i v hi => referencePrefix_branch_redraw address base memo I setup x served rank
      a i v hi) arrival initial weight nonneg

end SLHDSA.SHAKE128s.CanonicalOverlay
