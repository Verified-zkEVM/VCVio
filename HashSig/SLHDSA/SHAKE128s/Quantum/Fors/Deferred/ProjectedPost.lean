/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Projected
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.SigningKraus
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.History
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunBudget
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.MessageEligible
public import VCVio.Quantum.Oracle.Compressed.ProjectedCall

/-!
# One call of the projected reference

`projectedPost` is the joint state after one call of the projected reference
(`projectedSteps`) on its actual reply: the state on which `deferredProjectedRun` continues
(`matrix_projectedPost`). This file collects what one call does to the quantities of the FORS
budget.

* A signing call is the compiled signing port over the compressed oracle at the installed nonces
  (`projectedPost_inr_eq_deferredPortPost`), so the signing comparisons of the deferred memo run
  apply to it unchanged.
* No call raises the trace (`ofReal_trace_projectedPost_le`).
* On a publicly separated setup a direct call raises the root of the message-digest eligible
  `κ`-score by the root of `6 (1 + κ)` times the ledger mean times the weight of its input on the
  eligible rows (`rpow_inv_two_kappaDatabaseScorePotential_projectedPost_inl_le`), raises the
  occupancy of a mask of message cells by at most its trace
  (`occupancyPotential_projectedPost_inl_le`), and keeps the recorded signing history
  (`RecordedSigningHistory.projectedPost_inl`): the good projector has no target at a message
  cell, and the rest of the call is a program on the compressed oracle.
* The unsigned signing families are message cells (`SigningScope.unsigned_subset_messageCells`).
-/

public section

open Quantum Matrix QuantumRuntime
open SLHDSA.SHAKE128s.AdaptiveFors SLHDSA.SHAKE128s.ForsCoverage
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace SLHDSA.SHAKE128s.CanonicalOverlay

/-- The unsigned signing families of a scope are message cells. -/
theorem SigningScope.unsigned_subset_messageCells {D : Finset Bytes} {pk : PublicKey}
    {S : Finset Bytes} (scope : SigningScope D pk S) (c : NonceCache) :
    scope.unsigned c ⊆ messageCells D pk := by
  intro x hx
  rw [SigningScope.unsigned_eq, mem_unsignedFrameCells] at hx
  obtain ⟨r, f, -, rfl⟩ := hx
  exact mem_messageCells.mpr ⟨r, f.val, scope.coe_address (r, f)⟩

variable (D : Finset Bytes) {X : Type} [Fintype X] [DecidableEq X] (address : X → D)

/-- The joint state after one call of the projected reference, on its actual reply `r`. -/
noncomputable def projectedPost (setup : Setup) (memo : Bytes → Digest)
    (served : List HashOutput) {A : QReg} (i : (referenceSpec X).Port) (W : QReg)
    (e : A ≃ (referenceSpec X).In i × W) (ρ : SubState (A × Database D DigestBits))
    (r : (referenceSpec X).Result i) :
    SubState (QReg.of ((referenceSpec X).Out i × W) × Database D DigestBits) :=
  ((QuantumRuntime.mk (QReg.of (Database D DigestBits)) (SubState.basis Database.empty)
    (projectedSteps D address setup memo served)).queryStep i W e).post ρ r

/-- The matrix of the post-state is the branch of the call on which `deferredProjectedRun`
continues. -/
@[simp]
theorem matrix_projectedPost (setup : Setup) (memo : Bytes → Digest)
    (served : List HashOutput) {A : QReg} (i : (referenceSpec X).Port) (W : QReg)
    (e : A ≃ (referenceSpec X).In i × W) (ρ : SubState (A × Database D DigestBits))
    (r : (referenceSpec X).Result i) :
    (projectedPost D address setup memo served i W e ρ r).matrix =
      ((QuantumRuntime.mk (QReg.of (Database D DigestBits)) (SubState.basis Database.empty)
        (projectedSteps D address setup memo served)).queryStep i W e).branch r ρ.matrix := by
  rw [projectedPost, DSubInstrument.matrix_post]

/-- No call of the projected reference raises the trace. -/
theorem ofReal_trace_projectedPost_le (setup : Setup) (memo : Bytes → Digest)
    (served : List HashOutput) {A : QReg} (i : (referenceSpec X).Port) (W : QReg)
    (e : A ≃ (referenceSpec X).In i × W) (ρ : SubState (A × Database D DigestBits))
    (r : (referenceSpec X).Result i) :
    ENNReal.ofReal (projectedPost D address setup memo served i W e ρ r).matrix.trace.re ≤
      ENNReal.ofReal ρ.matrix.trace.re := by
  rw [matrix_projectedPost]
  exact ENNReal.ofReal_le_ofReal (DSubInstrument.trace_re_branch_apply_le _ r ρ.posSemidef)

/-! ## Direct calls -/

/-- A potential after a direct call of the projected reference is the potential of the direct
Kraus operator applied to the input of the call. -/
theorem potential_projectedPost_inl {Z : Type} [Fintype Z]
    (K : Matrix Z (Database D DigestBits) ℂ) (setup : Setup) (memo : Bytes → Digest)
    (served : List HashOutput) {A : QReg} (W : QReg)
    (e : A ≃ (referenceSpec X).In (.inl ()) × W) (ρ : SubState (A × Database D DigestBits)) :
    potential K (projectedPost D address setup memo served (.inl ()) W e ρ ()).matrix =
      potential K (MatrixMap.conj (projectedDirectKraus D address setup served)
        (callInput e (Database D DigestBits) ρ.matrix)) := by
  have call := potential_queryStep (QuantumRuntime.mk (QReg.of (Database D DigestBits))
    (SubState.basis Database.empty) (projectedSteps D address setup memo served)) K (.inl ()) W
    e () ρ.matrix
  have kraus := projectedSteps_kraus D address setup memo served (.inl ()) ()
  refine call.trans ?_
  dsimp only
  rw [kraus]
  rfl

/-- On a publicly separated setup, a direct call of the projected reference raises the root of
the message-digest eligible `κ`-score potential by at most the root of `6 (1 + κ)` times the
ledger mean times the weight of its input on the rows whose base address is message-digest
eligible. -/
theorem rpow_inv_two_kappaDatabaseScorePotential_projectedPost_inl_le {κ : ℝ}
    (hκ : κ ∈ Set.Icc 0 1) (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (served : List HashOutput) (c : NonceCache)
    (parse : DigestBits → View) (τ : ℝ) (n : ℕ) (d : Disclosures) {A : QReg} (W : QReg)
    (e : A ≃ (referenceSpec X).In (.inl ()) × W) (ρ : SubState (A × Database D DigestBits)) :
    let score := kappaDatabaseScoreFactor κ parse τ n d (messageEligible D setup.pk c)
    (potential score (projectedPost D address setup memo served (.inl ()) W e ρ ()).matrix) ^
        (2⁻¹ : ℝ) ≤
      (potential score ρ.matrix) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * meanCandidatePotential parse n d) *
          rowWeight (fun q : X × DigestBits => address q.1 ∈ messageEligible D setup.pk c)
            (callInput e (Database D DigestBits) ρ.matrix)) ^ (2⁻¹ : ℝ) := by
  intro score
  have h := rpow_inv_two_kappaDatabaseScorePotential_projectedDirectKraus_le D address hκ setup
    separated served c parse τ n d (posSemidef_callInput e ρ.posSemidef)
  dsimp only at h
  rw [← potential_callInput score e ρ.matrix]
  exact (ENNReal.rpow_le_rpow (potential_projectedPost_inl D address score setup memo served W e
    ρ).le (by norm_num)).trans h

/-- On a publicly separated setup, a direct call of the projected reference raises the occupancy
of a mask of message cells by at most the trace of its input. -/
theorem occupancyPotential_projectedPost_inl_le (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (served : List HashOutput) (mask : Finset D)
    (hmask : mask ⊆ messageCells D setup.pk) {A : QReg} (W : QReg)
    (e : A ≃ (referenceSpec X).In (.inl ()) × W) (ρ : SubState (A × Database D DigestBits)) :
    potential (occupancyFactor (Y := DigestBits) mask)
        (projectedPost D address setup memo served (.inl ()) W e ρ ()).matrix ≤
      potential (occupancyFactor (Y := DigestBits) mask) ρ.matrix +
        ENNReal.ofReal ρ.matrix.trace.re := by
  have hσ := posSemidef_callInput e (D := Database D DigestBits) ρ.posSemidef
  have h := potential_occupancyFactor_projectedDirectKraus_le_of_targets D address setup served
    mask (fun x hx => projectedTargets_eq_none_of_mem_messageCells setup separated served
      (hmask hx)) hσ
  have input : potential (occupancyFactor (Y := DigestBits) mask)
        (callInput e (Database D DigestBits) ρ.matrix) +
      ENNReal.ofReal (callInput e (Database D DigestBits) ρ.matrix).trace.re =
      potential (occupancyFactor (Y := DigestBits) mask) ρ.matrix +
        ENNReal.ofReal ρ.matrix.trace.re := by
    rw [potential_callInput, trace_callInput]
  exact (potential_projectedPost_inl D address _ setup memo served W e ρ).trans_le
    ((h.trans (add_le_add le_rfl (rowWeight_le_trace _ hσ))).trans_eq input)

/-- The direct step of the projected reference applies the good projector of the targets and
then makes the open-overlay call to the compressed oracle. -/
theorem branch_projectedSteps_inl (setup : Setup) (memo : Bytes → Digest)
    (served : List HashOutput) :
    (projectedSteps D address setup memo served (.inl ())).branch () =
      ((compressedRuntime D DigestBits).run₂ .instruments
          (AdditiveOracle.overlayCall address (openTableBits D address setup served))).branch () ∘ₗ
        MatrixMap.conj ((1 : Matrix (X × DigestBits) (X × DigestBits) ℂ) ⊗ₖ
          goodProjector (projectedTargets D setup served)) := by
  refine (projectedSteps_kraus D address setup memo served (.inl ()) ()).trans ?_
  rw [AdditiveOracle.branch_run₂_overlayCall_compressedRuntime, ← MatrixMap.conj_mul]
  rfl

/-- On a publicly separated setup, a direct call of the projected reference keeps the recorded
signing history: the good projector commutes with every `|φ₀⟩` projector and has no target at a
recorded message-digest address, and the overlaid call is a program on the compressed oracle. -/
theorem RecordedSigningHistory.projectedPost_inl {setup : Setup}
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {memo : Bytes → Digest} {served : List HashOutput} {records : SigningRecords}
    {c : NonceCache} {h : List HashOutput} {A W : QReg}
    {e : A ≃ (referenceSpec X).In (.inl ()) × W} {ρ : SubState (A × Database D DigestBits)}
    (history : RecordedSigningHistory D setup records c h ρ.matrix) :
    RecordedSigningHistory D setup records c h
      (projectedPost D address setup memo served (.inl ()) W e ρ ()).matrix := by
  have step := branch_projectedSteps_inl D address setup memo served
  have total := CompressedTotalTable.queryStep_conj (spec := referenceSpec X)
    (SubState.basis Database.empty) (projectedSteps D address setup memo served) (Sum.inl ()) ()
    _ () _ (commute_goodProjector_uniformAt _) step W e history.total
  refine ⟨total, history.nonce_eq, history.ledger_mem_iff, fun f nonce word known => ?_⟩
  obtain ⟨inside, answer⟩ := history.recorded f nonce word known
  exact ⟨inside, CompressedRecordedAnswer.queryStep_conj_goodProjector (spec := referenceSpec X)
    (SubState.basis Database.empty) (projectedSteps D address setup memo served) (Sum.inl ()) ()
    _ () _ (projectedTargets_messageInput D setup separated served _ nonce f rfl) step W e answer⟩

/-! ## Signing calls -/

/-- **A signing call is the compiled signing port.** At the installed nonces of a cache, a
signing call of the projected reference has the post-state of the compiled signing port over the
compressed oracle, so the signing comparisons of the deferred memo run apply to it. -/
theorem projectedPost_inr_eq_deferredPortPost {B : ℕ}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (addr : QuantumGame.Address B → D)
    (setup : Setup) (c : NonceCache) (served : List HashOutput) {A : QReg} (m : Message)
    (W : QReg) (e : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inr m) × W)
    (ρ : SubState (A × Database D DigestBits)) (z : SigningResult) :
    projectedPost D addr setup c.installed served (.inr m) W e ρ z =
      deferredPortPost inside setup (.inr m) W e c served ρ z := by
  have port := run₂_coveragePort_inr_compressedRuntime_of_eq D inside setup c.installed m W e
    served (SubState.basis Database.empty) (projectedSteps D addr setup c.installed served)
    (projectedSteps_inr D addr setup c.installed served m)
  unfold projectedPost
  exact (congrArg (fun p => DSubInstrument.post p ρ z) port).symm.trans
    (deferredPortPost_eq inside setup (Sum.inr m) W e c served ρ z).symm

end SLHDSA.SHAKE128s.CanonicalOverlay
