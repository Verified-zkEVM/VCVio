/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsOverlay
public import VCVio.Quantum.Oracle.Compressed.BatchRecorded

/-!
# Signing records under the public parallel overlay

The good projector leaves every recorded message address untargeted at a
separated key. The shared batch preserves each recorded answer even when
its address occurs in the overlay multiple times.
-/

public section

open Quantum
namespace SLHDSA.SHAKE128s.CanonicalOverlay
open AdditiveOracle.Parallel ForsCoverage

variable {B : ℕ} {D : Finset Bytes} {setup : Setup} {records : SigningRecords}
  {c : NonceCache} {h : List HashOutput}

local notation "DB" => Database D DigestBits
local notation "X" => QuantumGame.Address B
local notation "lanes" k => (Fin k → X × DigestBits)
local notation "raw" k => (Fin k → D × DigestBits)

/-- Local measurements preserve the records on every outcome, including zero branches. -/
theorem RecordedSigningHistory.instrument {A : QReg} {ρ : SubState (A × DB)}
    (history : RecordedSigningHistory D setup records c h ρ.matrix)
    (o : LocalSig.instruments.{0}.Op A) (z : LocalSig.instruments.Outcome o) :
    RecordedSigningHistory D setup records c h
      (((LocalSig.Interp.instruments o).frame DB).post ρ z).matrix := by
  let op := LocalSig.Interp.instruments o
  let step : SubInstrument A (LocalSig.instruments.next o z) Unit :=
    SubInstrument.ofMap (op.branch z) (op.isCP_branch z) (op.isCPTNIFamily.isTNI z)
  have kept := history.localPost step ()
  rw [DSubInstrument.matrix_post, DSubInstrument.branch_frame_apply,
    SubInstrument.branch_ofMap] at kept
  exact kept

/-- One projection and the full coherent base batch preserve the signing records. -/
theorem RecordedSigningHistory.projectedBatch
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (k : ℕ) {A : QReg} (E : QReg) (ports : A ≃ (raw k) × E) {ρ : SubState (A × DB)}
    (history : RecordedSigningHistory D setup records c h ρ.matrix) :
    RecordedSigningHistory D setup records c h (projectedBatchPost setup h k E ports ρ).matrix := by
  let T := projectedTargets D setup h
  have total := history.total.conj_of_commute_uniformAt (goodProjector T)
    (commute_goodProjector_uniformAt T)
  refine ⟨total.batch E ports, history.nonce_eq, history.ledger_mem_iff, ?_⟩
  intro f nonce word known
  obtain ⟨inside, answer⟩ := history.recorded f nonce word known
  exact ⟨inside, (answer.conj_goodProjector T
    (projectedTargets_messageInput D setup separated h _ nonce f rfl)).batch E ports⟩

open Classical in
/-- Routing, projection, coherent evaluation and decoding keep the complete history. -/
theorem RecordedSigningHistory.overlay
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (k : ℕ) (E : QReg) {ρ : SubState (((lanes k) × E) × DB)}
    (history : RecordedSigningHistory D setup records c h ρ.matrix) :
    RecordedSigningHistory D setup records c h (overlayPost inside setup h k E ρ).matrix := by
  let A := QReg.of ((lanes k) × E)
  let C := QReg.of (((raw k) × (lanes k)) × E)
  let U := batchOutput D k A
  let pre : SubInstrument A C Unit := (before (baseAddress inside) (offsets setup h) k).frame E
  let post : SubInstrument C A Unit := (afterQuery (baseAddress inside) (offsets setup h) k).frame E
  let e : C ≃ (raw k) × A := Equiv.prodAssoc _ _ _
  have prep := history.localPost (A := A) (W := C) pre ()
  have batch := prep.projectedBatch separated k A e
  have back := batch.localPost (A := U) (W := C) (SubInstrument.relabel e.symm) ()
  exact back.localPost (A := C) (W := A) post ()

end SLHDSA.SHAKE128s.CanonicalOverlay
