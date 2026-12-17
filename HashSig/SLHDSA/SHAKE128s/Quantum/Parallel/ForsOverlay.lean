/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsHarmonic
public import VCVio.Quantum.Oracle.ParallelOverlay

/-!
# Public routing around a projected parallel SHAKE-128s batch

The three local operations preserve the database. The single projection
occurs between routing the addresses and applying the compressed batch.
-/

public section
open Quantum Matrix
open scoped ENNReal Kronecker ComplexOrder
namespace SLHDSA.SHAKE128s.CanonicalOverlay
open AdditiveOracle.Parallel AdaptiveFors ForsCoverage
noncomputable section
/-- Output register of the compressed batch, including the routing workspace. -/
@[expose] def batchOutput (D : Finset Bytes) (k : ℕ) (A : QReg) : QReg :=
  QReg.of ((Fin k → D × DigestBits) × A)


variable {B : ℕ} {D S : Finset Bytes}
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (scope : SigningScope D setup.pk S) (κ : ℝ) (q s : ℕ)

local notation "DB" => Database D DigestBits
local notation "X" => QuantumGame.Address B
local notation "lanes" k => (Fin k → X × DigestBits)
local notation "raw" k => (Fin k → D × DigestBits)

/-- Public offsets on the coherent address register at a served ledger. -/
@[expose] def offsets (h : List HashOutput) (x : X) : Option DigestBits :=
  (openAt setup h x.bytes).map bitsEquiv

/-- Embed a wire address in the finite base table. -/
@[expose] def baseAddress (x : X) : D := ⟨x.bytes, inside x⟩

/-- The full public overlay on a fixed base table, lane by lane. -/
theorem overlay_exact (k : ℕ) (h : List HashOutput) (H : D → DigestBits) :
    (encode (baseAddress inside) (offsets setup h) k)ᴴ *
      ((parallelOracleUnitary H k ⊗ₖ (1 : Matrix (lanes k) (lanes k) ℂ)) *
        prepare (baseAddress inside) (offsets setup h) k) =
      parallelOracleUnitary (fun x => (offsets setup h x).getD (H (baseAddress inside x))) k :=
  decode_query_prepare _ _ _ _

/-- Act on the visible register while retaining the database. -/
@[expose] def localPost {A C : QReg} (op : SubInstrument A C Unit)
    (ρ : SubState (A × DB)) : SubState (C × DB) :=
  (op.frame DB).post ρ ()

private theorem localPost_trace {A C : QReg} (op : SubInstrument A C Unit)
    (ρ : SubState (A × DB)) :
    (localPost (A := A) (C := C) op ρ).matrix.trace.re ≤ ρ.matrix.trace.re :=
  DSubInstrument.trace_re_branch_apply_le (op.frame DB) () ρ.posSemidef

open Classical in
/-- The routed batch retains the response and spectator registers. -/
@[expose] def overlayPost (h : List HashOutput) (k : ℕ) (E : QReg)
    (ρ : SubState (((lanes k) × E) × DB)) : SubState (((lanes k) × E) × DB) :=
  let A := QReg.of ((lanes k) × E)
  let C := QReg.of (((raw k) × (lanes k)) × E)
  let U := batchOutput D k A
  let pre : SubInstrument A C Unit := (before (baseAddress inside) (offsets setup h) k).frame E
  let post : SubInstrument C A Unit := (afterQuery (baseAddress inside) (offsets setup h) k).frame E
  let e : C ≃ (raw k) × A := Equiv.prodAssoc _ _ _
  let mid := projectedBatchPost setup h k (A := C) A e (localPost (A := A) (C := C) pre ρ)
  localPost (A := C) (C := A) post
    (localPost (A := U) (C := C) (SubInstrument.relabel e.symm) mid)

private theorem frame_le {A C : QReg} (op : SubInstrument A C Unit)
    (t : ℕ) (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × DB)) :
    forsHarmonicBound D setup scope κ q s C t c h ((op.frame DB).post ρ ()) ≤
      forsHarmonicBound D setup scope κ q s A t c h ρ := by
  simpa only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] using
    tsum_forsHarmonicBound_frame_le D setup scope κ q s (U := fun _ : Unit => C) op t c h ρ

open Classical in
/-- The charge is evaluated on the input before any of the public routing. -/
theorem forsHarmonicBound_overlay_le (hκ : κ ∈ Set.Ioc 0 1)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (t k : ℕ) (ht : t + 1 ≤ q) (c : NonceCache) (h : List HashOutput)
    (E : QReg) (ρ : SubState (((lanes k) × E) × DB)) :
    forsHarmonicBound D setup scope κ q s (QReg.of ((lanes k) × E)) (t + 1) c h
        (overlayPost inside setup h k E ρ) ≤
      forsHarmonicBound D setup scope κ q s (QReg.of ((lanes k) × E)) t c h ρ +
        forsRoundCharge κ q s t k h ρ.matrix.trace.re := by
  let A := QReg.of ((lanes k) × E)
  let C := QReg.of (((raw k) × (lanes k)) × E)
  let U := batchOutput D k A
  let pre : SubInstrument A C Unit := (before (baseAddress inside) (offsets setup h) k).frame E
  let post : SubInstrument C A Unit := (afterQuery (baseAddress inside) (offsets setup h) k).frame E
  let e : C ≃ (raw k) × A := Equiv.prodAssoc _ _ _
  let σ := localPost (A := A) (C := C) pre ρ
  let mid := projectedBatchPost setup h k (A := C) A e σ
  refine (frame_le setup scope κ q s (A := C) (C := A) post (t + 1) c h _).trans ?_
  refine (frame_le setup scope κ q s (A := U) (C := C) (SubInstrument.relabel e.symm)
    (t + 1) c h mid).trans ?_
  refine (forsHarmonicBound_batch_le setup scope κ q s hκ separated t k ht c h
    (A := C) A e σ).trans (add_le_add
      (frame_le setup scope κ q s (A := A) (C := C) pre t c h ρ) ?_)
  have tr : σ.matrix.trace.re ≤ ρ.matrix.trace.re :=
    localPost_trace (A := A) (C := C) pre ρ
  have hm : 0 ≤ liveMean (s - h.length) h := by
    rw [liveMean_eq]
    exact meanCandidatePotential_nonneg _ _ _
  have hk := hκ.1
  unfold forsRoundCharge
  gcongr

open Classical in
/-- Discarding the bad subspace and decoding cannot increase surviving mass. -/
theorem overlayPost_trace_le (h : List HashOutput) (k : ℕ) (E : QReg)
    (ρ : SubState (((lanes k) × E) × DB)) :
    (overlayPost inside setup h k E ρ).matrix.trace.re ≤ ρ.matrix.trace.re := by
  let A := QReg.of ((lanes k) × E)
  let C := QReg.of (((raw k) × (lanes k)) × E)
  let U := batchOutput D k A
  let pre : SubInstrument A C Unit := (before (baseAddress inside) (offsets setup h) k).frame E
  let post : SubInstrument C A Unit := (afterQuery (baseAddress inside) (offsets setup h) k).frame E
  let e : C ≃ (raw k) × A := Equiv.prodAssoc _ _ _
  let σ := localPost (A := A) (C := C) pre ρ
  let mid := projectedBatchPost setup h k (A := C) A e σ
  refine (localPost_trace (A := C) (C := A) post _).trans ?_
  refine (localPost_trace (A := U) (C := C) (SubInstrument.relabel e.symm) mid).trans ?_
  refine le_trans ?_ (localPost_trace (A := A) (C := C) pre ρ)
  let G := (1 : Matrix C C ℂ) ⊗ₖ goodProjector (projectedTargets D setup h)
  have hp : (MatrixMap.conj G σ.matrix).PosSemidef := by
    rw [MatrixMap.conj_apply]
    exact σ.posSemidef.mul_mul_conjTranspose_same _
  exact (DSubInstrument.trace_re_branch_apply_le
    ((compressedRuntime D DigestBits).batch.queryStep (A := C) ((), k) A e) () hp).trans
      (projection_trace_le G (isStarProjection_one_kronecker_goodProjector _) σ.posSemidef)

end
end SLHDSA.SHAKE128s.CanonicalOverlay
