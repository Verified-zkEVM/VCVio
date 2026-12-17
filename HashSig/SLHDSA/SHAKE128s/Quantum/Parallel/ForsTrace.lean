/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsRecords
public import VCVio.Quantum.Oracle.Compressed.BatchOverlay

/-!
# Trace balance of a parallel projected SHAKE-128s call

Moving the database projection before the public routing leaves the
survivors in the compressed total-table subspace. Decoding is lossless there.
-/

public section
open Quantum Matrix
open scoped ENNReal Kronecker ComplexOrder
namespace SLHDSA.SHAKE128s.CanonicalOverlay
open AdditiveOracle.Parallel QuantumRuntime ForsCoverage

variable {B : ℕ} {D : Finset Bytes}
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (h : List HashOutput) (k : ℕ) (E : QReg)
local notation "DB" => Database D DigestBits
local notation "X" => QuantumGame.Address B
local notation "lanes" => (Fin k → X × DigestBits)
local notation "Reg" => (lanes × E)

private theorem project_frame {A C : Type} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C] (op : SubInstrument A C Unit)
    (K : Matrix DB DB ℂ) (ρ : Matrix (A × DB) (A × DB) ℂ) :
    MatrixMap.conj ((1 : Matrix C C ℂ) ⊗ₖ K) ((op.frame DB).branch () ρ) =
      (op.frame DB).branch () (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ K) ρ) := by
  rw [← MatrixMap.amplifyLeft_conj, ← MatrixMap.amplifyLeft_conj]
  exact (LinearMap.congr_fun (DSubInstrument.Intertwines.frame_amplifyLeft op
    (MatrixMap.conj K) ()) ρ).symm

open Classical in
/-- The projected program acts by projection on the private database followed by
the complete unprojected routing operation. -/
theorem overlayPost_matrix (ρ : SubState (Reg × DB)) :
    (overlayPost inside setup h k E ρ).matrix =
      routed (baseAddress inside) (offsets setup h) k E (compressedRuntime D DigestBits).batch
        (MatrixMap.conj ((1 : Matrix Reg Reg ℂ) ⊗ₖ goodProjector (projectedTargets D setup h))
          ρ.matrix) := by
  dsimp only [overlayPost, projectedBatchPost, localPost, DSubInstrument.post, routed]
  rw [project_frame]
  let : DecidableEq X := inferInstance
  let : DecidableEq DigestBits := inferInstance
  let : DecidableEq lanes := inferInstance
  let : DecidableEq (Fin k → D × DigestBits) := inferInstance
  have switch (U : Type) [dec : DecidableEq U] :
      (fun a b : U => Classical.propDecidable (a = b)) = dec := Subsingleton.elim _ _
  rw [switch Reg, switch ((Fin k → D × DigestBits) × lanes)]
  rfl

private theorem projection_trace {W : Type} [Fintype W] [DecidableEq W]
    (T : D → Option (Finset DigestBits)) (ρ : SubState (W × DB)) :
    potential (1 - goodProjector T) ρ.matrix +
      ENNReal.ofReal (MatrixMap.conj ((1 : Matrix W W ℂ) ⊗ₖ goodProjector T)
        ρ.matrix).trace.re = ENNReal.ofReal ρ.matrix.trace.re := by
  let G := (1 : Matrix W W ℂ) ⊗ₖ goodProjector T
  have hg : IsStarProjection G := isStarProjection_one_kronecker_goodProjector _
  rw [MatrixMap.trace_conj_eq_trace_mul hg,
    potential_one_sub_eq (isStarProjection_goodProjector _),
    ← ENNReal.ofReal_add (MatrixMap.re_trace_mul_nonneg hg.one_sub ρ.posSemidef)
      (MatrixMap.re_trace_mul_nonneg hg ρ.posSemidef), ← Complex.add_re, ← Matrix.trace_add,
    ← Matrix.add_mul, sub_add_cancel, Matrix.one_mul]

open Classical in
/-- Projection accounts for the entire trace deficit of the routed call. -/
theorem overlayPost_loss_add_trace (ρ : SubState (Reg × DB))
    (total : CompressedTotalTable ρ.matrix) :
    potential (1 - goodProjector (projectedTargets D setup h)) ρ.matrix +
      ENNReal.ofReal (overlayPost inside setup h k E ρ).matrix.trace.re =
        ENNReal.ofReal ρ.matrix.trace.re := by
  let T := projectedTargets D setup h
  have keep := total.conj_of_commute_uniformAt (goodProjector T) (commute_goodProjector_uniformAt T)
  rw [overlayPost_matrix]
  erw [trace_routed (baseAddress inside) (offsets setup h) k E keep]
  exact projection_trace T ρ

end SLHDSA.SHAKE128s.CanonicalOverlay
