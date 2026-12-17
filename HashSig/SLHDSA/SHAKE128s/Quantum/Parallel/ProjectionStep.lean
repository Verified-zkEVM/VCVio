/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsBalance
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ActiveReserve
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedStep
public import VCVio.Quantum.Oracle.Compressed.BatchTransition
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsOverlay

/-!
# Projected parallel queries with a release reserve

After a batch the potential includes the new weight outside the good
projector and the occupancy of cells whose targets are still hidden.
-/

public section
open Quantum QuantumRuntime Matrix
open scoped ENNReal ComplexOrder Kronecker Matrix.Norms.L2Operator
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open AdditiveOracle.Parallel AdaptiveFors ForsCoverage

variable {B : ℕ} {D : Finset Bytes}
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)

local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B
local notation "lanes" k => (Fin k → Addr × DigestBits)
local notation "raw" k => (Fin k → D × DigestBits)

/-- A uniform direct price covering both currently targeted and unreleased cells. -/
@[expose] noncomputable def projectionRate : ℝ≥0∞ :=
  max (ENNReal.ofReal transitionConstant) (ENNReal.ofReal releaseConstant)

private theorem base_step (h : List HashOutput) (k : ℕ) {A : QReg} (E : QReg)
    (e : A ≃ (raw k) × E) (ρ : SubState (A × DB)) :
    let post := projectedBatchPost setup h k E e ρ
    potential (projectedPotential D setup h) post.matrix ≤
      ENNReal.ofReal releaseConstant *
        potential (occupancyFactor (Y := DigestBits) (unreleasedRows D setup h)) ρ.matrix +
      projectionRate * (k * ENNReal.ofReal ρ.matrix.trace.re) := by
  intro post
  let T := projectedTargets D setup h
  let G := (1 : Matrix A A ℂ) ⊗ₖ goodProjector T
  let O := occupancyFactor (Y := DigestBits) (unreleasedRows D setup h)
  have hG : IsStarProjection G := isStarProjection_one_kronecker_goodProjector _
  have hp : (MatrixMap.conj G ρ.matrix).PosSemidef := by
    rw [MatrixMap.conj_apply]
    exact ρ.posSemidef.mul_mul_conjTranspose_same _
  have hO : Commute (goodProjector T) O :=
    commute_goodProjector_occupancyFactor _ _ fun _ hx =>
      projectedTargets_eq_none_of_mem_unreleasedRows D setup h hx
  let σ := MatrixMap.conj G ρ.matrix
  let τ := callInput e DB σ
  let mask := unreleasedRows D setup h
  let weight := fun s => ENNReal.ofReal (PhaseBatch.activeWeight s τ)
  have dis : Disjoint (PhaseBatch.targeted T) mask := by
    refine Finset.disjoint_left.mpr fun x ht hx => ?_
    have ht' := (Finset.mem_filter.mp ht).2
    simp [T, projectedTargets_eq_none_of_mem_unreleasedRows D setup h hx] at ht'
  have share : weight (PhaseBatch.targeted T) + weight mask ≤
      k * ENNReal.ofReal ρ.matrix.trace.re :=
    (Batch.joint_active_le _ dis E e hp).trans (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (projection_trace_le G hG ρ.posSemidef)) _)
  have occ : potential O post.matrix ≤ potential O ρ.matrix + weight mask := by
    refine (potential_queryStep (compressedRuntime D DigestBits).batch O ((), k) E e ()
      σ).le.trans ?_
    refine (Batch.occupancy_active_le mask (posSemidef_callInput e hp)).trans ?_
    rw [potential_callInput]
    refine add_le_add (potential_conj_le_of_commute O G hG.norm_le ?_ ρ.posSemidef) le_rfl
    unfold G
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, hO.eq]
  have bad : potential (1 - goodProjector T) post.matrix ≤
      ENNReal.ofReal transitionConstant * weight (PhaseBatch.targeted T) := by
    refine (potential_queryStep (compressedRuntime D DigestBits).batch _ ((), k) E e ()
      σ).le.trans ?_
    have b := PhaseBatch.transition_active_le T (by positivity) (by norm_num)
      (projectedTargets_card_div_le D setup h) (posSemidef_callInput e hp)
    have fix : (MatrixMap.conj (goodProjector T)).amplifyLeft (raw k) τ = τ := by
      have twice : MatrixMap.conj G σ = σ := by
        unfold σ
        rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul, hG.isIdempotentElem.eq]
      unfold τ
      rw [← callInput_amplifyLeft, MatrixMap.amplifyLeft_conj, twice]
    change potential (1 - goodProjector T)
      (((compressedRuntime D DigestBits).batch.step ((), k)).branch ()
        ((MatrixMap.conj (goodProjector T)).amplifyLeft (raw k) τ)) ≤
      ENNReal.ofReal (transitionConstant * PhaseBatch.activeWeight (PhaseBatch.targeted T) τ) at b
    rw [fix, ENNReal.ofReal_mul transitionConstant_nonneg] at b
    exact b
  rw [potential_projectedPotential D setup h post.posSemidef]
  refine (add_le_add bad (mul_le_mul_right occ _)).trans ?_
  rw [mul_add, add_left_comm]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_right share projectionRate))
  rw [mul_add]
  exact add_le_add (mul_le_mul_left (le_max_left ..) _) (mul_le_mul_left (le_max_right ..) _)

open Classical in
/-- A projected batch pays for its discarded mass and leaves the release reserve
on the decoded state, at linear cost in the batch width. -/
theorem projected_overlay_step (h : List HashOutput) (k : ℕ) (E : QReg)
    (ρ : SubState (((lanes k) × E) × DB)) :
    potential (1 - goodProjector (projectedTargets D setup h)) ρ.matrix +
      potential (projectedPotential D setup h) (overlayPost inside setup h k E ρ).matrix ≤
    potential (projectedPotential D setup h) ρ.matrix +
      projectionRate * (k * ENNReal.ofReal ρ.matrix.trace.re) := by
  let A := QReg.of ((lanes k) × E)
  let C := QReg.of (((raw k) × (lanes k)) × E)
  let U := batchOutput D k A
  let pre : SubInstrument A C Unit := (before (baseAddress inside) (offsets setup h) k).frame E
  let post : SubInstrument C A Unit := (afterQuery (baseAddress inside) (offsets setup h) k).frame E
  let e : C ≃ (raw k) × A := Equiv.prodAssoc _ _ _
  let σ := localPost (A := A) (C := C) pre ρ
  let mid := projectedBatchPost setup h k (A := C) A e σ
  have local_le {R V : QReg} (op : SubInstrument R V Unit) (τ : SubState (R × DB))
      {Z : Type} [Fintype Z] (K : Matrix Z DB ℂ) :
      potential K ((op.frame DB).post τ ()).matrix ≤ potential K τ.matrix := by
    simpa only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton,
      DSubInstrument.matrix_post] using tsum_potential_frame_le K op τ.posSemidef
  rw [potential_projectedPotential D setup h ρ.posSemidef, add_assoc]
  refine add_le_add le_rfl ((local_le (R := C) (V := A) post _ _).trans ?_)
  refine (local_le (R := U) (V := C) (SubInstrument.relabel e.symm) mid _).trans ?_
  exact (base_step setup h k (A := C) A e σ).trans (add_le_add
    (mul_le_mul_right (local_le (R := A) (V := C) pre ρ _) _)
    (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (localPost_trace (A := A) (C := C) pre ρ)) _) _))

/-- Input to the serial signing comparison with all spectator registers traced out. -/
@[expose] noncomputable def signingInput {A : QReg} (E : QReg) (e : A ≃ Unit × E)
    (ρ : SubState (A × DB)) := callInput e DB ρ.matrix

/-- The signing comparison charges the newly released targets against the
occupancy reserve in the same projected experiment as the batches. -/
theorem projected_sign_step (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {A : QReg} (m : Message) (E : QReg) (e : A ≃ Unit × E)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × DB)) :
    releaseWeight D Addr setup c.installed h (.inr m) (signingInput E e ρ) +
      (∑' z : SigningResult, potential
        (projectedPotential D setup (referenceLedger Addr (.inr m) z h))
        (deferredPortPost inside setup (.inr m) E e c h ρ z).matrix) ≤
      potential (projectedPotential D setup h) ρ.matrix +
        releaseCharge D Addr setup c.installed h (.inr m) (signingInput E e ρ) := by
  let addr := baseAddress inside
  let R := QuantumRuntime.mk (QReg.of DB) (SubState.basis Database.empty)
    (projectedSteps D addr setup c.installed h)
  have b := releaseWeight_add_potential_signKraus_le (X := Addr) D setup sep
    c.installed m h
    (posSemidef_callInput e ρ.posSemidef)
  rw [potential_callInput] at b
  refine le_trans (add_le_add le_rfl (tsum_le_tsum fun z => ?_)) b
  erw [← projectedPost_inr_eq_deferredPortPost D inside addr setup c h m E e ρ z,
    matrix_projectedPost, potential_queryStep R _ (.inr m) E e z ρ.matrix]
  change potential _ (((projectedSteps D addr setup c.installed h (.inr m)).branch z)
    (callInput e DB ρ.matrix)) ≤ _
  rw [projectedSteps_inr, branch_signStep]
  exact le_rfl

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
