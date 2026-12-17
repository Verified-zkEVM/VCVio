/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.HiddenMean
public import VCVio.Quantum.Oracle.Compressed.BatchKraus
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay

/-!
# Parallel query disagreement with the full graph

The two routed operators agree on every input column without a hidden
match. Both preserve the matched subspace. This permits adding the
projection loss to four times the hidden weight on arbitrary substates.
-/

public section
open ProbabilityTheory.UniformTable
open Quantum Matrix
open scoped ENNReal Kronecker ComplexOrder Matrix.Norms.L2Operator
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime AdditiveOracle.Parallel ForsCoverage
noncomputable section

variable {B : ℕ} {D : Finset Bytes}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
    (h : List HashOutput) (k : ℕ) (E : QReg)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B
local notation "Reg" => ((Fin k → Addr × DigestBits) × E)

/-- The unprojected graph includes all canonical responses. -/
@[expose] def fullOffsets (x : Addr) : Option DigestBits := (setup.warm x.bytes).map bitsEquiv

/-- The full and opened caches have identical offsets away from hidden guesses. -/
theorem fullOffsets_eq (x : Addr)
    (miss : ¬ UnopenedMatch (opened setup h) setup.table.1
      (locateGuess setup.publicSeed x.bytes)) :
    fullOffsets setup x = offsets setup h x := by
  unfold fullOffsets offsets
  cases ho : openAt setup h x.bytes with
  | some a => rw [openAt_le_warm setup h _ _ ho]
  | none =>
    cases hw : setup.warm x.bytes with
    | none => rfl
    | some a =>
      exfalso
      apply miss
      refine unopenedMatch_of_reference_ne_full setup h (fun _ => a + 1) x.bytes ?_
      rw [reference, full, ho, hw, Option.getD_none, Option.getD_some]
      exact fun he => absurd (by simpa using he : (1 : HashOutput) = 0) (by decide)

set_option synthInstance.maxSize 4096 in
/-- Operator implementing the routed projected reference query. -/
@[expose] def projectedOp : Matrix (Reg × DB) (Reg × DB) ℂ :=
  routedKraus (baseAddress inside) (offsets setup h) k E *
    ((1 : Matrix Reg Reg ℂ) ⊗ₖ goodProjector (projectedTargets D setup h))

/-- Operator implementing a routed query with all canonical answers installed. -/
@[expose] def fullOp : Matrix (Reg × DB) (Reg × DB) ℂ :=
  routedKraus (baseAddress inside) (fullOffsets setup) k E

set_option synthInstance.maxSize 4096 in
/-- The projected operator reproduces the actual continuation state. -/
theorem overlayPost_eq_conj (ρ : SubState (Reg × DB)) :
    (overlayPost inside setup h k E ρ).matrix =
      MatrixMap.conj (projectedOp inside setup h k E) ρ.matrix := by
  rw [overlayPost_matrix, projectedOp, MatrixMap.conj_mul, LinearMap.comp_apply]
  have switch (U : Type) [dec : DecidableEq U] :
      (fun a b : U => Classical.propDecidable (a = b)) = dec := Subsingleton.elim _ _
  rw [switch Reg]
  exact routed_eq_conj (baseAddress inside) (offsets setup h) k E _

/-- Squared amplitude discrepancy on the incoming state of a direct batch. -/
@[expose] def batchError (ρ : SubState (Reg × DB)) : ℝ≥0∞ :=
  ENNReal.ofReal (MatrixMap.conj
    (projectedOp inside setup h k E - fullOp inside setup k E) ρ.matrix).trace.re

open Classical in
set_option synthInstance.maxSize 4096 in
/-- The union of hidden lanes is charged once, independently of the batch width. -/
theorem batchError_le (ρ : SubState (Reg × DB)) :
    batchError inside setup h k E ρ ≤
      potential (1 - goodProjector (projectedTargets D setup h)) ρ.matrix +
        4 * rowWeight (hiddenBatch (E := E) setup h) ρ.matrix := by
  let T := projectedTargets D setup h
  let G := (1 : Matrix Reg Reg ℂ) ⊗ₖ goodProjector T
  let p := fun x : Addr => UnopenedMatch (opened setup h) setup.table.1
    (locateGuess setup.publicSeed x.bytes)
  let P := rowProjector (fun j : Reg => ∃ i, p (j.1 i).1) ⊗ₖ
    (1 : Matrix DB DB ℂ)
  have hG : IsStarProjection G := isStarProjection_one_kronecker_goodProjector T
  have hP : IsStarProjection P := isStarProjection_rowProjector_kronecker_one _
  have hσ := ρ.posSemidef
  have hR := MatrixMap.re_trace_conj_mul_projector_sub_le
    (norm_routedKraus_le (baseAddress inside) (fullOffsets setup) k E)
    (norm_routedKraus_le (baseAddress inside) (offsets setup h) k E) hG hP
    (commute_routedKraus _ _ _ _ p) (commute_routedKraus _ _ _ _ p)
    (commute_one_kronecker_goodProjector_kronecker_one T _)
    (routedKraus_agree _ _ _ _ p _ (fullOffsets_eq setup h)) hσ
  have eq : rowWeight (hiddenBatch (E := E) setup h) ρ.matrix =
      rowWeight (fun j : Reg => ∃ i, p (j.1 i).1) ρ.matrix := by
    rw [rowWeight_eq_sum, rowWeight_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold hiddenBatch p
    split_ifs <;> rfl
  rw [eq, potential_one_sub_eq (isStarProjection_goodProjector T), rowWeight,
    MatrixMap.trace_conj_eq_trace_mul hP, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add
      (MatrixMap.re_trace_mul_nonneg hG.one_sub hσ)
      (mul_nonneg (by norm_num) (MatrixMap.re_trace_mul_nonneg hP hσ))]
  exact ENNReal.ofReal_le_ofReal hR

end
end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
