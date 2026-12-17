/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.BatchKraus
import all VCVio.Quantum.Oracle.Compressed.BatchOverlay
import all VCVio.Quantum.Oracle.Compressed.TotalTable

/-!
# Reading a fixed table through a coherent routed batch

A single purified output witnesses compression and every fixed-table
execution simultaneously. Each diagonal block retains the full workspace.
-/

public section
open Matrix
open scoped ComplexOrder ENNReal
namespace Quantum.AdditiveOracle.Parallel
open QuantumRuntime

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Z] [DecidableEq Z]
  (address : X → Z) (over : X → Option Y) (k : ℕ) (E : QReg)
local notation "Visible" => ((Fin k → X × Y) × E)
local notation "Table" => (Z → Y)
local notation "pack" => (compressTotalTable Z Y)

/-- Compression after the purified batch implements the routed compressed operator. -/
theorem compress_routed (π : Matrix (Visible × Table) (Visible × Table) ℂ) :
    MatrixMap.conj (routedKraus address over k E) ((pack).amplifyLeft Visible π) =
      (pack).amplifyLeft Visible (routed address over k E (purifiedRuntime Z Y).batch π) := by
  rw [← routed_eq_conj]
  exact transport address over k E (R := (purifiedRuntime Z Y).batch)
    (T := (compressedRuntime Z Y).batch) pack
    (intertwines_purifiedRuntime_compressedRuntime_batch_step (X := Z) (Y := Y) ((), k)) π

/-- Reading a row after the batch gives the parallel fixed-table gate on that row. -/
theorem evalRow_routed (H : Table) (π : Matrix (Visible × Table) (Visible × Table) ℂ) :
    (MatrixMap.conj (evalRow H)).amplifyLeft Visible
        (routed address over k E (purifiedRuntime Z Y).batch π) =
      (((parallelOracleQuery (fun x => (over x).getD (H (address x))) k).frame E).frame Unit
        ).branch () ((MatrixMap.conj (evalRow H)).amplifyLeft Visible π) := by
  have step := intertwines_batch_step (R := purifiedRuntime Z Y) (S := additiveOracleRuntime H)
    (MatrixMap.conj (evalRow H)) (row_step H) ((), k)
  erw [← transport address over k E (R := (purifiedRuntime Z Y).batch)
    (T := parallelOracleRuntime H) (MatrixMap.conj (evalRow H)) step, routed_fixed]
  rfl

/-- Purified routing preserves positivity for arbitrary entangled input. -/
theorem posSemidef_routed {π : Matrix (Visible × Table) (Visible × Table) ℂ} (hp : π.PosSemidef) :
    (routed address over k E (purifiedRuntime Z Y).batch π).PosSemidef := by
  unfold routed
  exact DSubInstrument.posSemidef_branch_apply _ _ (DSubInstrument.posSemidef_branch_apply _ _
    (DSubInstrument.posSemidef_branch_apply _ _ (DSubInstrument.posSemidef_branch_apply _ _ hp)))

variable {A B : QReg} {α : Type}

/-- Evaluating the purified register commutes with each classical outcome of a program. -/
theorem evalRow_branch (H : Table) (x : QComp (qromSpec Z Y) A B α) (z : α)
    (π : Matrix (A × Table) (A × Table) ℂ) :
    (MatrixMap.conj (evalRow H)).amplifyLeft B
      (((purifiedRuntime Z Y).run₂ .instruments x).branch z π) =
    ((additiveOracleRuntime H).run₂ .instruments x).branch z
      ((MatrixMap.conj (evalRow H)).amplifyLeft A π) :=
  (LinearMap.congr_fun (simulation₂ (R₁ := purifiedRuntime Z Y) (R₂ := additiveOracleRuntime H)
    (V := MatrixMap.conj (evalRow H)) .instruments (row_step H) x z) π).symm

/-- For a positive semidefinite input, the packed trace equals the sum of the traces of its
fixed-table rows. -/
theorem trace_mass_rows {π : Matrix (A × Table) (A × Table) ℂ} (hp : π.PosSemidef) :
    ENNReal.ofReal ((pack).amplifyLeft A π).trace.re =
      ∑' H : Table, ENNReal.ofReal ((MatrixMap.conj (evalRow H)).amplifyLeft A π).trace.re := by
  rw [compressTotalTable, trace_amplifyLeft_conj_compress_purified, Complex.re_sum, tsum_fintype]
  refine ENNReal.ofReal_sum_of_nonneg fun H _ => ?_
  rw [MatrixMap.amplifyLeft_conj]
  exact ((MatrixMap.isCP_conj _).posSemidef hp).trace_re_nonneg

end Quantum.AdditiveOracle.Parallel
