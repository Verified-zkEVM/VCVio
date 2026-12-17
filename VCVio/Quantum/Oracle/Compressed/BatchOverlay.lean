/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.ParallelOverlay
public import VCVio.Quantum.Oracle.Compressed.BatchRecorded
public import VCVio.Quantum.Oracle.Compressed.ReadoutEffect
import all VCVio.Quantum.Oracle.Compressed.TotalTable

/-!
# Lossless decoding of a public overlay on a compressed total table

The decoder is a contraction on arbitrary inputs. On the image of a routed
batch its trace is exact. Each diagonal block of a purified table executes
the fixed-table parallel gate, with an arbitrary correlated workspace.
-/

public section
open Matrix
open scoped Kronecker
namespace Quantum.AdditiveOracle.Parallel
open QuantumRuntime
noncomputable section
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Z] [DecidableEq Z]
  (address : X → Z) (over : X → Option Y) (k : ℕ) (E : QReg)
local notation "W" => (Fin k → X × Y)
local notation "F" => (Fin k → Z × Y)
local notation "Visible" => (W × E)
local notation "C" => ((F × W) × E)

/-- Prepare the live and public lanes, query the common runtime, restore the port
layout and decode. The spectator E is preserved throughout. -/
@[expose] def routed (R : QuantumRuntime (qromBatchSpec Z Y))
    (ρ : Matrix (Visible × R.D) (Visible × R.D) ℂ) : Matrix (Visible × R.D) (Visible × R.D) ℂ :=
  let e : C ≃ F × Visible := Equiv.prodAssoc _ _ _
  let pre := (before address over k).frame E
  let post := (afterQuery address over k).frame E
  (post.frame R.D).branch () (((SubInstrument.relabel e.symm).frame R.D).branch ()
    ((R.queryStep (A := QReg.of C) ((), k) (QReg.of Visible) e).branch ()
      ((pre.frame R.D).branch () ρ)))

private theorem transport {R T : QuantumRuntime (qromBatchSpec Z Y)}
    (V : MatrixMap R.D T.D)
    (h : DSubInstrument.Intertwines (V.amplifyLeft F) (fun _ => V.amplifyLeft F)
      (R.step ((), k)) (T.step ((), k))) (σ : Matrix (Visible × R.D) (Visible × R.D) ℂ) :
    routed address over k E T (V.amplifyLeft Visible σ) =
      V.amplifyLeft Visible (routed address over k E R σ) := by
  let e : C ≃ F × Visible := Equiv.prodAssoc _ _ _
  have q := intertwines_queryStep (A := QReg.of C) (i := ((), k))
    (R₁ := R) (R₂ := T) (V := V) h (QReg.of Visible) e ()
  have move {U L : Type} [Fintype U] [Fintype L] (op : SubInstrument U L Unit)
      (ρ : Matrix (U × R.D) (U × R.D) ℂ) :
      (op.frame T.D).branch () (V.amplifyLeft U ρ) =
        V.amplifyLeft L ((op.frame R.D).branch () ρ) :=
    LinearMap.congr_fun (DSubInstrument.Intertwines.frame_amplifyLeft op V ()) ρ
  dsimp only [routed]
  have qeq := fun a => LinearMap.congr_fun q a
  simp only [LinearMap.comp_apply] at qeq
  erw [move, qeq, move, move]

private theorem fixed_query {I J : QReg} {P : Type} {In : P → QReg}
    (R : QuantumRuntime (uSpec P In)) (p : P) (f : Equiv.Perm (In p))
    (step : R.step p = (SubInstrument.relabel f).frame R.D)
    (ρ : Matrix (((In p × I) × J) × R.D) (((In p × I) × J) × R.D) ℂ) :
    let e : ((In p × I) × J) ≃ In p × (I × J) := Equiv.prodAssoc _ _ _
    ((SubInstrument.relabel e.symm).frame R.D).branch ()
      ((R.queryStep (A := QReg.of ((In p × I) × J)) p (QReg.of (I × J)) e).branch () ρ) =
    ((((SubInstrument.relabel f).frame I).frame J).frame R.D).branch () ρ := by
  dsimp only
  rw [queryStep_branch_apply, step]
  simp only [SubInstrument.frame_relabel, SubInstrument.relabel_branch_apply]
  rfl

/-- Each fixed table induces the simultaneous oracle with all public offsets installed. -/
theorem routed_fixed (H : Z → Y) (ρ : Matrix (Visible × Unit) (Visible × Unit) ℂ) :
    routed address over k E (parallelOracleRuntime H) ρ =
      (((parallelOracleQuery (fun x => (over x).getD (H (address x))) k).frame E).frame Unit
        ).branch () ρ := by
  dsimp only [routed]
  erw [fixed_query (I := QReg.of W) (J := E) (In := fun a : Unit × ℕ =>
    QReg.of (Fin a.2 → Z × Y)) (parallelOracleRuntime H) ((), k)
    (parallelOracleEquiv H k) (parallelOracleRuntime_step H k)]
  change (((afterQuery address over k).frame E).frame Unit).branch ()
    (((((parallelOracleQuery H k).frame W).frame E).frame Unit).branch ()
      ((((before address over k).frame E).frame Unit).branch () ρ)) = _
  simp only [DSubInstrument.branch_frame_apply, branch_parallelOracleQuery, before, afterQuery,
    SubInstrument.branch_ofMap, SubInstrument.branch_ofIsometry_apply]
  rw [MatrixMap.amplify_conj (R := W) (parallelOracleUnitary H k)]
  rw [← decode_query_prepare address over k H, MatrixMap.conj_mul, MatrixMap.conj_mul]
  rfl

private theorem row_step (H : Z → Y) (i : Unit) :
    DSubInstrument.Intertwines
      ((MatrixMap.conj (evalRow H)).amplifyLeft (Z × Y))
      (fun _ => (MatrixMap.conj (evalRow H)).amplifyLeft (Z × Y))
      ((purifiedRuntime Z Y).step i) ((additiveOracleRuntime H).step i) := by
  intro r
  change (MatrixMap.conj (oracleUnitary H)).amplify Unit ∘ₗ
      (MatrixMap.conj (evalRow H)).amplifyLeft (Z × Y) =
    (MatrixMap.conj (evalRow H)).amplifyLeft (Z × Y) ∘ₗ
      MatrixMap.conj (tableOracle (id : (Z → Y) → Z → Y))
  rw [MatrixMap.amplify_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
    ← MatrixMap.conj_mul, oracleUnitary_kronecker_one_mul_one_kronecker_evalRow]

/-- The routed call preserves the compressed total-table subspace. -/
theorem total_routed {ρ : Matrix (Visible × Database Z Y) (Visible × Database Z Y) ℂ}
    (total : CompressedTotalTable ρ) :
    CompressedTotalTable (routed address over k E (compressedRuntime Z Y).batch ρ) := by
  obtain ⟨σ, rfl⟩ := compressedTotalTable_iff.mp total
  exact compressedTotalTable_iff.mpr ⟨_, transport address over k E
    (R := (purifiedRuntime Z Y).batch) (T := (compressedRuntime Z Y).batch)
    (compressTotalTable Z Y)
    (intertwines_purifiedRuntime_compressedRuntime_batch_step (X := Z) (Y := Y) ((), k)) σ⟩

/-- On total tables the decoder preserves the entire trace, even on an input
correlated with both the table and spectator memory. -/
theorem trace_routed {ρ : Matrix (Visible × Database Z Y) (Visible × Database Z Y) ℂ}
    (total : CompressedTotalTable ρ) :
    (routed address over k E (compressedRuntime Z Y).batch ρ).trace = ρ.trace := by
  obtain ⟨σ, rfl⟩ := compressedTotalTable_iff.mp total
  have split (τ : Matrix (Visible × (Z → Y)) (Visible × (Z → Y)) ℂ) :
      ((compressTotalTable Z Y).amplifyLeft Visible τ).trace =
        ∑ H : Z → Y, ((MatrixMap.conj (evalRow H)).amplifyLeft Visible τ).trace :=
    trace_amplifyLeft_conj_compress_purified τ
  erw [transport address over k E (R := (purifiedRuntime Z Y).batch)
    (T := (compressedRuntime Z Y).batch) (compressTotalTable Z Y)
    (intertwines_purifiedRuntime_compressedRuntime_batch_step (X := Z) (Y := Y) ((), k)),
    split, split]
  refine Finset.sum_congr rfl fun H _ => ?_
  have step := intertwines_batch_step (R := purifiedRuntime Z Y) (S := additiveOracleRuntime H)
    (MatrixMap.conj (evalRow H)) (row_step H) ((), k)
  erw [← transport address over k E (R := (purifiedRuntime Z Y).batch)
    (T := parallelOracleRuntime H) (MatrixMap.conj (evalRow H)) step, routed_fixed]
  erw [parallelOracleQuery, SubInstrument.frame_relabel, SubInstrument.frame_relabel,
    SubInstrument.trace_relabel_branch_apply]
  rfl

end
end Quantum.AdditiveOracle.Parallel
