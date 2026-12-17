/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.Parallel
public import VCVio.Quantum.Oracle.Compressed.RecordedAnswer
import all VCVio.Quantum.Oracle.Compressed.RecordedAnswer

/-!
# Recorded answers across coherent batches

Both totality and a fixed answer survive a batched query with arbitrary
port layout and spectator memory. Compression and the answer projection intertwine
each individual lane, so the same maps work on the shared private table.
-/

public section

open Matrix
namespace Quantum
open QuantumRuntime

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] {k : ℕ} {A : QReg} (E : QReg) (e : A ≃ (Fin k → X × Y) × E)
  {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ}

private theorem batch_sim (σ : Matrix (A × (X → Y)) (A × (X → Y)) ℂ) :
    ((compressedRuntime X Y).batch.queryStep ((), k) E e).branch ()
        ((compressTotalTable X Y).amplifyLeft A σ) =
      (compressTotalTable X Y).amplifyLeft ((Fin k → X × Y) × E)
        (((purifiedRuntime X Y).batch.queryStep ((), k) E e).branch () σ) :=
  LinearMap.congr_fun (intertwines_queryStep (R₁ := (purifiedRuntime X Y).batch)
    (R₂ := (compressedRuntime X Y).batch) (V := compressTotalTable X Y) (i := ((), k))
    (intertwines_batch_step (R := purifiedRuntime X Y) (S := compressedRuntime X Y)
      (compressTotalTable X Y) intertwines_compressTotalTable_step ((), k)) E e ()) σ

/-- A batch on a compressed total function still represents a total function. -/
theorem CompressedTotalTable.batch (h : CompressedTotalTable ρ) :
    CompressedTotalTable (((compressedRuntime X Y).batch.queryStep ((), k) E e).branch () ρ) := by
  obtain ⟨σ, eq⟩ := compressedTotalTable_iff.mp h
  exact compressedTotalTable_iff.mpr ⟨_, eq.symm ▸ batch_sim E e σ⟩

/-- A recorded answer stays fixed, including when multiple lanes revisit its address. -/
theorem CompressedRecordedAnswer.batch {x : X} {y : Y} (h : CompressedRecordedAnswer x y ρ) :
    CompressedRecordedAnswer x y
      (((compressedRuntime X Y).batch.queryStep ((), k) E e).branch () ρ) := by
  have step (i : Unit) : DSubInstrument.Intertwines
      ((projectAnswer x y).amplifyLeft (X × Y))
      (fun _ => (projectAnswer x y).amplifyLeft (X × Y))
      ((purifiedRuntime X Y).step i) ((purifiedRuntime X Y).step i) := by
    intro r
    dsimp only [purifiedRuntime]
    simp only [SubInstrument.branch_ofIsometry_apply, projectAnswer, MatrixMap.amplifyLeft_conj]
    have eq := congrArg (fun K => MatrixMap.conj K) (commute_table x y)
    simp only [MatrixMap.conj_mul] at eq
    exact eq
  obtain ⟨σ, eq⟩ := compressedRecordedAnswer_iff.mp h
  have move := LinearMap.congr_fun (intertwines_queryStep
    (R₁ := (purifiedRuntime X Y).batch) (R₂ := (purifiedRuntime X Y).batch)
    (V := projectAnswer x y) (i := ((), k))
    (intertwines_batch_step (R := purifiedRuntime X Y) (S := purifiedRuntime X Y)
      (projectAnswer x y) step ((), k)) E e ()) σ
  rw [eq, batch_sim E e]
  exact compressedRecordedAnswer_iff.mpr ⟨_, congrArg
    ((compressTotalTable X Y).amplifyLeft ((Fin k → X × Y) × E)) move⟩

end Quantum
