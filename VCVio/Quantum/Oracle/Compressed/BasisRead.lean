/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Oracle.Classical
public import VCVio.Quantum.Oracle.Compressed.Equivalence
import VCVio.Quantum.Oracle.ClassicalCalls

/-!
# A basis read of the compressed random oracle

A read at a fixed address and a zero response register has one Kraus block
per observed answer. Each branch conjugates the joint state by its database
block tensored with the identity on the held workspace.
-/

public section

open Matrix
open scoped Kronecker

namespace Quantum

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

private noncomputable def compressedEmulatedOracle : EmulatedOracle Unit
    (fun _ => QReg.of (X × Y)) where
  S := QReg.of (Database X Y)
  init := SubState.basis Database.empty
  U _ := compressedOracle X Y
  unitary _ := compressedOracle_mem_unitaryGroup

/-- The database block for reading `y` at address `x` from a zero response register. -/
noncomputable def compressedBasisReadBlock (x : X) (y : Y) :
    Matrix (Database X Y) (Database X Y) ℂ :=
  (compressedOracle X Y).submatrix (fun db => ((x, y), db)) (fun db => ((x, 0), db))

/-- An entry of the basis-read block is the corresponding entry of the compressed gate. -/
@[simp] theorem compressedBasisReadBlock_apply (x : X) (y : Y) (db db' : Database X Y) :
    compressedBasisReadBlock x y db db' = compressedOracle X Y ((x, y), db) ((x, 0), db') := by
  unfold compressedBasisReadBlock
  rfl

private theorem compressedOracle_apply_eq_zero_of_address_ne (x' x : X) (y : Y)
    (db db' : Database X Y) (ne : x' ≠ x) :
    compressedOracle X Y ((x', y), db) ((x, 0), db') = 0 := by
  rw [compressedOracle_eq_controlled, controlled_mul_standardOracle_mul_controlled_apply]
  simp [oracleEquiv_apply, ne]

/-- The branch of an ordinary basis read is conjugation by the answer's database
block tensored with the identity on the held workspace. -/
theorem branch_compressedBasisRead_eq_conj (B : QReg) (x : X) (y : Y) :
    ((compressedRuntime X Y).run₂ .instruments (QComp.callBasis (spec := qromSpec X Y)
      () B (x, 0) (fun p _ => p.2))).branch y =
    MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ compressedBasisReadBlock x y) := by
  classical
  let E : EmulatedOracle Unit (fun _ => QReg.of (X × Y)) := compressedEmulatedOracle
  change (E.toRuntime.run₂ .instruments (QComp.callBasis (spec := qromSpec X Y)
    () B (x, 0) (fun p _ => p.2))).branch y = _
  rw [E.branch_run₂_callBasis, Finset.sum_eq_single (x, y)]
  · rw [ite_eq_left rfl]
    rfl
  · rintro ⟨x', y'⟩ _ ne
    by_cases hy : y' = y
    · subst y'
      have hx : x' ≠ x := fun eq => ne (Prod.ext eq rfl)
      have block : E.block () ((x', y) : X × Y) ((x, 0) : X × Y) = 0 := by
        ext db db'
        exact compressedOracle_apply_eq_zero_of_address_ne x' x y db db' hx
      simp [block]
    · simp [hy]
  · simp

end Quantum
