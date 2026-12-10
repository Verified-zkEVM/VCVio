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
block tensored with the identity on the held workspace; with an arbitrary read-out, a branch
sums the blocks of the answers reported as that branch. The blocks form a complete family of
Kraus operators, and each commutes with every database operator that commutes with the
compressed oracle. A block acts on the read cell alone
(`compressedBasisReadBlock_eq_piKron`), so it also commutes with every pi-tensor product that is
the identity on that cell and with every diagonal operator blind to that cell.
-/

public section

open Matrix
open scoped Kronecker

namespace Quantum

/-- An operator on a single cell that is diagonal in the cell value is the database-diagonal
operator reading that cell. -/
theorem piKron_mulSingle_diagonal {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (x : X) (d : Option Y → ℂ) :
    piKron (Pi.mulSingle x (diagonal d)) = diagonal fun D : Database X Y => d (D x) := by
  ext D D'
  rw [piKron_apply]
  by_cases h : D = D'
  · subst h
    rw [Finset.prod_eq_single x (fun j _ hj => by simp [Pi.mulSingle_eq_of_ne hj])
      (by simp)]
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [diagonal_apply_ne _ h]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hjx : j = x
    · subst hjx
      simp [diagonal_apply_ne _ hj]
    · simp [Pi.mulSingle_eq_of_ne hjx, Matrix.one_apply_ne hj]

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

/-- The branch of a basis read with an arbitrary read-out sums the conjugations by the database
blocks of the answers that the read-out reports as that branch. -/
theorem branch_compressedBasisRead_eq_sum_conj (B : QReg) (x : X) {β : Type} [DecidableEq β]
    (read : X × Y → Unit → β) (c : β) :
    ((compressedRuntime X Y).run₂ .instruments (QComp.callBasis (spec := qromSpec X Y)
      () B (x, 0) read)).branch c =
    ∑ y ∈ Finset.univ.filter (fun y => read (x, y) () = c),
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ compressedBasisReadBlock x y) := by
  classical
  let E : EmulatedOracle Unit (fun _ => QReg.of (X × Y)) := compressedEmulatedOracle
  change (E.toRuntime.run₂ .instruments (QComp.callBasis (spec := qromSpec X Y)
    () B (x, 0) read)).branch c = _
  rw [E.branch_run₂_callBasis, Fintype.sum_prod_type, Finset.sum_eq_single x, Finset.sum_filter]
  · rfl
  · intro x' _ ne
    refine Finset.sum_eq_zero fun y _ => ?_
    have block : E.block () ((x', y) : X × Y) ((x, 0) : X × Y) = 0 := by
      ext db db'
      exact compressedOracle_apply_eq_zero_of_address_ne x' x y db db' ne
    simp [block]
  · simp

/-- The branch of an ordinary basis read is conjugation by the answer's database
block tensored with the identity on the held workspace. -/
theorem branch_compressedBasisRead_eq_conj (B : QReg) (x : X) (y : Y) :
    ((compressedRuntime X Y).run₂ .instruments (QComp.callBasis (spec := qromSpec X Y)
      () B (x, 0) (fun p _ => p.2))).branch y =
    MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ compressedBasisReadBlock x y) := by
  simp [branch_compressedBasisRead_eq_sum_conj, Finset.filter_eq']

/-- The database blocks of the answers of a basis read form a complete family of Kraus
operators. -/
theorem sum_conjTranspose_compressedBasisReadBlock_mul_self (x : X) :
    ∑ y : Y, (compressedBasisReadBlock x y)ᴴ * compressedBasisReadBlock x y = 1 := by
  ext db db'
  have unitary := congrFun (congrFun (conjTranspose_compressedOracle_mul_self (X := X) (Y := Y))
    ((x, 0), db)) ((x, 0), db')
  rw [Matrix.mul_apply] at unitary
  simp only [Fintype.sum_prod_type] at unitary
  rw [Finset.sum_eq_single x] at unitary
  · rw [Matrix.sum_apply]
    simp only [conjTranspose_apply, RCLike.star_def] at unitary
    simp only [Matrix.mul_apply, conjTranspose_apply, compressedBasisReadBlock_apply,
      RCLike.star_def]
    rw [unitary, Matrix.one_apply, Matrix.one_apply]
    simp
  · intro x' _ ne
    simp [compressedOracle_apply_eq_zero_of_address_ne x' x _ _ _ ne]
  · simp

private theorem compressedBasisReadBlock_mul (x : X) (y : Y)
    (M : Matrix (Database X Y) (Database X Y) ℂ) :
    compressedBasisReadBlock x y * M =
      (compressedOracle X Y * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ M)).submatrix
        (fun db => ((x, y), db)) (fun db => ((x, 0), db)) := by
  ext db db'
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

private theorem mul_compressedBasisReadBlock (x : X) (y : Y)
    (M : Matrix (Database X Y) (Database X Y) ℂ) :
    M * compressedBasisReadBlock x y =
      (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ M) * compressedOracle X Y).submatrix
        (fun db => ((x, y), db)) (fun db => ((x, 0), db)) := by
  ext db db'
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- The database block of a basis read commutes with every database operator that commutes with
the compressed oracle. -/
theorem commute_compressedBasisReadBlock (x : X) (y : Y)
    {M : Matrix (Database X Y) (Database X Y) ℂ}
    (hM : Commute (compressedOracle X Y) ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ M)) :
    Commute (compressedBasisReadBlock x y) M := by
  rw [Commute, SemiconjBy, compressedBasisReadBlock_mul, mul_compressedBasisReadBlock, hM.eq]

/-! ## A basis read acts on the read cell alone -/

/-- **A basis read acts on the read cell alone.** The database block for reading `y` at `x`
is the compression of the cell `x`, the projector onto the cell values reading as `y`, and the
compression again, all on the cell `x`. -/
theorem compressedBasisReadBlock_eq_piKron (x : X) (y : Y) :
    compressedBasisReadBlock x y = piKron (Pi.mulSingle x (cellCompress Y *
      diagonal (fun a : Option Y => if a.getD 0 = y then (1 : ℂ) else 0) * cellCompress Y)) := by
  have factor : piKron (Pi.mulSingle x (cellCompress Y *
      diagonal (fun a : Option Y => if a.getD 0 = y then (1 : ℂ) else 0) * cellCompress Y)) =
      compressAt Y x * piKron (Pi.mulSingle x
        (diagonal (fun a : Option Y => if a.getD 0 = y then (1 : ℂ) else 0))) * compressAt Y x := by
    rw [compressAt, piKron_mul, piKron_mul]
    congr 1
    funext j
    by_cases hj : j = x
    · subst hj
      simp
    · simp [Pi.mulSingle_eq_of_ne hj]
  rw [factor, piKron_mulSingle_diagonal]
  ext D D'
  rw [compressedBasisReadBlock_apply, compressedOracle_eq_controlled,
    controlled_mul_standardOracle_mul_controlled_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun D₁ _ => ?_
  rw [mul_diagonal]
  simp only [oracleEquiv_apply, Database.lookup_apply, zero_add, Prod.mk.injEq, true_and]
  by_cases h : (D₁ x).getD 0 = y
  · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero, zero_mul]

/-- The database block of a basis read commutes with every pi-tensor product that is the
identity on the read cell. -/
theorem commute_compressedBasisReadBlock_piKron (x : X) (y : Y)
    {N : X → Matrix (Option Y) (Option Y) ℂ} (hN : N x = 1) :
    Commute (compressedBasisReadBlock x y) (piKron N) := by
  rw [compressedBasisReadBlock_eq_piKron, Commute, SemiconjBy, piKron_mul, piKron_mul]
  congr 1
  funext j
  by_cases hj : j = x
  · subst hj
    simp [hN]
  · simp [Pi.mulSingle_eq_of_ne hj]

/-- The database block of a basis read commutes with every diagonal operator whose entries do not
depend on the read cell. -/
theorem commute_compressedBasisReadBlock_diagonal (x : X) (y : Y) (f : Database X Y → ℂ)
    (hf : ∀ D D' : Database X Y, (∀ j ≠ x, D j = D' j) → f D = f D') :
    Commute (compressedBasisReadBlock x y) (diagonal f) := by
  rw [Commute, SemiconjBy]
  ext D D'
  rw [mul_diagonal, diagonal_mul]
  change compressedBasisReadBlock x y D D' * f D' = f D * compressedBasisReadBlock x y D D'
  by_cases h : ∀ j ≠ x, D j = D' j
  · rw [hf D D' h, mul_comm]
  · push Not at h
    obtain ⟨j, hj, hne⟩ := h
    have hzero : compressedBasisReadBlock x y D D' = 0 := by
      rw [compressedBasisReadBlock_eq_piKron, piKron_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by
        simp [Pi.mulSingle_eq_of_ne hj, Matrix.one_apply_ne hne])
    rw [hzero, zero_mul, mul_zero]

end Quantum
