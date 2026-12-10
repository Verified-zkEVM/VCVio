/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.Readout

/-!
# Diagonal of a decompressed database register

Decompressing every cell of the database register of a joint state `ρ` and reading the diagonal
at a basis database `f` gives the weight `readoutDiag ρ f`. A readout of any database predicate
`p` has trace equal to the total weight of the databases satisfying `p`
(`re_trace_conj_readoutKraus_eq_sum`). The weights are nonnegative on positive semidefinite
states (`readoutDiag_nonneg`) and sum to the trace (`sum_readoutDiag`).
-/

public section

open Matrix
open scoped Kronecker ComplexOrder

namespace Quantum

/-- The identity tensored with a diagonal matrix is diagonal, with the entry of the second
component. -/
theorem one_kronecker_diagonal {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (d : κ → ℂ) : (1 : Matrix ι ι ℂ) ⊗ₖ diagonal d = diagonal fun i : ι × κ => d i.2 := by
  ext ⟨a, f⟩ ⟨a', f'⟩
  by_cases ha : a = a' <;> by_cases hf : f = f' <;> simp [ha, hf]

variable {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq Y]

/-- The weight of a basis database `f` in the decompressed database register of `ρ`. -/
@[expose]
noncomputable def readoutDiag (ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ)
    (f : Database X Y) : ℝ :=
  (∑ a, (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressAll X Y) ρ) (a, f) (a, f)).re

/-- The readout of a database predicate has trace equal to the total weight of the databases
satisfying it. -/
theorem re_trace_conj_readoutKraus_eq_sum (p : Database X Y → Prop) [DecidablePred p]
    (ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ) :
    (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ readoutKraus p) ρ).trace.re =
      ∑ f, if p f then readoutDiag ρ f else 0 := by
  let M := MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressAll X Y) ρ
  have hsplit : (1 : Matrix A A ℂ) ⊗ₖ readoutKraus p =
      diagonal (fun i : A × Database X Y => if p i.2 then 1 else 0) *
        ((1 : Matrix A A ℂ) ⊗ₖ compressAll X Y) := by
    rw [readoutKraus, ← one_kronecker_diagonal (fun f => if p f then (1 : ℂ) else 0),
      ← mul_kronecker_mul, Matrix.one_mul]
  have hconj : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ readoutKraus p) ρ =
      diagonal (fun i : A × Database X Y => if p i.2 then 1 else 0) * M *
        (diagonal (fun i : A × Database X Y => if p i.2 then (1 : ℂ) else 0))ᴴ := by
    simp only [M, MatrixMap.conj_apply, hsplit, conjTranspose_mul, Matrix.mul_assoc]
  rw [hconj, diagonal_conjTranspose, trace, Fintype.sum_prod_type, Finset.sum_comm,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [diag_apply, mul_diagonal, diagonal_mul]
  by_cases hp : p f <;> simp [hp, readoutDiag, M, Complex.re_sum]

/-- On a positive semidefinite state, every database weight is nonnegative. -/
theorem readoutDiag_nonneg {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ}
    (hρ : ρ.PosSemidef) (f : Database X Y) : 0 ≤ readoutDiag ρ f := by
  have hM := hρ.conjTranspose_mul_mul_same ((1 : Matrix A A ℂ) ⊗ₖ compressAll X Y)ᴴ
  rw [conjTranspose_conjTranspose] at hM
  rw [readoutDiag, Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  have h := hM.diag_nonneg (i := (a, f))
  rw [MatrixMap.conj_apply]
  exact (Complex.nonneg_iff.1 h).1

/-- The database weights sum to the trace. -/
theorem sum_readoutDiag [Nonempty Y] (ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ) :
    ∑ f, readoutDiag ρ f = ρ.trace.re := by
  have hK : readoutKraus (fun _ : Database X Y => True) = compressAll X Y := by
    simp [readoutKraus]
  have h := re_trace_conj_readoutKraus_eq_sum (A := A) (fun _ => True) ρ
  simp only [hK, ite_true] at h
  rw [← h, MatrixMap.conj_apply, trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_compressAll, ← mul_kronecker_mul, Matrix.one_mul,
    compressAll_mul_self, one_kronecker_one, Matrix.one_mul]

end Quantum
