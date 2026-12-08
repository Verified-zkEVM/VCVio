/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Comp.QueryMass
public import QuantumFoundations.SubInstrument.Relabel
public import QuantumFoundations.MatrixMap.Norm

/-!
# Weights of selected rows of a call input

A predicate on the basis of a register selects a block of rows. The *row weight* of a joint
state is the trace of the state compressed to that block, `tr ((P ⊗ 1) ρ (P ⊗ 1))` for the
diagonal projector `P` onto the selected rows. On the input of a call it is the index mass of
`Quantum.QuantumRuntime.indexMassAt` with the block operator `rowProjector p`, for instance the
weight of a query on the inputs whose address lies in a mask.

## Main definitions

* `Quantum.QuantumRuntime.rowProjector p`: the diagonal projector onto the rows satisfying `p`.
* `Quantum.QuantumRuntime.rowWeight p ρ`: the weight of `ρ` on those rows of its first register.

## Main statements

* `isStarProjection_rowProjector_kronecker_one`: a row projector beside the identity is an
  orthogonal projection, and `one_sub_rowProjector_kronecker_one`: its complement selects the
  complementary rows.
* `rowWeight_eq_sum`: the row weight is the sum of the selected diagonal entries.
* `rowWeight_le_trace`: it is at most the trace, and `rowWeight_tsum`: it is additive on summable
  families of positive semidefinite states.
* `rowWeight_callInput`: on a call input it is the weight of the program state on the rows that
  the port relabelling sends to the selected rows.
* `rowWeight_relabel_frame` and `rowWeight_frame_ofIsometry`: transport along relabellings and
  along isometries that respect the selection.
* `rowWeight_conj_le_of_commute`: a contraction commuting with the row projector does not
  increase the row weight; `re_trace_conj_conj_le_of_commute` is the underlying fact for any
  operator `P` in place of the row projector.
-/

public section

open Matrix
open scoped ENNReal ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace Quantum

namespace QuantumRuntime

variable {J W : Type*} [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]

/-- The diagonal projector onto the basis rows of a register selected by a predicate. -/
@[expose]
noncomputable def rowProjector (p : J → Prop) [DecidablePred p] : Matrix J J ℂ :=
  diagonal fun j => if p j then 1 else 0

/-- A row projector beside the identity is an orthogonal projection. -/
theorem isStarProjection_rowProjector_kronecker_one (p : J → Prop) [DecidablePred p] :
    IsStarProjection (rowProjector p ⊗ₖ (1 : Matrix W W ℂ)) := by
  refine ⟨?_, ?_⟩
  · change _ * _ = _
    rw [← mul_kronecker_mul, Matrix.one_mul, rowProjector, diagonal_mul_diagonal]
    congr 2
    funext j
    split_ifs <;> simp_all
  · change star _ = _
    rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, rowProjector,
      diagonal_conjTranspose]
    congr 2
    funext j
    split_ifs <;> simp_all

omit [Fintype J] [Fintype W] in
/-- The complement of a row projector beside the identity selects the complementary rows. -/
theorem one_sub_rowProjector_kronecker_one (p : J → Prop) [DecidablePred p] :
    1 - rowProjector p ⊗ₖ (1 : Matrix W W ℂ) = rowProjector (fun j => ¬ p j) ⊗ₖ 1 := by
  ext ⟨j, w⟩ ⟨j', w'⟩
  obtain rfl | hj := eq_or_ne j j'
  · by_cases hp : p j <;> simp [rowProjector, Matrix.one_apply, hp]
  · simp [rowProjector, Matrix.one_apply, hj]

/-- The weight of a joint state on the rows of its first register selected by a predicate: the
trace of `(P ⊗ 1) ρ (P ⊗ 1)` for the row projector `P`. On the input of a call this is the index
mass of `indexMassAt` with the block operator `rowProjector p`. -/
@[expose]
noncomputable def rowWeight (p : J → Prop) [DecidablePred p]
    (ρ : Matrix (J × W) (J × W) ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (MatrixMap.conj (rowProjector p ⊗ₖ (1 : Matrix W W ℂ)) ρ).trace.re

/-- The row weight is the sum of the selected diagonal entries. -/
theorem rowWeight_eq_sum (p : J → Prop) [DecidablePred p] (ρ : Matrix (J × W) (J × W) ℂ) :
    rowWeight p ρ = ENNReal.ofReal (∑ j, if p j.1 then (ρ j j).re else 0) := by
  rw [rowWeight, MatrixMap.trace_conj_apply, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, rowProjector, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one, diagonal_kronecker_diagonal]
  congr 1
  simp only [Matrix.trace, diag_apply, diagonal_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h <;> simp [h]

/-- The row weight is additive on summable families of positive semidefinite states. -/
theorem rowWeight_tsum (p : J → Prop) [DecidablePred p] {ι : Type*}
    {g : ι → Matrix (J × W) (J × W) ℂ} (hg : Summable g) (hpos : ∀ b, (g b).PosSemidef) :
    rowWeight p (∑' b, g b) = ∑' b, rowWeight p (g b) := by
  simp only [rowWeight]
  exact (MatrixMap.isCP_conj _).ofReal_trace_re_tsum hg hpos

/-- A row weight is at most the trace of a positive semidefinite state. -/
theorem rowWeight_le_trace (p : J → Prop) [DecidablePred p] {ρ : Matrix (J × W) (J × W) ℂ}
    (positive : ρ.PosSemidef) : rowWeight p ρ ≤ ENNReal.ofReal ρ.trace.re := by
  rw [rowWeight_eq_sum]
  apply ENNReal.ofReal_le_ofReal
  simp only [Matrix.trace, diag_apply, Complex.re_sum]
  exact Finset.sum_le_sum fun j _ => by
    split_ifs
    · exact le_rfl
    · exact (Complex.nonneg_iff.mp (positive.diag_nonneg (i := j))).1

/-- Row weights grow with the selected rows on a positive semidefinite state. -/
theorem rowWeight_mono {p r : J → Prop} [DecidablePred p] [DecidablePred r]
    (hpr : ∀ j, p j → r j) {ρ : Matrix (J × W) (J × W) ℂ} (positive : ρ.PosSemidef) :
    rowWeight p ρ ≤ rowWeight r ρ := by
  rw [rowWeight_eq_sum, rowWeight_eq_sum]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ => ?_)
  by_cases hp : p j.1
  · simp [hp, hpr _ hp]
  · rw [ite_eq_right_iff.mpr fun h => (hp h).elim]
    split_ifs
    · exact (Complex.nonneg_iff.mp (positive.diag_nonneg (i := j))).1
    · exact le_rfl

/-- The weight of a call input on selected port rows is the weight of the program state on the
rows that the port relabelling sends there. -/
theorem rowWeight_callInput {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E]
    [DecidableEq E] (ℓ : A ≃ J × E) (p : J → Prop) [DecidablePred p]
    (ρ : Matrix (A × W) (A × W) ℂ) :
    rowWeight p (callInput ℓ W ρ) = rowWeight (fun a => p (ℓ a).1) ρ := by
  rw [rowWeight_eq_sum, rowWeight_eq_sum]
  congr 1
  rw [← (queryEquivIn ℓ W).symm.sum_comp
    (fun a : A × W => if p (ℓ a.1).1 then (ρ a a).re else 0), Fintype.sum_prod_type (α₂ := E)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [callInput, LinearMap.comp_apply, MatrixMap.traceRight_apply,
    SubInstrument.relabel_branch_apply, submatrix_apply, Complex.re_sum]
  split_ifs with h <;> simp [queryEquivIn, h]

/-- A relabelling of the first register moves the selected rows along the bijection. -/
theorem rowWeight_relabel_frame {A : Type*} [Fintype A] [DecidableEq A] (e : A ≃ J)
    (p : J → Prop) [DecidablePred p] (ρ : Matrix (A × W) (A × W) ℂ) :
    rowWeight p (((SubInstrument.relabel e).frame W).branch () ρ) =
      rowWeight (fun a => p (e a)) ρ := by
  rw [SubInstrument.frame_relabel, SubInstrument.relabel_branch_apply, rowWeight_eq_sum,
    rowWeight_eq_sum]
  congr 1
  rw [← (e.prodCongr (Equiv.refl W)).sum_comp]
  simp [Prod.map]

/-- An isometry whose nonzero entries join selected rows only to selected columns, and
unselected rows only to unselected columns, preserves the selected weight. -/
theorem rowWeight_frame_ofIsometry {K : Type*} [Fintype K] [DecidableEq K] (V : Matrix K J ℂ)
    (isometry : Vᴴ * V = 1)
    (p : K → Prop) [DecidablePred p] (q : J → Prop) [DecidablePred q]
    (support : ∀ i j, V i j ≠ 0 → (p i ↔ q j)) (ρ : Matrix (J × W) (J × W) ℂ) :
    rowWeight p (((SubInstrument.ofIsometry V isometry).frame W).branch () ρ) =
      rowWeight q ρ := by
  have intertwine : rowProjector p * V = V * rowProjector q := by
    ext i j
    rw [rowProjector, rowProjector, diagonal_mul, mul_diagonal]
    by_cases h : V i j = 0
    · simp [h]
    · simp [support i j h]
  have lifted : (rowProjector p ⊗ₖ (1 : Matrix W W ℂ)) * (V ⊗ₖ (1 : Matrix W W ℂ)) =
      (V ⊗ₖ (1 : Matrix W W ℂ)) * (rowProjector q ⊗ₖ (1 : Matrix W W ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, intertwine]
  have preserve : (V ⊗ₖ (1 : Matrix W W ℂ))ᴴ * (V ⊗ₖ (1 : Matrix W W ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, isometry,
      Matrix.one_mul, one_kronecker_one]
  rw [rowWeight, rowWeight, DSubInstrument.branch_frame_apply,
    SubInstrument.branch_ofIsometry_apply, MatrixMap.amplify_conj, ← LinearMap.comp_apply,
    ← MatrixMap.conj_mul, lifted, MatrixMap.conj_mul, LinearMap.comp_apply,
    MatrixMap.trace_conj_apply (V ⊗ₖ (1 : Matrix W W ℂ)), preserve, Matrix.one_mul]

/-- A contraction commuting with `P` does not increase the weight through `P`. -/
theorem re_trace_conj_conj_le_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {P M : Matrix n n ℂ} (hM : ‖M‖ ≤ 1) (hPM : Commute P M) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) :
    (MatrixMap.conj P (MatrixMap.conj M σ)).trace.re ≤ (MatrixMap.conj P σ).trace.re := by
  rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul, hPM.eq, MatrixMap.conj_mul,
    LinearMap.comp_apply]
  have hτ := hσ.mul_mul_conjTranspose_same P
  rw [← MatrixMap.conj_apply] at hτ
  refine (MatrixMap.re_trace_conj_le M hτ).trans ?_
  have h0 := hτ.trace_re_nonneg
  have : ‖M‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg M]
  nlinarith

/-- A contraction commuting with a row projector does not increase the row weight. -/
theorem rowWeight_conj_le_of_commute (p : J → Prop) [DecidablePred p]
    (M : Matrix (J × W) (J × W) ℂ) (hM : ‖M‖ ≤ 1)
    (hpM : Commute (rowProjector p ⊗ₖ (1 : Matrix W W ℂ)) M) {σ : Matrix (J × W) (J × W) ℂ}
    (hσ : σ.PosSemidef) : rowWeight p (MatrixMap.conj M σ) ≤ rowWeight p σ := by
  simp only [rowWeight]
  exact ENNReal.ofReal_le_ofReal (re_trace_conj_conj_le_of_commute hM hpM hσ)

end QuantumRuntime

end Quantum
