/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import QuantumFoundations.MatrixMap.Dual
public import QuantumFoundations.Oracle.Basis
public import QuantumFoundations.SubInstrument
public import VCVio.Quantum.Foundations.BranchWeight

/-!
# Completing subinstruments and substates

A subinstrument may lose trace. On input `ρ` its branches report total probability
`tr (total ρ) ≤ tr ρ`, and the deficit is the probability that the computation fails. Likewise a
substate may have trace below one. The constructions below make both deficits explicit.

* `Quantum.SubInstrument.complete op σ₀` adds the outcome `none` to `op`. Its branch prepares the
  state `σ₀` with weight equal to the trace `op` loses,
  `ρ ↦ (tr ρ - tr (op.total ρ)) • σ₀`, and the outcome `some i` is the branch `i` of `op`. When
  `σ₀` has trace one the completion is lossless (`Quantum.SubInstrument.complete_lossless`).
* `Quantum.SubState.complete ρ a₀` adjoins a flag qubit. The flag `true` carries `ρ`, and the flag
  `false` carries the basis state `a₀` with the missing weight `1 - tr ρ`. The result has trace one
  (`Quantum.SubState.complete_trace`) and its `true` block is `ρ`
  (`Quantum.SubState.complete_restrict_true`).

The loss branch is a measure-and-prepare map `ρ ↦ tr (M ρ) • σ`
(`Quantum.MatrixMap.measurePrepare`) for the effect `M = 1 - dual (op.total) 1`, which is positive
semidefinite because the total map is trace nonincreasing. Such maps are completely positive
whenever `M` and `σ` are positive semidefinite (`Quantum.MatrixMap.isCP_measurePrepare`): the
Choi matrix is `σ ⊗ Mᵀ`.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace Quantum

variable {A B : Type*} [Fintype A] [Fintype B] {α : Type*}

/-! ## Measure-and-prepare maps -/

namespace MatrixMap

/-- The measure-and-prepare map `ρ ↦ tr (M ρ) • σ`: it measures the effect `M` and prepares `σ`
with the resulting weight. -/
@[expose] def measurePrepare (M : Matrix A A ℂ) (σ : Matrix B B ℂ) : MatrixMap A B where
  toFun ρ := (M * ρ).trace • σ
  map_add' ρ ρ' := by simp [Matrix.mul_add, Matrix.trace_add, add_smul]
  map_smul' c ρ := by simp [Matrix.mul_smul, Matrix.trace_smul, smul_smul]

omit [Fintype B] in
/-- The measure-and-prepare map scales `σ` by `tr (M ρ)`. -/
@[simp]
theorem measurePrepare_apply (M : Matrix A A ℂ) (σ : Matrix B B ℂ) (ρ : Matrix A A ℂ) :
    measurePrepare M σ ρ = (M * ρ).trace • σ :=
  rfl

omit [Fintype B] in
/-- A measure-and-prepare map with a positive semidefinite effect and a positive semidefinite
prepared matrix is completely positive. Its Choi matrix is `σ ⊗ Mᵀ`. -/
theorem isCP_measurePrepare [Finite B] {M : Matrix A A ℂ} {σ : Matrix B B ℂ} (hM : M.PosSemidef)
    (hσ : σ.PosSemidef) : (measurePrepare M σ).IsCP := by
  classical
  let _ := Fintype.ofFinite B
  rw [isCP_iff_posSemidef_choi]
  have hchoi : choi (measurePrepare M σ) = σ ⊗ₖ Mᵀ := by
    ext ⟨b, a⟩ ⟨b', a'⟩
    simp [Matrix.trace_mul_single, Matrix.kroneckerMap_apply, mul_comm]
  rw [hchoi]
  exact hσ.kronecker hM.transpose

end MatrixMap

/-! ## Completing a subinstrument -/

namespace SubInstrument

/-- The trace that `op` loses on its input, `ρ ↦ tr ρ - tr (op.total ρ)`, as a linear
functional. On positive semidefinite inputs it is the probability that `op` fails. -/
@[expose] noncomputable def lossFunctional (op : SubInstrument A B α) : Matrix A A ℂ →ₗ[ℂ] ℂ :=
  Matrix.traceLinearMap A ℂ ℂ - Matrix.traceLinearMap B ℂ ℂ ∘ₗ op.total

/-- The loss functional is the input trace minus the trace after the total map. -/
@[simp]
theorem lossFunctional_apply (op : SubInstrument A B α) (ρ : Matrix A A ℂ) :
    op.lossFunctional ρ = ρ.trace - (op.total ρ).trace :=
  rfl

/-- The branch that prepares `σ₀` with the weight that `op` loses. -/
@[expose]
noncomputable def lossBranch (op : SubInstrument A B α) (σ₀ : SubState B) : MatrixMap A B :=
  op.lossFunctional.smulRight σ₀.matrix

/-- The loss branch scales `σ₀` by the trace that `op` loses on `ρ`. -/
@[simp]
theorem lossBranch_apply (op : SubInstrument A B α) (σ₀ : SubState B) (ρ : Matrix A A ℂ) :
    op.lossBranch σ₀ ρ = (ρ.trace - (op.total ρ).trace) • σ₀.matrix :=
  rfl

/-- The loss branch measures the effect `1 - dual (op.total) 1` and prepares `σ₀`. -/
theorem lossBranch_eq_measurePrepare [DecidableEq A] [DecidableEq B] (op : SubInstrument A B α)
    (σ₀ : SubState B) :
    op.lossBranch σ₀ = MatrixMap.measurePrepare (1 - MatrixMap.dual op.total 1) σ₀.matrix := by
  ext1 ρ
  rw [lossBranch_apply, MatrixMap.measurePrepare_apply, Matrix.sub_mul, Matrix.trace_sub,
    MatrixMap.trace_dual_mul, Matrix.one_mul, Matrix.one_mul]

/-- The loss branch is completely positive. -/
theorem isCP_lossBranch (op : SubInstrument A B α) (σ₀ : SubState B) :
    (op.lossBranch σ₀).IsCP := by
  classical
  rw [lossBranch_eq_measurePrepare]
  exact MatrixMap.isCP_measurePrepare
    ((DSubInstrument.isCP_total op).isTNI_iff_dual_one.mp (DSubInstrument.isTNI_total op))
    σ₀.posSemidef

/-- On a positive semidefinite input the trace that `op` loses is a nonnegative real number. -/
theorem re_lossFunctional_nonneg (op : SubInstrument A B α) {ρ : Matrix A A ℂ}
    (hρ : ρ.PosSemidef) : 0 ≤ (op.lossFunctional ρ).re := by
  rw [lossFunctional_apply, Complex.sub_re, sub_nonneg]
  exact DSubInstrument.isTNI_total op ρ hρ

/-- A lossless subinstrument loses no trace. -/
theorem lossBranch_eq_zero_of_lossless {op : SubInstrument A B α} (hop : op.Lossless)
    (σ₀ : SubState B) : op.lossBranch σ₀ = 0 := by
  ext1 ρ
  rw [lossBranch_apply, (DSubInstrument.lossless_iff_isTP_total op).mp hop ρ, sub_self,
    zero_smul, LinearMap.zero_apply]

/-- The branches of the completion: `none` prepares `σ₀` with the lost weight, and `some i` is
the branch `i` of `op`. -/
@[expose] noncomputable def completeBranch (op : SubInstrument A B α) (σ₀ : SubState B) :
    Option α → MatrixMap A B
  | none => op.lossBranch σ₀
  | some i => op.branch i

/-- The completion of `op` by `σ₀`: the outcome `some i` runs the branch `i` of `op`, and the
new outcome `none` prepares `σ₀` with the weight `tr ρ - tr (op.total ρ)` that `op` loses. When
`σ₀` has trace one, the completion is lossless (`complete_lossless`). -/
@[expose] noncomputable def complete (op : SubInstrument A B α) (σ₀ : SubState B) :
    SubInstrument A B (Option α) where
  branch := completeBranch op σ₀
  isCP_branch
    | none => op.isCP_lossBranch σ₀
    | some i => op.isCP_branch i
  trace_le s ρ hρ := by
    classical
    have hnn : ∀ o, 0 ≤ (completeBranch op σ₀ o ρ).trace.re := fun
      | none => (Complex.nonneg_iff.mp ((op.isCP_lossBranch σ₀).posSemidef hρ).trace_nonneg).1
      | some i => op.trace_re_branch_apply_nonneg i hρ
    have hσ := Complex.nonneg_iff.mp σ₀.posSemidef.trace_nonneg
    have hsome : ∑ i ∈ s.eraseNone, (op.branch i ρ).trace.re ≤ (op.total ρ).trace.re := by
      rw [DSubInstrument.trace_re_total_apply]
      exact (op.isCPTNIFamily.summable_trace_re_apply hρ).sum_le_tsum _
        fun i _ ↦ op.trace_re_branch_apply_nonneg i hρ
    have hnone : (completeBranch op σ₀ none ρ).trace.re ≤ ρ.trace.re - (op.total ρ).trace.re := by
      rw [completeBranch, lossBranch_apply, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        ← hσ.2, mul_zero, sub_zero, ← Complex.sub_re, ← lossFunctional_apply]
      exact mul_le_of_le_one_right (op.re_lossFunctional_nonneg hρ) σ₀.trace_re_le_one
    calc ∑ o ∈ s, (completeBranch op σ₀ o ρ).trace.re
        ≤ ∑ o ∈ Finset.insertNone s.eraseNone, (completeBranch op σ₀ o ρ).trace.re := by
          rw [Finset.insertNone_eraseNone]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _)
            fun o _ _ ↦ hnn o
      _ = (completeBranch op σ₀ none ρ).trace.re +
            ∑ i ∈ s.eraseNone, (op.branch i ρ).trace.re := Finset.sum_insertNone _ _
      _ ≤ ρ.trace.re := by linarith

/-- The outcome `some i` of the completion is the branch `i` of `op`. -/
@[simp]
theorem complete_branch_some (op : SubInstrument A B α) (σ₀ : SubState B) (i : α) :
    (op.complete σ₀).branch (some i) = op.branch i :=
  rfl

/-- Completing an instrument preserves the unnormalized state of every original outcome. -/
@[simp]
theorem complete_post_some (op : SubInstrument A B α) (σ₀ : SubState B) (ρ : SubState A)
    (i : α) : (op.complete σ₀).post ρ (some i) = op.post ρ i := by
  apply SubState.ext
  rw [DSubInstrument.matrix_post, complete_branch_some]
  rfl

/-- The outcome `none` of the completion prepares `σ₀` with the weight that `op` loses. -/
@[simp]
theorem complete_branch_none (op : SubInstrument A B α) (σ₀ : SubState B) :
    (op.complete σ₀).branch none = op.lossBranch σ₀ :=
  rfl

/-- The completion of `op` by a trace-one state is lossless. -/
theorem complete_lossless (op : SubInstrument A B α) (σ₀ : SubState B)
    (h : σ₀.matrix.trace = 1) : (op.complete σ₀).Lossless := by
  classical
  intro ρ
  have hs := (op.complete σ₀).isCPTNIFamily.summable_trace_apply ρ
  rw [(op.complete σ₀).isCPTNIFamily.familyTrace_apply, hs.tsum_eq_add_tsum_ite none]
  have hsome : ∑' o, (if o = none then 0 else ((op.complete σ₀).branch o ρ).trace) =
      ∑' i, (op.branch i ρ).trace := by
    rw [← Option.some_injective α |>.tsum_eq]
    · rfl
    · intro o ho
      cases o with
      | none => simp at ho
      | some i => exact ⟨i, rfl⟩
  rw [hsome, ← DSubInstrument.trace_total_apply, complete_branch_none, lossBranch_apply,
    Matrix.trace_smul, h, smul_eq_mul, mul_one, sub_add_cancel]

/-- Completing a lossless subinstrument only adds an outcome that never occurs. -/
theorem complete_branch_none_of_lossless {op : SubInstrument A B α} (hop : op.Lossless)
    (σ₀ : SubState B) : (op.complete σ₀).branch none = 0 :=
  op.lossBranch_eq_zero_of_lossless hop σ₀

open scoped ENNReal in
/-- Assigning weight zero to the extra outcome preserves every weighted sum over
the original branches, including the accepted mass of any event. -/
theorem branchWeight_complete (op : SubInstrument A B α) (σ₀ : SubState B)
    (w : α → Matrix B B ℂ → ℝ≥0∞) (ρ : Matrix A A ℂ) :
    (op.complete σ₀).branchWeight (fun r m => r.elim 0 (fun i => w i m)) ρ =
      op.branchWeight w ρ := by
  rw [DSubInstrument.branchWeight_eq_tsum, DSubInstrument.branchWeight_eq_tsum,
    ← Option.some_injective α |>.tsum_eq]
  · rfl
  · intro o ho
    cases o with
    | none => simp at ho
    | some i => exact ⟨i, rfl⟩

end SubInstrument

/-! ## Completing a substate -/

namespace SubState

variable [DecidableEq A]

/-- The completion of `ρ` by a flag: `ρ ⊗ |true⟩⟨true| + (1 - tr ρ) |a₀, false⟩⟨a₀, false|`.
The flag `true` carries `ρ`, and the flag `false` carries the basis state `a₀` with the weight
`1 - tr ρ` that `ρ` is missing. -/
@[expose] noncomputable def complete (ρ : SubState A) (a₀ : A) : SubState (A × Bool) where
  matrix := ρ.matrix ⊗ₖ Matrix.single true true 1 +
    ((1 - ρ.matrix.trace.re : ℝ) : ℂ) • Matrix.single (a₀, false) (a₀, false) 1
  posSemidef :=
    (ρ.posSemidef.kronecker (SubState.basis true).posSemidef).add
      ((SubState.basis (a₀, false)).posSemidef.smul
        (Complex.zero_le_real.mpr (sub_nonneg.mpr ρ.trace_re_le_one)))
  trace_re_le_one := by
    simp [Matrix.trace_add, Matrix.trace_kronecker]

/-- The matrix of the completion. -/
theorem matrix_complete (ρ : SubState A) (a₀ : A) :
    (ρ.complete a₀).matrix = ρ.matrix ⊗ₖ Matrix.single true true 1 +
      ((1 - ρ.matrix.trace.re : ℝ) : ℂ) • Matrix.single (a₀, false) (a₀, false) 1 :=
  rfl

/-- The completion of a substate has trace one. -/
theorem complete_trace (ρ : SubState A) (a₀ : A) : (ρ.complete a₀).matrix.trace = 1 := by
  have h := Complex.nonneg_iff.mp ρ.posSemidef.trace_nonneg
  rw [matrix_complete, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_smul]
  apply Complex.ext <;> simp [← h.2]

/-- The `true` block of the completion is the original substate. -/
theorem complete_restrict_true (ρ : SubState A) (a₀ : A) :
    (ρ.complete a₀).matrix.submatrix (·, true) (·, true) = ρ.matrix := by
  ext a a'
  simp [matrix_complete]

/-- The `false` block of the completion is the basis state `a₀` with weight `1 - tr ρ`. -/
theorem complete_restrict_false (ρ : SubState A) (a₀ : A) :
    (ρ.complete a₀).matrix.submatrix (·, false) (·, false) =
      ((1 - ρ.matrix.trace.re : ℝ) : ℂ) • Matrix.single a₀ a₀ 1 := by
  ext a a'
  simp [matrix_complete, Matrix.single_apply]

end SubState

end Quantum
