/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import QuantumFoundations.Oracle.Unitary
public import VCVio.Quantum.Comp.QueryMass
import QuantumFoundations.ForMathlib.Analysis.Matrix.Contraction
import VCVio.Quantum.Foundations.TraceComparison

/-!
# Disagreement weight of one additive oracle query

The squared Kraus difference of two oracle gates is controlled by the diagonal query
weight on addresses where their tables can disagree. For a uniformly sampled key,
address incidence bounds the average over key-dependent query states dominated by a
common incoming state.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker ENNReal

namespace Quantum

variable {X Y D : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype D] [DecidableEq D]

open Classical in
/-- A change of table supported on `S` has squared Kraus difference at most four times
the input weight on `S`, including the answer register and any spectators. -/
theorem re_trace_oracle_disagreement_le (f g : X → Y) (S : Set X)
    (agree : ∀ x ∉ S, f x = g x)
    {ρ : Matrix ((X × Y) × D) ((X × Y) × D) ℂ} (hρ : ρ.PosSemidef) :
    (MatrixMap.conj ((oracleUnitary f - oracleUnitary g) ⊗ₖ
      (1 : Matrix D D ℂ)) ρ).trace.re ≤
      4 * ∑ b : (X × Y) × D, if b.1.1 ∈ S then (ρ b b).re else 0 := by
  classical
  let U := oracleUnitary f ⊗ₖ (1 : Matrix D D ℂ)
  let V := oracleUnitary g ⊗ₖ (1 : Matrix D D ℂ)
  let P := Matrix.diagonal fun b : (X × Y) × D => if b.1.1 ∈ S then (1 : ℂ) else 0
  have isometry (H : X → Y) :
      (oracleUnitary H ⊗ₖ (1 : Matrix D D ℂ))ᴴ *
        (oracleUnitary H ⊗ₖ (1 : Matrix D D ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      conjTranspose_oracleUnitary_mul_self, Matrix.one_mul, one_kronecker_one]
  have support : U - V = (U - V) * P := by
    ext a b
    rw [Matrix.mul_diagonal]
    by_cases hb : b.1.1 ∈ S
    · simp [hb]
    · simp [U, V, hb, oracleUnitary_apply, agree _ hb, kroneckerMap_apply]
  have traceP : (MatrixMap.conj P ρ).trace.re =
      ∑ b : (X × Y) × D, if b.1.1 ∈ S then (ρ b b).re else 0 := by
    rw [MatrixMap.conj_apply, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [P]
    rw [Matrix.conjTranspose_diagonal_ite, Matrix.diag_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    by_cases hb : b.1.1 ∈ S <;> simp [hb]
  have hdiff : (oracleUnitary f - oracleUnitary g) ⊗ₖ (1 : Matrix D D ℂ) = U - V := by
    ext a b
    simp [U, V, kroneckerMap_apply, sub_mul]
  rw [hdiff, ← traceP]
  change (MatrixMap.conj (U - V) ρ).trace.re ≤ 4 * (MatrixMap.conj P ρ).trace.re
  exact MatrixMap.re_trace_conj_sub_le_of_support U V P (isometry f) (isometry g)
    support hρ

open Classical in
/-- For a common query state, the average squared Kraus difference is bounded by four
times the largest weighted address incidence and the incoming trace. The weights
may be subnormalized, and the disagreement sets may overlap. -/
theorem sum_mul_oracle_disagreement_le {K : Type*} [Fintype K]
    (f g : K → X → Y) (S : K → Set X) (weight : K → ℝ≥0∞) (density : ℝ≥0∞)
    (agree : ∀ k x, x ∉ S k → f k x = g k x)
    (incidence : ∀ x, (∑ k, if x ∈ S k then weight k else 0) ≤ density)
    {ρ : Matrix ((X × Y) × D) ((X × Y) × D) ℂ} (hρ : ρ.PosSemidef) :
    (∑ k, weight k * ENNReal.ofReal
      (MatrixMap.conj ((oracleUnitary (f k) - oracleUnitary (g k)) ⊗ₖ
        (1 : Matrix D D ℂ)) ρ).trace.re) ≤
      4 * density * ENNReal.ofReal ρ.trace.re := by
  classical
  have diagonal_nonneg (b : (X × Y) × D) : 0 ≤ (ρ b b).re :=
    (Complex.nonneg_iff.mp (hρ.diag_nonneg (i := b))).1
  let diagonal := fun b : (X × Y) × D => ENNReal.ofReal (ρ b b).re
  have trace_eq : ENNReal.ofReal ρ.trace.re = ∑ b, diagonal b := by
    rw [Matrix.trace, Complex.re_sum, ENNReal.ofReal_sum_of_nonneg]
    · rfl
    · exact fun b _ => diagonal_nonneg b
  have bound (k : K) :
      ENNReal.ofReal (MatrixMap.conj ((oracleUnitary (f k) - oracleUnitary (g k)) ⊗ₖ
        (1 : Matrix D D ℂ)) ρ).trace.re ≤
        4 * ∑ b, if b.1.1 ∈ S k then diagonal b else 0 := by
    apply (ENNReal.ofReal_le_ofReal (re_trace_oracle_disagreement_le _ _ _ (agree k) hρ)).trans
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_sum_of_nonneg]
    · gcongr with b
      split <;> simp_all [diagonal]
    · intro b _
      split
      · exact diagonal_nonneg b
      · rfl
  calc
    _ ≤ ∑ k, weight k * (4 * ∑ b, if b.1.1 ∈ S k then diagonal b else 0) :=
      Finset.sum_le_sum fun k _ => mul_le_mul le_rfl (bound k) bot_le bot_le
    _ = 4 * ∑ b : (X × Y) × D, (∑ k, if b.1.1 ∈ S k then weight k else 0) * diagonal b := by
      have distribute (k : K) :
          weight k * (4 * ∑ b, if b.1.1 ∈ S k then diagonal b else 0) =
            4 * ∑ b, weight k * (if b.1.1 ∈ S k then diagonal b else 0) := by
        rw [mul_left_comm (weight k), Finset.mul_sum]
      simp_rw [distribute]
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply congrArg (fun t : ℝ≥0∞ => 4 * t)
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      split <;> simp
    _ ≤ _ := by
      rw [trace_eq, mul_assoc]
      gcongr
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => mul_le_mul (incidence b.1.1) le_rfl bot_le bot_le

open Classical in
/-- The mean squared difference is at most four times the common query trace divided
by the key-space cardinality. Each address is in at most one support, and each
key's incoming state is dominated by the common state in positive semidefinite order. -/
theorem uniform_oracle_disagreement_le {K : Type*} [Fintype K]
    (f g : K → X → Y) (S : K → Set X)
    (agree : ∀ k x, x ∉ S k → f k x = g k x)
    (unique : ∀ x k l, x ∈ S k → x ∈ S l → k = l)
    (ρ : K → Matrix ((X × Y) × D) ((X × Y) × D) ℂ)
    (common : Matrix ((X × Y) × D) ((X × Y) × D) ℂ) (common_pos : common.PosSemidef)
    (positive : ∀ k, (ρ k).PosSemidef) (dominated : ∀ k, (common - ρ k).PosSemidef) :
    (∑' k, (Fintype.card K : ℝ≥0∞)⁻¹ * ENNReal.ofReal
      (MatrixMap.conj ((oracleUnitary (f k) - oracleUnitary (g k)) ⊗ₖ
        (1 : Matrix D D ℂ)) (ρ k)).trace.re) ≤
      4 / Fintype.card K * ENNReal.ofReal common.trace.re := by
  classical
  have diagonal_le (k : K) (b : (X × Y) × D) : (ρ k b b).re ≤ (common b b).re := by
    have h := (Complex.nonneg_iff.mp ((dominated k).diag_nonneg (i := b))).1
    simpa only [Matrix.sub_apply, Complex.sub_re, sub_nonneg] using h
  have sum_le :
      (∑ k, (MatrixMap.conj ((oracleUnitary (f k) - oracleUnitary (g k)) ⊗ₖ
        (1 : Matrix D D ℂ)) (ρ k)).trace.re) ≤ 4 * common.trace.re := by
    calc
      _ ≤ ∑ k, 4 * ∑ b : (X × Y) × D, if b.1.1 ∈ S k then (common b b).re else 0 := by
        refine Finset.sum_le_sum fun k _ =>
          (re_trace_oracle_disagreement_le _ _ _ (agree k) (positive k)).trans ?_
        gcongr with b
        split
        · exact diagonal_le k b
        · rfl
      _ = 4 * ∑ b : (X × Y) × D, ∑ k, if b.1.1 ∈ S k then (common b b).re else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 4 * common.trace.re := by
        rw [Matrix.trace, Complex.re_sum]
        gcongr with b
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right
          (show ((Finset.univ.filter fun k => b.1.1 ∈ S k).card : ℝ) ≤ 1 by
            exact_mod_cast Finset.card_le_one.mpr (fun k hk l hl =>
              unique b.1.1 k l (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2))
          ((Complex.nonneg_iff.mp (common_pos.diag_nonneg (i := b))).1)).trans_eq (one_mul _)
  rw [ENNReal.tsum_mul_left, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg]
  · have bound := ENNReal.ofReal_le_ofReal sum_le
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat] at bound
    rw [div_eq_mul_inv, mul_comm 4, mul_assoc]
    exact mul_le_mul le_rfl bound bot_le bot_le
  · intro k _
    exact ((positive k).mul_mul_conjTranspose_same _).trace_re_nonneg

open Classical in
/-- Taking the port marginal preserves every diagonal sum selected by a predicate
on the joint port input and runtime registers. -/
theorem QuantumRuntime.sum_diag_callInput_indicator
    {A J E D : Type*} [Fintype A] [Fintype J] [Fintype E] [Fintype D]
    [DecidableEq A] [DecidableEq J] [DecidableEq E] [DecidableEq D]
    (e : A ≃ J × E) (S : Set (J × D))
    (ρ : Matrix (A × D) (A × D) ℂ) :
    (∑ b : J × D, if b ∈ S then (callInput e D ρ b b).re else 0) =
      ∑ a : A × D, if ((e a.1).1, a.2) ∈ S then (ρ a a).re else 0 := by
  let f : (J × D) × E → ℝ := fun b =>
    if b.1 ∈ S then (ρ ((queryEquivIn e D).symm b) ((queryEquivIn e D).symm b)).re else 0
  calc
    _ = ∑ b, f b := by
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [callInput, LinearMap.comp_apply, MatrixMap.traceRight_apply,
        SubInstrument.relabel_branch_apply, Complex.re_sum]
      by_cases hb : b ∈ S <;> simp [f, hb]
    _ = ∑ a, f ((queryEquivIn e D) a) := ((queryEquivIn e D).sum_comp f).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [f]
      rw [Equiv.symm_apply_apply, queryEquivIn_apply]

end Quantum
