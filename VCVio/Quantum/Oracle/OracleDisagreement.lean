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
    · simp [U, V, hb, oracleUnitary_apply, agree _ hb]
  have traceP : (MatrixMap.conj P ρ).trace.re =
      ∑ b : (X × Y) × D, if b.1.1 ∈ S then (ρ b b).re else 0 := by
    rw [MatrixMap.conj_apply, Matrix.conjTranspose_diagonal_ite, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b.1.1 ∈ S <;> simp [P, hb]
  have hdiff : (oracleUnitary f - oracleUnitary g) ⊗ₖ (1 : Matrix D D ℂ) = U - V := by
    ext
    simp [U, V, sub_mul]
  rw [hdiff, ← traceP]
  exact MatrixMap.re_trace_conj_sub_le_of_support U V P (isometry f) (isometry g)
    support hρ

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [DecidableEq D] in
private theorem ofReal_trace_re_eq_sum {ρ : Matrix ((X × Y) × D) ((X × Y) × D) ℂ}
    (hρ : ρ.PosSemidef) : ENNReal.ofReal ρ.trace.re = ∑ b, ENNReal.ofReal (ρ b b).re := by
  rw [Matrix.trace, Complex.re_sum]
  exact ENNReal.ofReal_sum_of_nonneg fun b _ => (Complex.nonneg_iff.mp hρ.diag_nonneg).1

open Classical in
/-- `re_trace_oracle_disagreement_le` in extended nonnegative reals, with the diagonal of the
query state bounded by a function `d`. -/
private theorem ofReal_re_trace_oracle_disagreement_le (f g : X → Y) (S : Set X)
    (agree : ∀ x ∉ S, f x = g x) {ρ : Matrix ((X × Y) × D) ((X × Y) × D) ℂ}
    (hρ : ρ.PosSemidef) {d : (X × Y) × D → ℝ≥0∞} (hd : ∀ b, ENNReal.ofReal (ρ b b).re ≤ d b) :
    ENNReal.ofReal (MatrixMap.conj ((oracleUnitary f - oracleUnitary g) ⊗ₖ
      (1 : Matrix D D ℂ)) ρ).trace.re ≤ 4 * ∑ b, if b.1.1 ∈ S then d b else 0 := by
  refine (ENNReal.ofReal_le_ofReal (re_trace_oracle_disagreement_le f g S agree hρ)).trans ?_
  have hn (b : (X × Y) × D) : 0 ≤ if b.1.1 ∈ S then (ρ b b).re else 0 := by
    have := (Complex.nonneg_iff.mp (hρ.diag_nonneg (i := b))).1
    positivity
  rw [ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg fun b _ => hn b]
  gcongr with b
  split_ifs
  · exact hd b
  · simp

open Classical in
omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [DecidableEq D] in
/-- Weighted incidence bounds the average of the masses that a function `d` puts on the
disagreement sets. -/
private theorem sum_mul_four_mul_sum_ite_le {K : Type*} [Fintype K] (S : K → Set X)
    (weight : K → ℝ≥0∞) (density : ℝ≥0∞)
    (incidence : ∀ x, (∑ k, if x ∈ S k then weight k else 0) ≤ density)
    (d : (X × Y) × D → ℝ≥0∞) :
    ∑ k, weight k * (4 * ∑ b, if b.1.1 ∈ S k then d b else 0) ≤ 4 * density * ∑ b, d b :=
  calc
    _ = 4 * ∑ b, (∑ k, if b.1.1 ∈ S k then weight k else 0) * d b := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    _ ≤ 4 * ∑ b, density * d b := by
      gcongr with b
      exact incidence b.1.1
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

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
  rw [ofReal_trace_re_eq_sum hρ]
  refine le_trans ?_ (sum_mul_four_mul_sum_ite_le S weight density incidence _)
  gcongr with k
  exact ofReal_re_trace_oracle_disagreement_le _ _ _ (agree k) hρ fun _ => le_rfl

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
  have diagonal_le (k : K) (b : (X × Y) × D) : (ρ k b b).re ≤ (common b b).re := by
    simpa using (Complex.nonneg_iff.mp ((dominated k).diag_nonneg (i := b))).1
  have incidence (x : X) :
      (∑ k, if x ∈ S k then (Fintype.card K : ℝ≥0∞)⁻¹ else 0) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left' (Nat.cast_le_one.mpr (Finset.card_le_one.mpr ?_))
    simpa using fun k hk l hl => unique x k l hk hl
  rw [tsum_fintype, div_eq_mul_inv, ofReal_trace_re_eq_sum common_pos]
  refine le_trans ?_ (sum_mul_four_mul_sum_ite_le S _ _ incidence _)
  gcongr with k
  exact ofReal_re_trace_oracle_disagreement_le _ _ _ (agree k) (positive k)
    fun b => ENNReal.ofReal_le_ofReal (diagonal_le k b)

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
      simp only [f, Equiv.symm_apply_apply]
      rfl

end Quantum
