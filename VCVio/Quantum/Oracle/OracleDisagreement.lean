/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import QuantumFoundations.Oracle.Unitary
public import VCVio.Quantum.Comp.QueryMass
import QuantumFoundations.ForMathlib.Analysis.Matrix.Contraction
import VCVio.Quantum.Foundations.Hybrid

/-!
# Disagreement weight of one additive oracle query

The squared Kraus difference of two oracle gates is controlled by the diagonal query
weight on addresses where their tables can disagree.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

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
