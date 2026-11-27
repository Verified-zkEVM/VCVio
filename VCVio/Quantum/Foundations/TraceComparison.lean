/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import QuantumFoundations.MatrixMap.Norm
import Mathlib.Analysis.Matrix.Order
import QuantumFoundations.ForMathlib.Analysis.Matrix.PosSemidef

/-!
# Lifting vector comparisons to positive semidefinite matrices

Comparisons of squared vector norms extend to conjugation traces on a mixed
input of arbitrary trace.
-/

public section

open Matrix
open scoped ENNReal MatrixOrder ComplexOrder

namespace Quantum.MatrixMap

universe u

private theorem exists_conj_trace_sum {A : Type u} [Fintype A]
    {ρ : Matrix A A ℂ} (positive : ρ.PosSemidef) :
    ∃ ket : A → A → ℂ, ∀ {V : Type u} [Fintype V] (K : Matrix V A ℂ),
      ENNReal.ofReal (conj K ρ).trace.re =
        ∑' j, ENNReal.ofReal (∑ a, ‖(K *ᵥ ket j) a‖ ^ 2) := by
  classical
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp positive.nonneg
  let ket (j a : A) : ℂ := star (T j a)
  have sum_eq : ρ = ∑ j, vecMulVec (ket j) (star (ket j)) := by
    ext a b
    rw [hT]
    simp [ket, Matrix.mul_apply, Matrix.star_eq_conjTranspose, vecMulVec_apply, Pi.star_apply]
  refine ⟨ket, fun {V} _ K => ?_⟩
  rw [sum_eq, map_sum, Matrix.trace_sum, Complex.re_sum, tsum_fintype]
  simp_rw [conj_apply, Matrix.trace_mul_vecMulVec_mul_conjTranspose_re]
  exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)

/-- A linear comparison of squared vector norms lifts to conjugation traces on
every positive semidefinite input. -/
theorem trace_conj_le_of_mulVec
    {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    (P : Matrix B A ℂ) (Q : Matrix C A ℂ)
    (bound : ∀ v : A → ℂ, (∑ b, ‖(P *ᵥ v) b‖ ^ 2) ≤
      (∑ c, ‖(Q *ᵥ v) c‖ ^ 2) + ∑ a, ‖v a‖ ^ 2)
    {ρ : Matrix A A ℂ} (positive : ρ.PosSemidef) :
    ENNReal.ofReal (conj P ρ).trace.re ≤
      ENNReal.ofReal (conj Q ρ).trace.re + ENNReal.ofReal ρ.trace.re := by
  classical
  obtain ⟨ket, trace_eq⟩ := exists_conj_trace_sum positive
  have trace_input : ENNReal.ofReal ρ.trace.re = ∑' j, ENNReal.ofReal (∑ a, ‖ket j a‖ ^ 2) := by
    simpa [conj_one] using trace_eq (1 : Matrix A A ℂ)
  rw [trace_eq P, trace_eq Q, trace_input, ← tsum_add]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (bound (ket j))

/-- A root comparison on vectors lifts to a root comparison of conjugation traces
on every positive semidefinite input. -/
theorem rpow_inv_two_trace_conj_le_of_mulVec
    {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    (P : Matrix B A ℂ) (Q : Matrix C A ℂ) (rate : ℝ) (hrate : 0 ≤ rate)
    (bound : ∀ v : A → ℂ,
      √(∑ b, ‖(P *ᵥ v) b‖ ^ 2) ≤
        √(∑ c, ‖(Q *ᵥ v) c‖ ^ 2) + √(rate * ∑ a, ‖v a‖ ^ 2))
    {ρ : Matrix A A ℂ} (pos : ρ.PosSemidef) :
    (ENNReal.ofReal (conj P ρ).trace.re) ^ (2⁻¹ : ℝ) ≤
      (ENNReal.ofReal (conj Q ρ).trace.re) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (rate * ρ.trace.re)) ^ (2⁻¹ : ℝ) := by
  classical
  obtain ⟨ket, trace_eq⟩ := exists_conj_trace_sum pos
  have trace_input : ENNReal.ofReal ρ.trace.re = ∑' j, ENNReal.ofReal (∑ a, ‖ket j a‖ ^ 2) := by
    simpa [conj_one] using trace_eq (1 : Matrix A A ℂ)
  have charge : ENNReal.ofReal (rate * ρ.trace.re) =
      ∑' j, ENNReal.ofReal (rate * ∑ a, ‖ket j a‖ ^ 2) := by
    simp only [ENNReal.ofReal_mul hrate, trace_input, ENNReal.tsum_mul_left]
  rw [trace_eq P, trace_eq Q, charge]
  apply rpow_inv_two_tsum_le_of_le_add
  intro j
  have root (r : ℝ) (hr : 0 ≤ r) : (ENNReal.ofReal r) ^ (2⁻¹ : ℝ) = ENNReal.ofReal √r := by
    rw [ENNReal.ofReal_rpow_of_nonneg hr (by norm_num), Real.sqrt_eq_rpow, one_div]
  rw [root _ (by positivity), root _ (by positivity), root _ (by positivity),
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (bound (ket j))

end Quantum.MatrixMap
