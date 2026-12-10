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
# Trace comparisons for conjugation maps

The trace weight of a conjugation is bounded by the weight of a simpler conjugation on the
same positive semidefinite input. When the difference of two isometries is supported on an
input operator, its weight is at most four times the weight through that operator.
Comparisons of squared vector norms, linear or in root form, extend to conjugation traces on
a mixed input of arbitrary trace.
-/

public section

open Matrix
open scoped ENNReal MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Quantum.MatrixMap

/-- When the difference of two isometries is supported on an input operator, its
squared Kraus weight is at most four times the weight through that operator. -/
theorem re_trace_conj_sub_le_of_support {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] (U V : Matrix B A ℂ) (P : Matrix A A ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (support : U - V = (U - V) * P)
    {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    (conj (U - V) ρ).trace.re ≤ 4 * (conj P ρ).trace.re := by
  classical
  have hUV : ‖U - V‖ ≤ 2 := (norm_sub_le _ _).trans
    (by linarith [Matrix.l2_opNorm_le_one_of_conjTranspose_mul_self hU,
      Matrix.l2_opNorm_le_one_of_conjTranspose_mul_self hV])
  have hPρ := hρ.mul_mul_conjTranspose_same P
  calc
    _ = (conj (U - V) (conj P ρ)).trace.re := by
      conv_lhs => rw [support]
      rw [conj_mul, LinearMap.comp_apply]
    _ ≤ ‖U - V‖ ^ 2 * (conj P ρ).trace.re := re_trace_conj_le _ hPρ
    _ ≤ _ := by
      have ht := hPρ.trace_re_nonneg
      gcongr
      nlinarith [norm_nonneg (U - V)]

private theorem exists_eq_sum_vecMulVec {A : Type*} [Fintype A]
    {ρ : Matrix A A ℂ} (positive : ρ.PosSemidef) :
    ∃ ket : A → A → ℂ, ρ = ∑ j, vecMulVec (ket j) (star (ket j)) := by
  classical
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp positive.nonneg
  refine ⟨fun j a => star (T j a), ?_⟩
  ext a b
  rw [hT]
  simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, vecMulVec_apply, Pi.star_apply]

private theorem ofReal_trace_conj_eq_tsum {A V : Type*} [Fintype A] [Fintype V]
    {ρ : Matrix A A ℂ} {ket : A → A → ℂ} (sum_eq : ρ = ∑ j, vecMulVec (ket j) (star (ket j)))
    (K : Matrix V A ℂ) :
    ENNReal.ofReal (conj K ρ).trace.re =
      ∑' j, ENNReal.ofReal (∑ a, ‖(K *ᵥ ket j) a‖ ^ 2) := by
  rw [sum_eq, map_sum, Matrix.trace_sum, Complex.re_sum, tsum_fintype]
  simp_rw [conj_apply, Matrix.trace_mul_vecMulVec_mul_conjTranspose_re]
  exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)

/-- A comparison of squared vector norms whose extra charge is the squared norm of an
operator image lifts to conjugation traces on every positive semidefinite input. -/
theorem trace_conj_le_add_of_mulVec
    {A B C W : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype W]
    (P : Matrix B A ℂ) (Q : Matrix C A ℂ) (M : Matrix W A ℂ)
    (bound : ∀ v : A → ℂ, (∑ b, ‖(P *ᵥ v) b‖ ^ 2) ≤
      (∑ c, ‖(Q *ᵥ v) c‖ ^ 2) + ∑ w, ‖(M *ᵥ v) w‖ ^ 2)
    {ρ : Matrix A A ℂ} (positive : ρ.PosSemidef) :
    ENNReal.ofReal (conj P ρ).trace.re ≤
      ENNReal.ofReal (conj Q ρ).trace.re + ENNReal.ofReal (conj M ρ).trace.re := by
  classical
  obtain ⟨ket, sum_eq⟩ := exists_eq_sum_vecMulVec positive
  rw [ofReal_trace_conj_eq_tsum sum_eq P, ofReal_trace_conj_eq_tsum sum_eq Q,
    ofReal_trace_conj_eq_tsum sum_eq M, ← tsum_add]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (bound (ket j))

/-- A linear comparison of squared vector norms lifts to conjugation traces on
every positive semidefinite input. -/
theorem trace_conj_le_of_mulVec
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (P : Matrix B A ℂ) (Q : Matrix C A ℂ)
    (bound : ∀ v : A → ℂ, (∑ b, ‖(P *ᵥ v) b‖ ^ 2) ≤
      (∑ c, ‖(Q *ᵥ v) c‖ ^ 2) + ∑ a, ‖v a‖ ^ 2)
    {ρ : Matrix A A ℂ} (positive : ρ.PosSemidef) :
    ENNReal.ofReal (conj P ρ).trace.re ≤
      ENNReal.ofReal (conj Q ρ).trace.re + ENNReal.ofReal ρ.trace.re := by
  classical
  simpa [conj_one] using trace_conj_le_add_of_mulVec P Q (1 : Matrix A A ℂ)
    (fun v => by simpa using bound v) positive

/-- A root comparison on vectors whose extra charge is a multiple of the squared norm of an
operator image lifts to a root comparison of conjugation traces on every positive semidefinite
input. -/
theorem rpow_inv_two_trace_conj_le_add_of_mulVec
    {A B C W : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype W]
    (P : Matrix B A ℂ) (Q : Matrix C A ℂ) (M : Matrix W A ℂ) (rate : ℝ) (hrate : 0 ≤ rate)
    (bound : ∀ v : A → ℂ,
      √(∑ b, ‖(P *ᵥ v) b‖ ^ 2) ≤
        √(∑ c, ‖(Q *ᵥ v) c‖ ^ 2) + √(rate * ∑ w, ‖(M *ᵥ v) w‖ ^ 2))
    {ρ : Matrix A A ℂ} (pos : ρ.PosSemidef) :
    (ENNReal.ofReal (conj P ρ).trace.re) ^ (2⁻¹ : ℝ) ≤
      (ENNReal.ofReal (conj Q ρ).trace.re) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (rate * (conj M ρ).trace.re)) ^ (2⁻¹ : ℝ) := by
  classical
  obtain ⟨ket, sum_eq⟩ := exists_eq_sum_vecMulVec pos
  have charge : ENNReal.ofReal (rate * (conj M ρ).trace.re) =
      ∑' j, ENNReal.ofReal (rate * ∑ w, ‖(M *ᵥ ket j) w‖ ^ 2) := by
    simp only [ENNReal.ofReal_mul hrate, ofReal_trace_conj_eq_tsum sum_eq M,
      ENNReal.tsum_mul_left]
  rw [ofReal_trace_conj_eq_tsum sum_eq P, ofReal_trace_conj_eq_tsum sum_eq Q, charge]
  apply rpow_inv_two_tsum_le_of_le_add
  intro j
  have root (r : ℝ) (hr : 0 ≤ r) : (ENNReal.ofReal r) ^ (2⁻¹ : ℝ) = ENNReal.ofReal √r := by
    rw [ENNReal.ofReal_rpow_of_nonneg hr (by norm_num), Real.sqrt_eq_rpow, one_div]
  rw [root _ (by positivity), root _ (by positivity), root _ (by positivity),
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (bound (ket j))

/-- A root comparison on vectors lifts to a root comparison of conjugation traces
on every positive semidefinite input. -/
theorem rpow_inv_two_trace_conj_le_of_mulVec
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (P : Matrix B A ℂ) (Q : Matrix C A ℂ) (rate : ℝ) (hrate : 0 ≤ rate)
    (bound : ∀ v : A → ℂ,
      √(∑ b, ‖(P *ᵥ v) b‖ ^ 2) ≤
        √(∑ c, ‖(Q *ᵥ v) c‖ ^ 2) + √(rate * ∑ a, ‖v a‖ ^ 2))
    {ρ : Matrix A A ℂ} (pos : ρ.PosSemidef) :
    (ENNReal.ofReal (conj P ρ).trace.re) ^ (2⁻¹ : ℝ) ≤
      (ENNReal.ofReal (conj Q ρ).trace.re) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (rate * ρ.trace.re)) ^ (2⁻¹ : ℝ) := by
  classical
  simpa [conj_one] using rpow_inv_two_trace_conj_le_add_of_mulVec P Q (1 : Matrix A A ℂ) rate
    hrate (fun v => by simpa using bound v) pos

end Quantum.MatrixMap
