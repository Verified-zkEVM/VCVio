/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import QuantumFoundations.MatrixMap.Norm

/-!
# Trace comparisons for conjugation maps

The trace weight of a conjugation is bounded by the weight of a simpler conjugation on the
same positive semidefinite input. When the difference of two isometries is supported on an
input operator, its weight is at most four times the weight through that operator.
-/

public section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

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

end Quantum.MatrixMap
