/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import QuantumFoundations.MatrixMap.Norm
public import QuantumFoundations.MatrixMap.OpNorm
public import Mathlib.Algebra.Star.StarProjection

/-!
# Disagreement of a call with a projected reference call

A hybrid can compare a call `W` with a reference call `U` that first projects its input with a
projector `G`. If `W` and `U` agree off a projector `P` that commutes with both calls and with
`G`, then the squared Kraus weight of `W - U G` splits orthogonally along `P`. Off `P` the
difference is `U (1 - G)` and costs only the weight outside `G`; on `P` it costs at most four
times the weight on `P`:

`re tr ((W - U G) ρ (W - U G)ᴴ) ≤ re tr ((1 - G) ρ) + 4 re tr (P ρ)`.

The two charges add, with no cross term. With `G = 1` the bound is the analogue, for contractions
that commute with `P`, of the supported-isometry estimate
`Quantum.MatrixMap.re_trace_conj_sub_le_of_support`.

## Main results

* `Quantum.MatrixMap.re_trace_conj_sub_mul_projector_le`: the bound above, and
  `Quantum.MatrixMap.re_trace_conj_mul_projector_sub_le`: the same bound for `U G - W`.
* `Quantum.MatrixMap.re_trace_mul_one_sub_mul_le`: the union bound
  `re tr ((1 - A B) ρ) ≤ re tr ((1 - A) ρ) + re tr ((1 - B) ρ)` for commuting projectors.
* `Quantum.MatrixMap.trace_conj_eq_trace_mul`: the weight through a projector is the trace of
  its product with the state.
-/

public section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Quantum

namespace MatrixMap

variable {n : Type*} [Fintype n]

/-- The weight of `ρ` through a projector `P` is the trace of `P ρ`. -/
theorem trace_conj_eq_trace_mul {P : Matrix n n ℂ} (hP : IsStarProjection P)
    (ρ : Matrix n n ℂ) : (conj P ρ).trace = (P * ρ).trace := by
  have hPs : Pᴴ = P := hP.isSelfAdjoint.star_eq
  rw [conj_apply, hPs, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.isIdempotentElem.eq]

/-- The weight of a positive semidefinite `ρ` through a projector is nonnegative. -/
theorem re_trace_mul_nonneg {P : Matrix n n ℂ} (hP : IsStarProjection P)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : 0 ≤ (P * ρ).trace.re := by
  have h := (hρ.mul_mul_conjTranspose_same P).trace_re_nonneg
  rwa [← conj_apply, trace_conj_eq_trace_mul hP] at h

/-- **Union bound for commuting projectors.** For commuting projectors `A` and `B` and a
positive semidefinite `ρ`, the weight outside `A B` is at most the weight outside `A` plus the
weight outside `B`. -/
theorem re_trace_mul_one_sub_mul_le [DecidableEq n] {A B : Matrix n n ℂ} (hA : IsStarProjection A)
    (hB : IsStarProjection B) (hAB : Commute A B) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    ((1 - A * B) * ρ).trace.re ≤ ((1 - A) * ρ).trace.re + ((1 - B) * ρ).trace.re := by
  have hC : IsStarProjection ((1 - A) * (1 - B)) :=
    hA.one_sub.mul hB.one_sub
      ((Commute.one_right _).sub_right ((Commute.one_left B).sub_left hAB))
  have h := re_trace_mul_nonneg hC hρ
  have e : (1 - A) * ρ + (1 - B) * ρ = (1 - A * B) * ρ + (1 - A) * (1 - B) * ρ := by
    noncomm_ring
  have he := congrArg (fun M ↦ (Matrix.trace M).re) e
  simp only [Matrix.trace_add, Complex.add_re] at he
  linarith

/-- The Kraus map of `-K` is the Kraus map of `K`. -/
@[simp]
theorem conj_neg {m : Type*} (K : Matrix m n ℂ) : conj (-K) = conj K :=
  LinearMap.ext fun ρ ↦ by
    rw [conj_apply, conj_apply, conjTranspose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg]

/-- **Disagreement with a projected reference call.** Let `W` and `U` be contractions, `G` and
`P` projectors, and let `W`, `U` and `G` commute with `P`. If `W` and `U` agree off `P`, that is
`W (1 - P) = U (1 - P)`, then on a positive semidefinite `ρ`

`re tr ((W - U G) ρ (W - U G)ᴴ) ≤ re tr ((1 - G) ρ) + 4 re tr (P ρ)`.

Off `P` the difference is `U (1 - P) (1 - G)`, and on `P` it has norm at most two; the two pieces
have orthogonal ranges, so their weights add.

The operators are square on one index type, as for calls whose output register is their input
register; a call between different registers would need separate input and output projectors.
`Quantum.MatrixMap.re_trace_conj_mul_projector_sub_le` is the same bound for `U G - W`. -/
theorem re_trace_conj_sub_mul_projector_le [DecidableEq n] {W U G P : Matrix n n ℂ}
    (hW : ‖W‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hG : IsStarProjection G) (hP : IsStarProjection P)
    (hWP : Commute W P) (hUP : Commute U P) (hGP : Commute G P)
    (hoff : W * (1 - P) = U * (1 - P)) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (conj (W - U * G) ρ).trace.re ≤ ((1 - G) * ρ).trace.re + 4 * (P * ρ).trace.re := by
  set K := W - U * G with hK
  have hPs : Pᴴ = P := hP.isSelfAdjoint.star_eq
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hKP : K * P = P * K := by
    rw [hK, Matrix.sub_mul, Matrix.mul_sub, hWP.eq, Matrix.mul_assoc, hGP.eq,
      ← Matrix.mul_assoc, hUP.eq, Matrix.mul_assoc]
  -- Off `P` the difference is `U (1 - P) (1 - G)`.
  have hoffK : K * (1 - P) = U * ((1 - P) * (1 - G)) := by
    have hG1 : G * (1 - P) = (1 - P) * G := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hGP.eq]
    rw [hK, Matrix.sub_mul, hoff, Matrix.mul_assoc U G, hG1]
    noncomm_ring
  have hsplit : K = K * P + K * (1 - P) := by
    rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
  -- The two pieces have orthogonal ranges.
  have hcross : (K * (1 - P))ᴴ * (K * P) = 0 := by
    have hKs : Kᴴ * P = P * Kᴴ := by
      have := congrArg Matrix.conjTranspose hKP
      simpa only [conjTranspose_mul, hPs] using this.symm
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hPs, hKP]
    calc (1 - P) * Kᴴ * (P * K) = (1 - P) * (Kᴴ * P) * K := by simp only [Matrix.mul_assoc]
      _ = (1 - P) * P * Kᴴ * K := by rw [hKs]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hP.one_sub_mul_self, Matrix.zero_mul, Matrix.zero_mul]
  have hcross' : (K * P)ᴴ * (K * (1 - P)) = 0 := by
    rw [← conjTranspose_conjTranspose (K * (1 - P)), ← conjTranspose_mul, hcross,
      conjTranspose_zero]
  have hconj : (conj K ρ).trace.re =
      (conj (K * P) ρ).trace.re + (conj (K * (1 - P)) ρ).trace.re := by
    conv_lhs => rw [hsplit]
    simp only [conj_apply, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
      Complex.add_re]
    have h₁ : (K * P * ρ * (K * (1 - P))ᴴ).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hcross, Matrix.zero_mul,
        Matrix.trace_zero]
    have h₂ : (K * (1 - P) * ρ * (K * P)ᴴ).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hcross', Matrix.zero_mul,
        Matrix.trace_zero]
    rw [h₁, h₂, Complex.zero_re]
    ring
  -- On `P`: the difference has norm at most two.
  have hnormK : ‖K‖ ≤ 2 := by
    calc ‖K‖ ≤ ‖W‖ + ‖U * G‖ := norm_sub_le _ _
      _ ≤ ‖W‖ + ‖U‖ * ‖G‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ 1 + 1 * 1 := by gcongr; exact hG.norm_le
      _ = 2 := by norm_num
  have hon : (conj (K * P) ρ).trace.re ≤ 4 * (P * ρ).trace.re := by
    have hPρ := hρ.mul_mul_conjTranspose_same P
    rw [conj_mul, LinearMap.comp_apply]
    refine (re_trace_conj_le K hPρ).trans ?_
    rw [← conj_apply, trace_conj_eq_trace_mul hP]
    have h0 := re_trace_mul_nonneg hP hρ
    have : ‖K‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg K]
    exact mul_le_mul_of_nonneg_right this h0
  -- Off `P`: the difference is a contraction applied after `1 - G`.
  have hoffb : (conj (K * (1 - P)) ρ).trace.re ≤ ((1 - G) * ρ).trace.re := by
    have hGρ := hρ.mul_mul_conjTranspose_same (1 - G)
    rw [hoffK, ← Matrix.mul_assoc, conj_mul, LinearMap.comp_apply]
    refine (re_trace_conj_le (U * (1 - P)) hGρ).trans ?_
    rw [← conj_apply, trace_conj_eq_trace_mul hG.one_sub]
    have h0 := re_trace_mul_nonneg hG.one_sub hρ
    have hn : ‖U * (1 - P)‖ ≤ 1 :=
      (l2_opNorm_mul _ _).trans (by
        calc ‖U‖ * ‖1 - P‖ ≤ 1 * 1 := by
              gcongr
              exact hP.one_sub.norm_le
          _ = 1 := one_mul 1)
    have : ‖U * (1 - P)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (U * (1 - P))]
    exact (mul_le_mul_of_nonneg_right this h0).trans_eq (one_mul _)
  rw [hconj]
  linarith

/-- **Disagreement with a projected reference call**, with the reference call first: the bound of
`Quantum.MatrixMap.re_trace_conj_sub_mul_projector_le` for `U G - W`. -/
theorem re_trace_conj_mul_projector_sub_le [DecidableEq n] {W U G P : Matrix n n ℂ}
    (hW : ‖W‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hG : IsStarProjection G) (hP : IsStarProjection P)
    (hWP : Commute W P) (hUP : Commute U P) (hGP : Commute G P)
    (hoff : W * (1 - P) = U * (1 - P)) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (conj (U * G - W) ρ).trace.re ≤ ((1 - G) * ρ).trace.re + 4 * (P * ρ).trace.re := by
  rw [← neg_sub, conj_neg]
  exact re_trace_conj_sub_mul_projector_le hW hU hG hP hWP hUP hGP hoff hρ

end MatrixMap

end Quantum
