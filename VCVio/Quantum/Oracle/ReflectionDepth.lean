/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Depth dependence of a local squared-disagreement comparison

In a real two-dimensional invariant plane the reference query is the identity.
The other query is a phase reflection. After each query both paths reflect
about the initial axis. The second coordinate defines a rejecting reference
test. This example concerns abstract reflection queries only.
-/

public section
namespace Quantum.ReflectionDepth
open Real Filter
open scoped Topology
noncomputable section

/-- Unit vector at angle θ from the reference axis. -/
@[expose] def axis (θ : ℝ) : ℝ × ℝ := (cos θ, sin θ)

/-- A phase flip on the direction perpendicular to the axis at θ. -/
@[expose] def phase (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (cos (2 * θ) * v.1 + sin (2 * θ) * v.2, sin (2 * θ) * v.1 - cos (2 * θ) * v.2)

theorem phase_axis (θ x : ℝ) : phase θ (axis x) = axis (2 * θ - x) := by
  simp [phase, axis, cos_sub, sin_sub]

/-- One oracle call followed by the fixed reflection about the reference. -/
@[expose] def step (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := phase 0 (phase (-θ) v)

theorem iterate_step (θ : ℝ) (d : ℕ) :
    (step θ)^[d] (axis 0) = axis (2 * d * θ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, step, phase_axis, phase_axis, Nat.cast_succ]
    congr 1
    ring

/-- Squared Euclidean disagreement at every reference arrival. -/
@[expose] def cost (θ : ℝ) : ℝ :=
  ((phase (-θ) (axis 0)).1 - 1) ^ 2 + (phase (-θ) (axis 0)).2 ^ 2

theorem cost_eq (θ : ℝ) : cost θ = 4 * sin θ ^ 2 := by
  rw [cost, phase_axis, sub_zero]
  simp only [axis, mul_neg, cos_neg, sin_neg, neg_sq]
  nlinarith [sin_sq_add_cos_sq (2 * θ), cos_two_mul_eq_one_sub θ]

/-- Acceptance probability of the test orthogonal to the reference. -/
@[expose] def success (d : ℕ) (θ : ℝ) := ((step θ)^[d] (axis 0)).2 ^ 2

theorem success_eq (d : ℕ) (θ : ℝ) : success d θ = sin (2 * d * θ) ^ 2 := by
  rw [success, iterate_step]
  rfl

@[simp]
theorem success_zero (d : ℕ) : success d 0 = 0 := by simp [success_eq]

/-- Even for arbitrarily small positive angles, a bound linear in the local
squared disagreement must pay at least the square of the depth. -/
theorem coefficient_ge_sq (d : ℕ) {K ε : ℝ} (hε : 0 < ε)
    (bound : ∀ θ : ℝ, 0 < θ → θ < ε → success d θ ≤ K * cost θ) :
    (d : ℝ) ^ 2 ≤ K := by
  have hs (x : ℝ) : sin x = sinc x * x := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]
  have h : ∀ᶠ θ : ℝ in 𝓝[>] 0,
      (sinc (2 * d * θ) * d) ^ 2 ≤ K * sinc θ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hε)] with θ hθ he
    change 0 < θ at hθ
    have hb := bound θ hθ he
    rw [success_eq, cost_eq, hs (2 * d * θ), hs θ] at hb
    apply le_of_mul_le_mul_right _ (show 0 < 4 * θ ^ 2 by positivity)
    convert hb using 1 <;> ring
  have hc : Continuous (fun θ : ℝ => (sinc (2 * d * θ) * d) ^ 2) :=
    ((continuous_sinc.comp (continuous_const.mul continuous_id)).mul continuous_const).pow 2
  have ht : Continuous (fun θ : ℝ => K * sinc θ ^ 2) :=
    continuous_const.mul (continuous_sinc.pow 2)
  simpa using le_of_tendsto_of_tendsto hc.continuousWithinAt ht.continuousWithinAt h

/-- A phase query preserves squared norm on the entire plane. -/
theorem phase_norm (θ : ℝ) (v : ℝ × ℝ) :
    (phase θ v).1 ^ 2 + (phase θ v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  unfold phase
  dsimp
  linear_combination (v.1 ^ 2 + v.2 ^ 2) * sin_sq_add_cos_sq (2 * θ)

/-- The best uniform price in this family is exactly the square of the depth. -/
theorem success_le_iff (d : ℕ) (K : ℝ) :
    (∀ θ, success d θ ≤ K * cost θ) ↔ (d : ℝ) ^ 2 ≤ K := by
  refine ⟨fun h => coefficient_ge_sq d zero_lt_one (fun θ _ _ => h θ), fun h θ => ?_⟩
  have hs : |sin (2 * d * θ)| ≤ 2 * d * |sin θ| := by
    simpa [nsmul_eq_mul] using abs_sin_sum_le (Finset.range (2 * d)) (fun _ => θ)
  have ht := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs, mul_pow, sq_abs] at ht
  rw [success_eq, cost_eq]
  refine ht.trans ?_
  convert mul_le_mul_of_nonneg_right h (show 0 ≤ 4 * sin θ ^ 2 by positivity) using 1
  ring

end
end Quantum.ReflectionDepth
