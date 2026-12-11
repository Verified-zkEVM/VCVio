/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.ChargeWeight

/-!
# Two continuation budgets for an adaptive quantum run

A continuation uses a primary potential and an auxiliary potential on each unnormalized
branch. Free steps contract the sums of both potentials. A charged call may grow the root
of the primary potential by a fixed multiple of the auxiliary root, while the auxiliary
potential still contracts. A terminal instrument can charge another auxiliary root.
`ContinuationBudget.Step.tsum_rpow_le` combines the child bounds of one step by
Cauchy–Schwarz, summing actual outcome weights, including for trace-decreasing steps.
-/

public section

open scoped ENNReal

namespace Quantum

/-- The primary and auxiliary potential on a subnormalized branch. -/
structure ContinuationBudget where
  /-- Potential whose square root can grow at a charged step. -/
  primary : ℝ≥0∞
  /-- Potential paying for primary growth and the terminal test. -/
  auxiliary : ℝ≥0∞

namespace ContinuationBudget

/-- The root bound with `n` units of charge still available. -/
@[expose]
noncomputable def bound (b : ContinuationBudget) (rate : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  b.primary ^ (2⁻¹ : ℝ) + (n * rate + 1) * b.auxiliary ^ (2⁻¹ : ℝ)

/-- The aggregate budget after a step. The auxiliary potential contracts, and each unit
spent permits growth in the root of the primary potential. -/
@[expose]
def Step {β : Type*} (b : ContinuationBudget) (next : β → ContinuationBudget)
    (rate : ℝ≥0∞) (spent : ℕ) : Prop :=
  (∑' i, (next i).auxiliary) ≤ b.auxiliary ∧
    (∑' i, (next i).primary) ^ (2⁻¹ : ℝ) ≤
      b.primary ^ (2⁻¹ : ℝ) + (spent * rate) * b.auxiliary ^ (2⁻¹ : ℝ)

/-- Contraction of both potentials suffices for a step with zero charge. -/
theorem step_zero {β : Type*} {b : ContinuationBudget} {next : β → ContinuationBudget}
    (rate : ℝ≥0∞) (hp : (∑' i, (next i).primary) ≤ b.primary)
    (ha : (∑' i, (next i).auxiliary) ≤ b.auxiliary) : b.Step next rate 0 := by
  refine ⟨ha, ?_⟩
  simpa using ENNReal.rpow_le_rpow hp (by norm_num : (0 : ℝ) ≤ 2⁻¹)

/-- Cauchy–Schwarz combines the child continuation bounds after spending `spent` calls. -/
theorem Step.tsum_rpow_le {β : Type*} {b : ContinuationBudget}
    {next : β → ContinuationBudget} {rate : ℝ≥0∞} {spent : ℕ}
    (step : b.Step next rate spent) {n : ℕ} (hspent : spent ≤ n) (value : β → ℝ≥0∞)
    (h : ∀ i, value i ^ (2⁻¹ : ℝ) ≤ (next i).bound rate (n - spent)) :
    (∑' i, value i) ^ (2⁻¹ : ℝ) ≤ b.bound rate n := by
  let c : ℝ≥0∞ := (n - spent : ℕ) * rate + 1
  have hscale (x : ℝ≥0∞) :
      (c ^ (2 : ℝ) * x) ^ (2⁻¹ : ℝ) = c * x ^ (2⁻¹ : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.rpow_one]
  have hchild i : value i ^ (2⁻¹ : ℝ) ≤ (next i).primary ^ (2⁻¹ : ℝ) +
      (c ^ (2 : ℝ) * (next i).auxiliary) ^ (2⁻¹ : ℝ) := by
    simpa only [bound, c, hscale] using h i
  calc
    _ ≤ (∑' i, (next i).primary) ^ (2⁻¹ : ℝ) +
        (∑' i, c ^ (2 : ℝ) * (next i).auxiliary) ^ (2⁻¹ : ℝ) :=
      rpow_inv_two_tsum_le_of_le_add hchild
    _ ≤ b.primary ^ (2⁻¹ : ℝ) + (spent * rate) * b.auxiliary ^ (2⁻¹ : ℝ) +
          c * b.auxiliary ^ (2⁻¹ : ℝ) := by
      rw [ENNReal.tsum_mul_left, hscale]
      exact add_le_add step.2 (by gcongr; exact step.1)
    _ = b.primary ^ (2⁻¹ : ℝ) +
          ((↑(spent + (n - spent)) : ℝ≥0∞) * rate + 1) * b.auxiliary ^ (2⁻¹ : ℝ) := by
      simp only [c, Nat.cast_add, add_mul]
      ac_rfl
    _ = _ := by rw [Nat.add_sub_of_le hspent]; rfl

end ContinuationBudget

end Quantum
