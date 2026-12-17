/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Union
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential

/-!
# Mixtures of FORS coverage tests

Each future disclosure tape either crosses the threshold or defines a set
of covered views. The disjunction of two independent tapes has the same
description, with a candidate rate bounded by the sum of the rates. Mixing
one tape with this disjunction recovers the concave score.
-/

public section

namespace SLHDSA.SHAKE128s.AdaptiveFors
open ForsCoverage
open scoped BigOperators
noncomputable section

namespace Batch
variable {Y : Type} [Fintype Y] (parse : Y → View)

open Classical in
/-- A fixed future tape tests whether any recorded view is marked. -/
@[expose] def test (p : View → Prop) (S : Finset View) : ℝ := if ∃ v ∈ S, p v then 1 else 0

open Classical in
/-- Upper certificates for the mean single-candidate rate of a mixture.
A crossed threshold gives the constant test, whose amplitude cannot grow. -/
inductive Mixture : (Finset View → ℝ) → ℝ → Prop
  | sure {r : ℝ} (hr : 0 ≤ r) : Mixture (fun _ => 1) r
  | leaf (p : View → Prop) {r : ℝ}
      (h : (𝔼 y, if p (parse y) then (1 : ℝ) else 0) ≤ r) : Mixture (test p) r
  | avg {f : Y → Finset View → ℝ} {r : Y → ℝ}
      (h : ∀ y, Mixture (f y) (r y)) : Mixture (fun S => 𝔼 y, f y S) (𝔼 y, r y)

variable {parse} {f g : Finset View → ℝ} {r t : ℝ}

/-- A mixture has a nonnegative rate and a pointwise nonnegative test. -/
theorem Mixture.nonneg (h : Mixture parse f r) : 0 ≤ r ∧ ∀ S, 0 ≤ f S := by
  induction h with
  | sure hr => exact ⟨hr, fun _ => zero_le_one⟩
  | leaf p h =>
    exact ⟨le_trans (Finset.expect_nonneg fun y _ => by split <;> norm_num) h,
      fun S => by unfold test; split <;> norm_num⟩
  | avg _ ih =>
    exact ⟨Finset.expect_nonneg fun y _ => (ih y).1,
      fun S => Finset.expect_nonneg fun y _ => (ih y).2 S⟩

variable [Nonempty Y]

/-- Two independent trees of future disclosures may be combined by OR. -/
theorem Mixture.either (hf : Mixture parse f r) (hg : Mixture parse g t) :
    Mixture parse (fun S => f S + g S - f S * g S) (r + t) := by
  classical
  induction hf with
  | sure hr =>
    simp only [one_mul, add_sub_cancel_right]
    exact .sure (add_nonneg hr hg.nonneg.1)
  | @avg f r _ ih =>
    simpa only [Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const,
      ← Finset.expect_mul] using Mixture.avg ih
  | @leaf p r h =>
    have hr := (Mixture.leaf p h).nonneg.1
    induction hg with
    | sure ht =>
      simp only [mul_one, add_sub_cancel_left]
      exact .sure (add_nonneg hr ht)
    | @avg g t _ ih =>
      simpa only [Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const,
        ← Finset.mul_expect] using Mixture.avg ih
    | @leaf b t hb =>
      have eq : (fun S => test p S + test b S - test p S * test b S) =
          test (fun v => p v ∨ b v) := by
        funext S
        have e : (∃ v ∈ S, p v ∨ b v) ↔ (∃ v ∈ S, p v) ∨ ∃ v ∈ S, b v := by grind
        by_cases hp : ∃ v ∈ S, p v <;> by_cases hb : ∃ v ∈ S, b v <;>
          norm_num [test, e, hp, hb]
      rw [eq]
      apply Mixture.leaf
      refine le_trans ?_ (add_le_add h hb)
      rw [← Finset.expect_add_distrib]
      apply Finset.expect_le_expect
      intro y _
      by_cases hp : p (parse y) <;> by_cases hq : b (parse y) <;> simp [hp,hq]

/-- The thresholded union probability is a mixture of local events. -/
theorem union_mixture (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) :
    Mixture parse (fun S => unionProbability parse τ S n d)
      (meanCandidatePotential parse n d) := by
  classical
  induction n generalizing d with
  | zero =>
    by_cases h : τ ≤ meanCandidatePotential parse 0 d
    · simp only [unionProbability_zero, h, true_or, ite_true]
      exact .sure (meanCandidatePotential_nonneg ..)
    · have eq : (fun S => unionProbability parse τ S 0 d) = test (Covered d) := by
        funext S
        simp only [unionProbability_zero, h, false_or, test]
        split_ifs <;> rfl
      rw [eq]
      apply Mixture.leaf
      unfold meanCandidatePotential
      apply Finset.expect_le_expect
      intro y _
      rw [completionPotential_zero, coveredIndicator]
      split_ifs <;> exact le_rfl
  | succ n ih =>
    by_cases h : τ ≤ meanCandidatePotential parse (n+1) d
    · simp only [unionProbability_succ, h, ite_true]
      exact .sure (meanCandidatePotential_nonneg ..)
    · simp only [unionProbability_succ, h, ite_false]
      rw [meanCandidatePotential_succ]
      exact Mixture.avg (fun y => ih (disclose d (parse y)))

end Batch
end
end SLHDSA.SHAKE128s.AdaptiveFors
