/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Adaptive
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Backward potentials for FORS coverage

The horizon counts fresh independent digest draws. The value at zero is the terminal
coverage test. A concave score bounds the effect of an honest compressed read by a linear
occupied-mass charge (`coverageScore_read_le`, from `Quantum.weighted_read_drift`). The
optional threshold compares the mean candidate potential with a cutoff at each prefix of the
independent disclosure tree. The SHAKE-128s coverage bound controls the mean with a separate
guard on disclosed leaves.
-/

public section

open scoped BigOperators

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage
variable {Y : Type} [Fintype Y] [Nonempty Y]

/-- Expected terminal score after the indicated number of independent raw digest reads. -/
noncomputable def disclosureAverage (parse : Y → View) (score : Disclosures → ℝ) :
    ℕ → Disclosures → ℝ
  | 0, d => score d
  | n + 1, d => 𝔼 y, disclosureAverage parse score n (disclose d (parse y))

/-- Indicator of coverage of a particular target view. -/
noncomputable def coveredIndicator (v : View) (d : Disclosures) : ℝ := by
  classical exact if Covered d v then 1 else 0

/-- Probability that the remaining independent raw digest reads complete the candidate. -/
noncomputable def completionPotential (parse : Y → View) (v : View) :=
  disclosureAverage parse (coveredIndicator v)

/-- Mean backward coverage of a uniformly sampled raw candidate at the current ledger. -/
@[expose]
noncomputable def meanCandidatePotential (parse : Y → View) (n : ℕ) (d : Disclosures) : ℝ :=
  𝔼 y, completionPotential parse (parse y) n d

omit [Nonempty Y] in
/-- An independent disclosure preserves the mean candidate value as the horizon decreases. -/
theorem meanCandidatePotential_succ (parse : Y → View) (n : ℕ) (d : Disclosures) :
    meanCandidatePotential parse (n + 1) d =
      𝔼 y, meanCandidatePotential parse n (disclose d (parse y)) :=
  Finset.expect_comm Finset.univ Finset.univ _

/-- Every backward value is a probability, for any initial ledger. -/
theorem completionPotential_mem_Icc (parse : Y → View) (v : View) (n : ℕ) (d : Disclosures) :
    completionPotential parse v n d ∈ Set.Icc 0 1 := by
  classical
  induction n generalizing d with
  | zero => simp only [completionPotential, disclosureAverage, coveredIndicator]; split <;> simp
  | succ n ih =>
    exact ⟨Finset.expect_nonneg (fun y _ => (ih (disclose d (parse y))).1),
      Finset.expect_le Finset.univ_nonempty (fun y _ => (ih (disclose d (parse y))).2)⟩

open Quantum Matrix

private theorem expect_centered_sq_le (w : Y → ℝ) (c : ℝ) :
    (𝔼 y, (w y - (𝔼 z, w z)) ^ 2) ≤ 𝔼 y, (w y - c) ^ 2 := by
  let μ := 𝔼 y, w y
  have expand (y : Y) :
      (w y - c) ^ 2 = (w y - μ) ^ 2 + 2 * (μ - c) * (w y - μ) + (μ - c) ^ 2 := by
    ring
  have centered : (𝔼 y, (w y - μ)) = 0 := by
    rw [Finset.expect_sub_distrib, Fintype.expect_const, sub_self]
  simp_rw [expand, Finset.expect_add_distrib]
  rw [← Finset.mul_expect, centered, mul_zero, add_zero, Fintype.expect_const]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- A concave score for a coverage probability. On the unit interval it dominates the
probability, is increasing, and agrees with the coverage indicator at both endpoints. -/
def coverageScore (u : ℝ) : ℝ := u * (2 - u)

/-- The concave score stays in the unit interval. -/
theorem coverageScore_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    coverageScore u ∈ Set.Icc 0 1 := by
  change 0 ≤ u * (2 - u) ∧ u * (2 - u) ≤ 1
  exact ⟨mul_nonneg hu.1 (by linarith [hu.2]), by nlinarith [sq_nonneg (1 - u)]⟩

/-- The concave score is at most twice the original probability. -/
theorem coverageScore_le_two_mul (u : ℝ) : coverageScore u ≤ 2 * u := by
  dsimp [coverageScore]
  nlinarith [sq_nonneg u]

/-- Concavity absorbs the interference in a classical read into a linear occupied-mass charge.
For uniform output scores `w`, the mean of `coverageScore ∘ w` is its value at the mean of
`w` minus the variance of `w`. This drop pays for interference between the two input sectors. -/
theorem coverageScore_read_le [DecidableEq Y] (fallback : Y) (w : Y → ℝ)
    (hw : ∀ y, w y ∈ Set.Icc 0 1) (ψ : Option Y → ℂ) :
    ∑ y, coverageScore (w y) * readMass fallback {y} ψ ≤
      coverageScore (𝔼 y, w y) * (∑ u, ‖ψ u‖ ^ 2) + 5 * ∑ y, ‖ψ (some y)‖ ^ 2 := by
  let μ := 𝔼 y, w y
  let v := 𝔼 y, (w y - μ) ^ 2
  let score := coverageScore ∘ w
  let occupied := ∑ y, ‖ψ (some y)‖ ^ 2
  have hv : 0 ≤ v := Finset.expect_nonneg fun y _ => sq_nonneg _
  have ho : 0 ≤ occupied := Finset.sum_nonneg fun y _ => sq_nonneg _
  have hμ : μ ∈ Set.Icc 0 1 :=
    ⟨Finset.expect_nonneg (fun y _ => (hw y).1),
      Finset.expect_le Finset.univ_nonempty (fun y _ => (hw y).2)⟩
  have hs (y : Y) : score y ∈ Set.Icc 0 1 := coverageScore_mem_Icc (hw y)
  have hmean : (𝔼 y, score y) = coverageScore μ - v := by
    have expand (y : Y) : score y = coverageScore μ + (2 - 2 * μ) * (w y - μ) -
        (w y - μ) ^ 2 := by dsimp [score, coverageScore]; ring
    have centered : (𝔼 y, (w y - μ)) = 0 := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const, sub_self]
    simp_rw [expand, Finset.expect_sub_distrib, Finset.expect_add_distrib,
      Fintype.expect_const, ← Finset.mul_expect, centered, mul_zero, add_zero]
    rfl
  have hvar : (𝔼 y, (score y - (𝔼 z, score z)) ^ 2) ≤ 4 * v := by
    refine (expect_centered_sq_le score (coverageScore μ)).trans ?_
    rw [show 4 * v = 𝔼 y, 4 * (w y - μ) ^ 2 from Finset.mul_expect ..]
    apply Finset.expect_le_expect
    intro y _
    rw [show score y - coverageScore μ = (2 - w y - μ) * (w y - μ) by
      dsimp [score, coverageScore]; ring, mul_pow]
    gcongr
    exact (pow_le_pow_left₀ (by linarith [(hw y).2, hμ.2])
      (show 2 - w y - μ ≤ 2 by linarith [(hw y).1, hμ.1]) 2).trans_eq (by norm_num)
  have hdrift := weighted_read_drift fallback score hs ψ
  dsimp only at hdrift
  nth_rw 1 [hmean] at hdrift
  have hroot : √((𝔼 y, (score y - (𝔼 z, score z)) ^ 2) * ‖ψ none‖ ^ 2) ≤
      2 * √(v * ‖ψ none‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hvar (sq_nonneg _))).trans_eq ?_
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have hfour : √(4 : ℝ) = 2 := by
      rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hfour]
  have hcross :
      2 * √((𝔼 y, (score y - (𝔼 z, score z)) ^ 2) * ‖ψ none‖ ^ 2) * √occupied ≤
        v * ‖ψ none‖ ^ 2 + 4 * occupied := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 2)) (Real.sqrt_nonneg occupied)
    linarith [sq_nonneg (√(v * ‖ψ none‖ ^ 2) - 2 * √occupied),
      Real.sq_sqrt ho, Real.sq_sqrt (mul_nonneg hv (sq_nonneg ‖ψ none‖))]
  have hdrop : v * ‖ψ none‖ ^ 2 ≤ v * ∑ u, ‖ψ u‖ ^ 2 := by
    rw [Fintype.sum_option]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ho) hv
  change (∑ y, score y * readMass fallback {y} ψ) ≤
    coverageScore μ * (∑ u, ‖ψ u‖ ^ 2) + 5 * occupied
  have h := add_le_add_right hcross occupied
  exact hdrift.trans (by linarith only [h, hdrop])

/-- Concave score on a probability interval of length `bound`. -/
noncomputable def scaledCoverageScore (bound value : ℝ) : ℝ :=
  bound * coverageScore (value / bound)

/-- The scaled score dominates the original value and is at most twice that value. -/
theorem scaledCoverageScore_bounds (bound value : ℝ) (hb : 0 < bound)
    (hv : value ∈ Set.Icc 0 bound) :
    value ≤ scaledCoverageScore bound value ∧ scaledCoverageScore bound value ≤ 2 * value := by
  have hratio : value / bound ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hv.1 hb.le, (div_le_iff₀ hb).mpr (by simpa using hv.2)⟩
  have hidentity : bound * (value / bound) = value := by field_simp
  constructor
  · calc
      value = bound * (value / bound) := hidentity.symm
      _ ≤ scaledCoverageScore bound value :=
        mul_le_mul_of_nonneg_left (by
          unfold coverageScore
          nlinarith [mul_nonneg hratio.1 (sub_nonneg.mpr hratio.2)]) hb.le
  · calc
      scaledCoverageScore bound value ≤ bound * (2 * (value / bound)) :=
        mul_le_mul_of_nonneg_left (coverageScore_le_two_mul _) hb.le
      _ = 2 * value := by rw [mul_left_comm, hidentity]

/-- Upper-bounding every possible successor value by `bound` scales the occupied-mass
charge of an honest read by the same factor. The incoming score is evaluated at the
ideal uniform mean of the successor values. -/
theorem scaledCoverageScore_read_le [DecidableEq Y] (fallback : Y) (w : Y → ℝ)
    (bound : ℝ) (hb : 0 < bound) (hw : ∀ y, w y ∈ Set.Icc 0 bound) (ψ : Option Y → ℂ) :
    ∑ y, scaledCoverageScore bound (w y) * readMass fallback {y} ψ ≤
      scaledCoverageScore bound (𝔼 y, w y) * (∑ u, ‖ψ u‖ ^ 2) +
        (5 * bound) * ∑ y, ‖ψ (some y)‖ ^ 2 := by
  have hratio (y : Y) : w y / bound ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (hw y).1 hb.le, (div_le_iff₀ hb).mpr (by simpa using (hw y).2)⟩
  have h := mul_le_mul_of_nonneg_left
    (coverageScore_read_le fallback (fun y => w y / bound) hratio ψ) hb.le
  have hmean : (𝔼 y, w y / bound) = (𝔼 y, w y) / bound := by
    simp only [div_eq_mul_inv, Finset.expect_mul]
  rw [hmean, Finset.mul_sum, mul_add] at h
  simpa only [scaledCoverageScore, ← mul_assoc, mul_comm bound 5] using h

open Classical in
/-- Probability that the mean candidate potential reaches the threshold at any prefix of the
remaining independent disclosures, including the present ledger. -/
noncomputable def ledgerCrossingProbability (parse : Y → View) (threshold : ℝ) :
    ℕ → Disclosures → ℝ
  | 0, d => if threshold ≤ meanCandidatePotential parse 0 d then 1 else 0
  | n + 1, d =>
      if threshold ≤ meanCandidatePotential parse (n + 1) d then 1
      else 𝔼 y, ledgerCrossingProbability parse threshold n (disclose d (parse y))

private theorem meanCandidatePotential_nonneg (parse : Y → View) (n : ℕ) (d : Disclosures) :
    0 ≤ meanCandidatePotential parse n d :=
  Finset.expect_nonneg fun y _ => (completionPotential_mem_Icc parse (parse y) n d).1

/-- An honest signing read controls the scaled mean backward coverage whenever all successor
ledgers, including those that trigger a stopping rule, satisfy the supplied mean bound. -/
theorem meanCandidatePotential_scaled_read_le [DecidableEq Y] (parse : Y → View) (n : ℕ)
    (d : Disclosures) (bound : ℝ) (hb : 0 < bound)
    (hcap : ∀ y, meanCandidatePotential parse n (disclose d (parse y)) ≤ bound)
    (fallback : Y) (ψ : Option Y → ℂ) :
    ∑ y, scaledCoverageScore bound (meanCandidatePotential parse n (disclose d (parse y))) *
        readMass fallback {y} ψ ≤
      scaledCoverageScore bound (meanCandidatePotential parse (n + 1) d) *
        (∑ u, ‖ψ u‖ ^ 2) + (5 * bound) * ∑ y, ‖ψ (some y)‖ ^ 2 := by
  rw [meanCandidatePotential_succ]
  exact scaledCoverageScore_read_le fallback _ bound hb
    (fun y => ⟨meanCandidatePotential_nonneg parse n _, hcap y⟩) ψ

end SLHDSA.SHAKE128s.AdaptiveFors
