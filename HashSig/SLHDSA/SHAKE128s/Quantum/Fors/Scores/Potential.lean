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
variable {Y : Type} [Fintype Y]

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

/-- An independent disclosure preserves the mean candidate value as the horizon decreases. -/
theorem meanCandidatePotential_succ (parse : Y → View) (n : ℕ) (d : Disclosures) :
    meanCandidatePotential parse (n + 1) d =
      𝔼 y, meanCandidatePotential parse n (disclose d (parse y)) :=
  Finset.expect_comm Finset.univ Finset.univ _

/-- With no disclosure still to come, the completion potential is the coverage indicator. -/
theorem completionPotential_zero (parse : Y → View) (v : View) (d : Disclosures) :
    completionPotential parse v 0 d = coveredIndicator v d := by
  rw [completionPotential, disclosureAverage]

/-- One more disclosure still to come averages the completion potential over its outcome. -/
theorem completionPotential_succ (parse : Y → View) (v : View) (n : ℕ) (d : Disclosures) :
    completionPotential parse v (n + 1) d =
      𝔼 y, completionPotential parse v n (disclose d (parse y)) := by
  rw [completionPotential, disclosureAverage]

variable [Nonempty Y]

/-- A covered view has coverage indicator one. -/
theorem coveredIndicator_of_covered {v : View} {d : Disclosures} (h : Covered d v) :
    coveredIndicator v d = 1 := by
  classical
  simp [coveredIndicator, h]

/-- An uncovered view has coverage indicator zero. -/
theorem coveredIndicator_of_not_covered {v : View} {d : Disclosures} (h : ¬ Covered d v) :
    coveredIndicator v d = 0 := by
  classical
  simp [coveredIndicator, h]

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

/-- The `κ`-concave coverage score `(1 + κ) u - κ u²`. For `κ ∈ [0, 1]` it maps the unit
interval to itself, dominates the probability, is at most `1 + κ` times it, and agrees with the
coverage indicator at both endpoints. Concavity `κ` trades the marginal factor `1 + κ` against
the occupied-mass reserve `kappaReserve κ` of an honest read. -/
def kappaScore (κ u : ℝ) : ℝ := (1 + κ) * u - κ * u ^ 2

/-- At `κ = 1` the family reproduces `coverageScore`. -/
theorem kappaScore_one_left (u : ℝ) : kappaScore 1 u = coverageScore u := by
  unfold kappaScore coverageScore
  ring

/-- Every score in the family takes the value one at certainty. -/
theorem kappaScore_one_right (κ : ℝ) : kappaScore κ 1 = 1 := by
  unfold kappaScore
  ring

/-- The difference of two scores factors through the difference of the probabilities. -/
theorem kappaScore_sub (κ a b : ℝ) :
    kappaScore κ a - kappaScore κ b = (a - b) * (1 + κ - κ * (a + b)) := by
  unfold kappaScore
  ring

/-- For `κ ∈ [0, 1]` the score stays in the unit interval. -/
theorem kappaScore_mem_Icc {κ u : ℝ} (hκ : κ ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1) :
    kappaScore κ u ∈ Set.Icc 0 1 := by
  unfold kappaScore
  constructor
  · nlinarith [mul_nonneg hκ.1 (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)), hu.1]
  · have hκu : κ * u ≤ 1 := (mul_le_of_le_one_left hu.1 hκ.2).trans hu.2
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hκu)]

/-- For `κ ≥ 0` the score is at most `1 + κ` times the probability. -/
theorem kappaScore_le_mul {κ : ℝ} (hκ : 0 ≤ κ) (u : ℝ) : kappaScore κ u ≤ (1 + κ) * u := by
  unfold kappaScore
  nlinarith [mul_nonneg hκ (sq_nonneg u)]

/-- For `κ ≥ 0` the score dominates a probability. -/
theorem le_kappaScore {κ u : ℝ} (hκ : 0 ≤ κ) (hu : u ∈ Set.Icc 0 1) : u ≤ kappaScore κ u := by
  unfold kappaScore
  nlinarith [mul_nonneg hκ (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))]

/-- Occupied-mass coefficient of an honest read under the `κ`-concave score. -/
noncomputable def kappaReserve (κ : ℝ) : ℝ := 1 + (1 + κ) ^ 2 / κ

/-- The reserve in closed form. -/
theorem kappaReserve_eq (κ : ℝ) : kappaReserve κ = 1 + (1 + κ) ^ 2 / κ := by
  unfold kappaReserve
  rfl

/-- At `κ = 1` the reserve is five. -/
theorem kappaReserve_one : kappaReserve 1 = 5 := by
  norm_num [kappaReserve]

/-- The reserve is nonnegative for a positive concavity. -/
theorem kappaReserve_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ kappaReserve κ := by
  unfold kappaReserve
  positivity

/-- Concavity absorbs the interference in a classical read into a linear occupied-mass charge.
For uniform output scores `w`, the mean of `kappaScore κ ∘ w` is its value at the mean of
`w` minus `κ` times the variance of `w`. This drop pays for interference between the two input
sectors, at the cost of the reserve `kappaReserve κ`, which grows like `1 / κ`. -/
theorem kappaScore_read_le [DecidableEq Y] {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (fallback : Y)
    (w : Y → ℝ) (hw : ∀ y, w y ∈ Set.Icc 0 1) (ψ : Option Y → ℂ) :
    ∑ y, kappaScore κ (w y) * readMass fallback {y} ψ ≤
      kappaScore κ (𝔼 y, w y) * (∑ u, ‖ψ u‖ ^ 2) +
        kappaReserve κ * ∑ y, ‖ψ (some y)‖ ^ 2 := by
  have hκ' : κ ∈ Set.Icc 0 1 := ⟨hκ.1.le, hκ.2⟩
  let μ := 𝔼 y, w y
  let v := 𝔼 y, (w y - μ) ^ 2
  let score := kappaScore κ ∘ w
  let occupied := ∑ y, ‖ψ (some y)‖ ^ 2
  let c := (1 + κ) ^ 2 / κ
  have hv : 0 ≤ v := Finset.expect_nonneg fun y _ => sq_nonneg _
  have ho : 0 ≤ occupied := Finset.sum_nonneg fun y _ => sq_nonneg _
  have hμ : μ ∈ Set.Icc 0 1 :=
    ⟨Finset.expect_nonneg (fun y _ => (hw y).1),
      Finset.expect_le Finset.univ_nonempty (fun y _ => (hw y).2)⟩
  have hs (y : Y) : score y ∈ Set.Icc 0 1 := kappaScore_mem_Icc hκ' (hw y)
  have hmean : (𝔼 y, score y) = kappaScore κ μ - κ * v := by
    have expand (y : Y) : score y = kappaScore κ μ + (1 + κ - 2 * κ * μ) * (w y - μ) -
        κ * (w y - μ) ^ 2 := by dsimp [score, kappaScore]; ring
    have centered : (𝔼 y, (w y - μ)) = 0 := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const, sub_self]
    simp_rw [expand, Finset.expect_sub_distrib, Finset.expect_add_distrib,
      Fintype.expect_const, ← Finset.mul_expect, centered, mul_zero, add_zero]
    rfl
  have hvar : (𝔼 y, (score y - (𝔼 z, score z)) ^ 2) ≤ (1 + κ) ^ 2 * v := by
    refine (expect_centered_sq_le score (kappaScore κ μ)).trans ?_
    rw [show (1 + κ) ^ 2 * v = 𝔼 y, (1 + κ) ^ 2 * (w y - μ) ^ 2 from Finset.mul_expect ..]
    apply Finset.expect_le_expect
    intro y _
    rw [show score y - kappaScore κ μ = (1 + κ - κ * (w y + μ)) * (w y - μ) by
      dsimp [score]; rw [kappaScore_sub]; ring, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hsum : w y + μ ≤ 2 := by linarith [(hw y).2, hμ.2]
    have h0 : 0 ≤ 1 + κ - κ * (w y + μ) := by
      nlinarith [mul_le_mul_of_nonneg_left hsum hκ'.1, hκ'.2]
    have h1 : 1 + κ - κ * (w y + μ) ≤ 1 + κ := by
      nlinarith [mul_nonneg hκ'.1 (add_nonneg (hw y).1 hμ.1)]
    exact pow_le_pow_left₀ h0 h1 2
  have hdrift := weighted_read_drift fallback score hs ψ
  dsimp only at hdrift
  nth_rw 1 [hmean] at hdrift
  have hroot : √((𝔼 y, (score y - (𝔼 z, score z)) ^ 2) * ‖ψ none‖ ^ 2) ≤
      (1 + κ) * √(v * ‖ψ none‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hvar (sq_nonneg _))).trans_eq ?_
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hκ.1])]
  have hamgm (a b : ℝ) : 2 * ((1 + κ) * a) * b ≤ κ * a ^ 2 + c * b ^ 2 := by
    have key : κ * a ^ 2 + (1 + κ) ^ 2 / κ * b ^ 2 - 2 * ((1 + κ) * a) * b =
        (κ * a - (1 + κ) * b) ^ 2 / κ := by
      have hκ0 : κ ≠ 0 := hκ.1.ne'
      field_simp
      ring
    nlinarith [div_nonneg (sq_nonneg (κ * a - (1 + κ) * b)) hκ.1.le]
  have hcross :
      2 * √((𝔼 y, (score y - (𝔼 z, score z)) ^ 2) * ‖ψ none‖ ^ 2) * √occupied ≤
        κ * (v * ‖ψ none‖ ^ 2) + c * occupied := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 2)) (Real.sqrt_nonneg occupied)
    have h' := hamgm √(v * ‖ψ none‖ ^ 2) √occupied
    rw [Real.sq_sqrt ho, Real.sq_sqrt (mul_nonneg hv (sq_nonneg ‖ψ none‖))] at h'
    linarith
  have hdrop : κ * (v * ‖ψ none‖ ^ 2) ≤ κ * (v * ∑ u, ‖ψ u‖ ^ 2) := by
    rw [Fintype.sum_option]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ho) hv) hκ.1.le
  change (∑ y, score y * readMass fallback {y} ψ) ≤
    kappaScore κ μ * (∑ u, ‖ψ u‖ ^ 2) + (1 + c) * occupied
  have h := add_le_add_right hcross occupied
  exact hdrift.trans (by linarith only [h, hdrop])

/-- Concavity absorbs the interference in a classical read into a linear occupied-mass charge.
This is `kappaScore_read_le` at `κ = 1`, where the reserve is five. -/
theorem coverageScore_read_le [DecidableEq Y] (fallback : Y) (w : Y → ℝ)
    (hw : ∀ y, w y ∈ Set.Icc 0 1) (ψ : Option Y → ℂ) :
    ∑ y, coverageScore (w y) * readMass fallback {y} ψ ≤
      coverageScore (𝔼 y, w y) * (∑ u, ‖ψ u‖ ^ 2) + 5 * ∑ y, ‖ψ (some y)‖ ^ 2 := by
  simpa only [kappaScore_one_left, kappaReserve_one] using
    kappaScore_read_le ⟨one_pos, le_rfl⟩ fallback w hw ψ

/-- Concave score on a probability interval of length `bound`. -/
noncomputable def scaledCoverageScore (bound value : ℝ) : ℝ :=
  bound * coverageScore (value / bound)

/-- `κ`-concave score on a probability interval of length `bound`. -/
noncomputable def scaledKappaScore (κ bound value : ℝ) : ℝ :=
  bound * kappaScore κ (value / bound)

/-- At `κ = 1` the scaled family reproduces `scaledCoverageScore`. -/
theorem scaledKappaScore_one_left (bound value : ℝ) :
    scaledKappaScore 1 bound value = scaledCoverageScore bound value := by
  rw [scaledKappaScore, scaledCoverageScore, kappaScore_one_left]

/-- The scaled `κ`-score dominates the original value and is at most `1 + κ` times that value. -/
theorem scaledKappaScore_bounds {κ : ℝ} (hκ : 0 ≤ κ) (bound value : ℝ) (hb : 0 < bound)
    (hv : value ∈ Set.Icc 0 bound) :
    value ≤ scaledKappaScore κ bound value ∧
      scaledKappaScore κ bound value ≤ (1 + κ) * value := by
  have hratio : value / bound ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hv.1 hb.le, (div_le_iff₀ hb).mpr (by simpa using hv.2)⟩
  have hidentity : bound * (value / bound) = value := by field_simp
  constructor
  · calc
      value = bound * (value / bound) := hidentity.symm
      _ ≤ scaledKappaScore κ bound value :=
        mul_le_mul_of_nonneg_left (le_kappaScore hκ hratio) hb.le
  · calc
      scaledKappaScore κ bound value ≤ bound * ((1 + κ) * (value / bound)) :=
        mul_le_mul_of_nonneg_left (kappaScore_le_mul hκ _) hb.le
      _ = (1 + κ) * value := by rw [mul_left_comm, hidentity]

/-- For `κ ∈ [0, 1]` the scaled `κ`-score is monotone up to its interval length `bound`. -/
theorem scaledKappaScore_le_scaledKappaScore {κ bound x y : ℝ} (hκ : κ ∈ Set.Icc 0 1)
    (hb : 0 < bound) (hy : y ≤ bound) (hxy : x ≤ y) :
    scaledKappaScore κ bound x ≤ scaledKappaScore κ bound y := by
  have hab : x / bound ≤ y / bound := div_le_div_of_nonneg_right hxy hb.le
  have hb1 : y / bound ≤ 1 := (div_le_one hb).mpr hy
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  generalize x / bound = a at hab
  generalize y / bound = b at hab hb1
  have slope : 0 ≤ (1 + κ) - κ * (a + b) := by
    nlinarith [mul_nonneg hκ.1 (by linarith : (0 : ℝ) ≤ 2 - a - b), hκ.2]
  unfold kappaScore
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) slope]

/-- The scaled score dominates the original value and is at most twice that value. -/
theorem scaledCoverageScore_bounds (bound value : ℝ) (hb : 0 < bound)
    (hv : value ∈ Set.Icc 0 bound) :
    value ≤ scaledCoverageScore bound value ∧ scaledCoverageScore bound value ≤ 2 * value := by
  simpa only [scaledKappaScore_one_left, one_add_one_eq_two] using
    scaledKappaScore_bounds zero_le_one bound value hb hv

/-- Upper-bounding every possible successor value by `bound` scales the occupied-mass
charge of an honest read by the same factor. The incoming `κ`-score is evaluated at the
ideal uniform mean of the successor values. -/
theorem scaledKappaScore_read_le [DecidableEq Y] {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (fallback : Y)
    (w : Y → ℝ) (bound : ℝ) (hb : 0 < bound) (hw : ∀ y, w y ∈ Set.Icc 0 bound)
    (ψ : Option Y → ℂ) :
    ∑ y, scaledKappaScore κ bound (w y) * readMass fallback {y} ψ ≤
      scaledKappaScore κ bound (𝔼 y, w y) * (∑ u, ‖ψ u‖ ^ 2) +
        (kappaReserve κ * bound) * ∑ y, ‖ψ (some y)‖ ^ 2 := by
  have hratio (y : Y) : w y / bound ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (hw y).1 hb.le, (div_le_iff₀ hb).mpr (by simpa using (hw y).2)⟩
  have h := mul_le_mul_of_nonneg_left
    (kappaScore_read_le hκ fallback (fun y => w y / bound) hratio ψ) hb.le
  have hmean : (𝔼 y, w y / bound) = (𝔼 y, w y) / bound := by
    simp only [div_eq_mul_inv, Finset.expect_mul]
  rw [hmean, Finset.mul_sum, mul_add] at h
  simpa only [scaledKappaScore, ← mul_assoc, mul_comm bound (kappaReserve κ)] using h

/-- Upper-bounding every possible successor value by `bound` scales the occupied-mass
charge of an honest read by the same factor. The incoming score is evaluated at the
ideal uniform mean of the successor values. -/
theorem scaledCoverageScore_read_le [DecidableEq Y] (fallback : Y) (w : Y → ℝ)
    (bound : ℝ) (hb : 0 < bound) (hw : ∀ y, w y ∈ Set.Icc 0 bound) (ψ : Option Y → ℂ) :
    ∑ y, scaledCoverageScore bound (w y) * readMass fallback {y} ψ ≤
      scaledCoverageScore bound (𝔼 y, w y) * (∑ u, ‖ψ u‖ ^ 2) +
        (5 * bound) * ∑ y, ‖ψ (some y)‖ ^ 2 := by
  simpa only [scaledKappaScore_one_left, kappaReserve_one] using
    scaledKappaScore_read_le ⟨one_pos, le_rfl⟩ fallback w bound hb hw ψ

open Classical in
/-- Probability that the mean candidate potential reaches the threshold at any prefix of the
remaining independent disclosures, including the present ledger. -/
noncomputable def ledgerCrossingProbability (parse : Y → View) (threshold : ℝ) :
    ℕ → Disclosures → ℝ
  | 0, d => if threshold ≤ meanCandidatePotential parse 0 d then 1 else 0
  | n + 1, d =>
      if threshold ≤ meanCandidatePotential parse (n + 1) d then 1
      else 𝔼 y, ledgerCrossingProbability parse threshold n (disclose d (parse y))

/-- The mean candidate potential is nonnegative. -/
theorem meanCandidatePotential_nonneg (parse : Y → View) (n : ℕ) (d : Disclosures) :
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

/-- An honest signing read controls the scaled `κ`-mean backward coverage whenever all
successor ledgers, including those that trigger a stopping rule, satisfy the supplied mean
bound. -/
theorem meanCandidatePotential_scaledKappa_read_le [DecidableEq Y] {κ : ℝ}
    (hκ : κ ∈ Set.Ioc 0 1) (parse : Y → View) (n : ℕ)
    (d : Disclosures) (bound : ℝ) (hb : 0 < bound)
    (hcap : ∀ y, meanCandidatePotential parse n (disclose d (parse y)) ≤ bound)
    (fallback : Y) (ψ : Option Y → ℂ) :
    ∑ y, scaledKappaScore κ bound (meanCandidatePotential parse n (disclose d (parse y))) *
        readMass fallback {y} ψ ≤
      scaledKappaScore κ bound (meanCandidatePotential parse (n + 1) d) *
        (∑ u, ‖ψ u‖ ^ 2) + (kappaReserve κ * bound) * ∑ y, ‖ψ (some y)‖ ^ 2 := by
  rw [meanCandidatePotential_succ]
  exact scaledKappaScore_read_le hκ fallback _ bound hb
    (fun y => ⟨meanCandidatePotential_nonneg parse n _, hcap y⟩) ψ

end SLHDSA.SHAKE128s.AdaptiveFors
