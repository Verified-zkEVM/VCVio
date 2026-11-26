/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.AdaptiveFors
public import Mathlib.Algebra.Order.BigOperators.Expect
import all HashSig.SLHDSA.SHAKE128s.Quantum.AdaptiveFors

/-!
# Backward potential for a fixed FORS candidate

The horizon counts fresh independent digest draws. The value at zero is the terminal
coverage test. The one-step increase in that test records first completion, since
disclosing leaves preserves coverage.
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

/-- Probability that the very next independent read first completes the candidate. -/
noncomputable def nextCompletion (parse : Y → View) (v : View) (d : Disclosures) : ℝ := by
  classical exact 𝔼 y, if ¬ Covered d v ∧ Covered (disclose d (parse y)) v then (1 : ℝ) else 0

private theorem nextCompletion_eq_sub (parse : Y → View) (v : View) (d : Disclosures) :
    nextCompletion parse v d =
      (𝔼 y, coveredIndicator v (disclose d (parse y))) - coveredIndicator v d := by
  classical
  rw [← Fintype.expect_const (ι := Y) (coveredIndicator v d), ← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro y _
  by_cases h : Covered d v
  · simp [coveredIndicator, h, covered_disclose _ h]
  · simp [coveredIndicator, h]

private theorem firstCompletion_eq_increment (parse : Y → View) (v : View) (n : ℕ)
    (d : Disclosures) :
    disclosureAverage parse (nextCompletion parse v) n d =
      completionPotential parse v (n + 1) d - completionPotential parse v n d := by
  induction n generalizing d with
  | zero => exact nextCompletion_eq_sub parse v d
  | succ n ih =>
    change (𝔼 y, disclosureAverage _ _ n (disclose d (parse y))) =
      (𝔼 y, completionPotential _ _ (n + 1) (disclose d (parse y))) -
      (𝔼 y, completionPotential _ _ n (disclose d (parse y)))
    simp_rw [ih]
    exact Finset.expect_sub_distrib ..

/-- The sum of the first-completion probabilities equals the final coverage probability
minus initial coverage, for every ledger, horizon and fixed target. -/
theorem sum_firstCompletion (parse : Y → View) (v : View) (p : ℕ) (d : Disclosures) :
    ∑ n ∈ Finset.range p, disclosureAverage parse (nextCompletion parse v) n d =
      completionPotential parse v p d - coveredIndicator v d := by
  induction p with
  | zero => simp [completionPotential, disclosureAverage]
  | succ p ih => rw [Finset.sum_range_succ, ih, firstCompletion_eq_increment]; ring

/-- An honest compressed read from a wholly empty signer cell preserves the backward
potential in expectation, including its incoming subnormalized mass. -/
theorem weighted_read_empty [DecidableEq Y] (parse : Y → View) (fallback : Y)
    (v : View) (n : ℕ) (d : Disclosures) (z : ℂ) :
    ∑ y, completionPotential parse v n (disclose d (parse y)) *
        readMass fallback {y} (Pi.single none z) =
      completionPotential parse v (n + 1) d * ‖z‖ ^ 2 := by
  simp only [readMass_empty, Finset.card_singleton, Nat.cast_one, completionPotential,
    disclosureAverage, Fintype.expect_eq_sum_div_card, div_eq_mul_inv, ← Finset.sum_mul]
  ring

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

private theorem weighted_read [DecidableEq Y] (fallback : Y) (w : Y → ℝ) (ψ : Option Y → ℂ) :
    ∑ y, w y * readMass fallback {y} ψ =
      ∑ u, w (u.getD fallback) * ‖(cellCompress Y *ᵥ ψ) u‖ ^ 2 := by
  simp only [readMass_eq, Finset.mul_sum, Finset.mem_singleton]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp [mul_ite, Finset.sum_ite_eq]

private theorem weighted_empty [DecidableEq Y] (fallback : Y) (w : Y → ℝ) (z : ℂ) :
    ∑ u, w (u.getD fallback) * ‖(cellCompress Y *ᵥ Pi.single none z) u‖ ^ 2 =
      (𝔼 y, w y) * ‖z‖ ^ 2 := by
  rw [← weighted_read]
  simp only [readMass_empty, Finset.card_singleton, Nat.cast_one, Fintype.expect_eq_sum_div_card,
    div_eq_mul_inv, ← Finset.sum_mul]
  ring

private theorem centered_cross (a b : ℂ) (w : ℝ) (hw : |w| ≤ 1) :
    w * ‖a + b‖ ^ 2 ≤ w * ‖a‖ ^ 2 + 2 * (|w| * ‖a‖) * ‖b‖ + ‖b‖ ^ 2 := by
  have plus := norm_add_le a b
  have minus : ‖a‖ - ‖b‖ ≤ ‖a + b‖ := by
    have := norm_sub_le (a + b) b
    simpa using (sub_le_iff_le_add.mpr this)
  have mixed : 2 * ‖a‖ * ‖b‖ ≥ ‖a‖ ^ 2 - ‖a + b‖ ^ 2 := by
    by_cases h : ‖b‖ ≤ ‖a‖
    · nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr h) minus 2, sq_nonneg ‖b‖]
    · nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (norm_nonneg a),
        sq_nonneg ‖a + b‖, mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  rcases le_total 0 w with h | h
  · rw [abs_of_nonneg h] at *
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) plus 2) h,
      mul_le_mul_of_nonneg_right hw (sq_nonneg ‖b‖)]
  · rw [abs_of_nonpos h]
    nlinarith [mul_le_mul_of_nonpos_left mixed h, sq_nonneg ‖b‖]

/-- Drift of a bounded score in an honest compressed read. The empty-sector term is
the uniform answer mean. Coherence with occupied cells costs at most twice the product
of the uniform standard deviation, the empty amplitude and the occupied norm. -/
theorem weighted_read_drift [DecidableEq Y] (fallback : Y) (w : Y → ℝ)
    (hw : ∀ y, w y ∈ Set.Icc 0 1) (ψ : Option Y → ℂ) :
    let μ := 𝔼 y, w y
    let occupied := ∑ y, ‖ψ (some y)‖ ^ 2
    ∑ y, w y * readMass fallback {y} ψ ≤
      μ * (∑ u, ‖ψ u‖ ^ 2) +
        2 * Real.sqrt ((𝔼 y, (w y - μ) ^ 2) * ‖ψ none‖ ^ 2) * Real.sqrt occupied + occupied := by
  classical
  intro μ occupied
  let a : Option Y → ℂ := Pi.single none (ψ none)
  let b : Option Y → ℂ := fun u => u.elim 0 (fun y => ψ (some y))
  let A := cellCompress Y *ᵥ a
  let C := cellCompress Y *ᵥ b
  let g (u : Option Y) := w (u.getD fallback) - μ
  have hab : ψ = a + b := by ext i; cases i <;> simp [a, b]
  have normC : ∑ u, ‖C u‖ ^ 2 = occupied := by
    rw [show C = cellCompress Y *ᵥ b from rfl, cell_mass, Fintype.sum_option]
    simp [occupied, b]
  have hμ : μ ∈ Set.Icc 0 1 :=
    ⟨Finset.expect_nonneg (fun y _ => (hw y).1),
      Finset.expect_le Finset.univ_nonempty (fun y _ => (hw y).2)⟩
  have hg (u) : |g u| ≤ 1 := abs_le.mpr
    ⟨by dsimp [g]; linarith [(hw (u.getD fallback)).1, hμ.2],
      by dsimp [g]; linarith [(hw (u.getD fallback)).2, hμ.1]⟩
  have zeroMean : (𝔼 y, (w y - μ)) = 0 := by
    rw [Finset.expect_sub_distrib, Fintype.expect_const, sub_self]
  have empty : ∑ u, g u * ‖A u‖ ^ 2 = 0 := by
    rw [show (∑ u, g u * ‖A u‖ ^ 2) = _ from weighted_empty fallback (fun y => w y - μ) (ψ none),
      zeroMean, zero_mul]
  have varEq : ∑ u, (|g u| * ‖A u‖) ^ 2 = (𝔼 y, (w y - μ) ^ 2) * ‖ψ none‖ ^ 2 := by
    simp only [mul_pow, sq_abs]
    exact weighted_empty fallback (fun y => (w y - μ) ^ 2) (ψ none)
  have cross := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun u => |g u| * ‖A u‖) (fun u => ‖C u‖)
  rw [varEq, normC] at cross
  have drift := Finset.sum_le_sum (s := Finset.univ)
    (fun u _ => centered_cross (A u) (C u) (g u) (hg u))
  simp only [Finset.sum_add_distrib, empty, zero_add, normC] at drift
  have factor (u) : 2 * (|g u| * ‖A u‖) * ‖C u‖ = 2 * (|g u| * ‖A u‖ * ‖C u‖) := by ring
  simp_rw [factor] at drift
  rw [← Finset.mul_sum] at drift
  have split (u : Option Y) :
      w (u.getD fallback) * ‖(cellCompress Y *ᵥ ψ) u‖ ^ 2 =
        μ * ‖(cellCompress Y *ᵥ ψ) u‖ ^ 2 + g u * ‖A u + C u‖ ^ 2 := by
    rw [hab, mulVec_add, Pi.add_apply]
    dsimp only [A, C, g]
    ring
  rw [weighted_read, Finset.sum_congr rfl (fun u _ => split u), Finset.sum_add_distrib,
    ← Finset.mul_sum, cell_mass]
  linarith

/-- Conditional variance of the candidate value across the next independent signing read. -/
noncomputable def signingVariance (parse : Y → View) (v : View) (n : ℕ) (d : Disclosures) : ℝ :=
  𝔼 y, ((completionPotential parse v n (disclose d (parse y)) -
    completionPotential parse v (n + 1) d) ^ 2)

/-- The honest signing-read drift for the backward FORS value on one database fibre. -/
theorem completionPotential_read_le [DecidableEq Y] (parse : Y → View) (v : View)
    (n : ℕ) (d : Disclosures) (fallback : Y) (ψ : Option Y → ℂ) :
    let filled := ∑ y, ‖ψ (some y)‖ ^ 2
    ∑ y, completionPotential parse v n (disclose d (parse y)) * readMass fallback {y} ψ ≤
      completionPotential parse v (n + 1) d * (∑ u, ‖ψ u‖ ^ 2) +
        2 * Real.sqrt (signingVariance parse v n d * ‖ψ none‖ ^ 2) * Real.sqrt filled + filled :=
  weighted_read_drift fallback _ (fun _ => completionPotential_mem_Icc ..) ψ

/-- Expected sum of the successive conditional variances down the independent signing tree. -/
noncomputable def totalSigningVariance (parse : Y → View) (v : View) : ℕ → Disclosures → ℝ
  | 0, _ => 0
  | n + 1, d => signingVariance parse v n d +
      𝔼 y, totalSigningVariance parse v n (disclose d (parse y))

/-- Over the full independent disclosure horizon, the expected cumulative conditional
variance equals the variance of the terminal coverage bit. -/
theorem totalSigningVariance_eq (parse : Y → View) (v : View) (p : ℕ) (d : Disclosures) :
    totalSigningVariance parse v p d =
      completionPotential parse v p d * (1 - completionPotential parse v p d) := by
  classical
  induction p generalizing d with
  | zero =>
    simp only [totalSigningVariance, completionPotential, disclosureAverage, coveredIndicator]
    split <;> norm_num
  | succ p ih =>
    let w (y : Y) := completionPotential parse v p (disclose d (parse y))
    let μ := completionPotential parse v (p + 1) d
    simp only [totalSigningVariance, signingVariance, ih]
    change (𝔼 y, ((w y - μ) ^ 2)) + (𝔼 y, (w y * (1 - w y))) = μ * (1 - μ)
    rw [← Finset.expect_add_distrib]
    have algebra (y) : (w y - μ) ^ 2 + w y * (1 - w y) = w y * (1 - 2 * μ) + μ ^ 2 := by ring
    simp_rw [algebra]
    rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.expect_mul]
    change μ * (1 - 2 * μ) + μ ^ 2 = _
    ring

end SLHDSA.SHAKE128s.AdaptiveFors
