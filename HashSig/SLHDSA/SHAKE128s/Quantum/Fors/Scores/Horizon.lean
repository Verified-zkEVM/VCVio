/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionQuery

/-!
# The FORS scores grow with the disclosure horizon

One more independent disclosure can only complete more candidates: a covered view stays covered
(`covered_disclose`). So the completion potential of a candidate, the mean candidate potential, the
probability of the joint crossing-or-coverage event, and the joint `κ`-score of a database are all
monotone in the number of disclosures still to come. A threshold crossing at a prefix of the
shorter horizon is a crossing at the same prefix of the longer one, since the mean candidate
potential there is larger.

## Main statements

* `meanCandidatePotential_le_succ`, `unionProbability_le_succ`;
* `kappaDatabaseScore_le_succ`: the joint `κ`-score at horizon `n` is at most the score at
  horizon `n + 1`, for every threshold.
-/

public section

open scoped BigOperators

namespace SLHDSA.SHAKE128s.AdaptiveFors

open Quantum ForsCoverage

section horizon

variable {Y : Type} [Fintype Y] [Nonempty Y]

/-- The probability that the remaining disclosures complete a candidate grows with their
number. -/
theorem completionPotential_le_succ (parse : Y → View) (v : View) (n : ℕ) (d : Disclosures) :
    completionPotential parse v n d ≤ completionPotential parse v (n + 1) d := by
  induction n generalizing d with
  | zero =>
    rw [completionPotential_zero, completionPotential_succ]
    by_cases h : Covered d v
    · simp only [completionPotential_zero, coveredIndicator_of_covered h,
        coveredIndicator_of_covered (covered_disclose _ h)]
      simp
    · rw [coveredIndicator_of_not_covered h]
      exact Finset.expect_nonneg fun y _ => (completionPotential_mem_Icc ..).1
  | succ n ih =>
    rw [completionPotential_succ, completionPotential_succ (n := n + 1)]
    exact Finset.expect_le_expect fun y _ => ih _

/-- The mean candidate potential grows with the disclosure horizon. -/
theorem meanCandidatePotential_le_succ (parse : Y → View) (n : ℕ) (d : Disclosures) :
    meanCandidatePotential parse n d ≤ meanCandidatePotential parse (n + 1) d :=
  Finset.expect_le_expect fun y _ => completionPotential_le_succ parse (parse y) n d

/-- The probability of a threshold crossing at some prefix, or of coverage of a recorded view at
the horizon, grows with the horizon. -/
theorem unionProbability_le_succ (parse : Y → View) (τ : ℝ) (S : Finset View) (n : ℕ)
    (d : Disclosures) :
    unionProbability parse τ S n d ≤ unionProbability parse τ S (n + 1) d := by
  classical
  induction n generalizing d with
  | zero =>
    by_cases hc : τ ≤ meanCandidatePotential parse (0 + 1) d
    · rw [unionProbability_succ, ite_eq_left hc]
      exact (unionProbability_mem_Icc parse τ S 0 d).2
    have hτ : ¬ τ ≤ meanCandidatePotential parse 0 d := fun h =>
      hc (h.trans (meanCandidatePotential_le_succ parse 0 d))
    rw [unionProbability_succ, ite_eq_right hc, unionProbability_zero]
    split_ifs with h
    · obtain ⟨v, hv, hcov⟩ := h.resolve_left hτ
      have one (y : Y) : unionProbability parse τ S 0 (disclose d (parse y)) = 1 := by
        rw [unionProbability_zero, ite_eq_left (Or.inr ⟨v, hv, covered_disclose _ hcov⟩)]
      simp [one]
    · exact Finset.expect_nonneg fun y _ => (unionProbability_mem_Icc ..).1
  | succ n ih =>
    by_cases hc : τ ≤ meanCandidatePotential parse (n + 1 + 1) d
    · rw [unionProbability_succ (n := n + 1), ite_eq_left hc]
      exact (unionProbability_mem_Icc ..).2
    have hτ : ¬ τ ≤ meanCandidatePotential parse (n + 1) d := fun h =>
      hc (h.trans (meanCandidatePotential_le_succ parse (n + 1) d))
    rw [unionProbability_succ, unionProbability_succ, ite_eq_right hc, ite_eq_right hτ]
    exact Finset.expect_le_expect fun y _ => ih _

end horizon

/-- For `κ ∈ [0, 1]` the `κ`-score is monotone on the unit interval. -/
theorem kappaScore_le_kappaScore {κ a b : ℝ} (hκ : κ ∈ Set.Icc 0 1) (hb : b ≤ 1)
    (hab : a ≤ b) : kappaScore κ a ≤ kappaScore κ b := by
  have h := kappaScore_sub κ b a
  nlinarith [hκ.1, hκ.2, mul_nonneg hκ.1 (sub_nonneg.2 hab)]

/-- **Horizon monotonicity of the joint `κ`-score.** One more disclosure still to come does not
lower the joint `κ`-score of a database, at any threshold. -/
theorem kappaDatabaseScore_le_succ {X Y : Type} [Fintype Y] [Nonempty Y] {κ : ℝ}
    (hκ : κ ∈ Set.Icc 0 1) (parse : Y → View) (τ : ℝ) (n : ℕ)
    (d : Disclosures) (eligible : Finset X) (db : Database X Y) :
    kappaDatabaseScore κ parse τ n d eligible db ≤
      kappaDatabaseScore κ parse τ (n + 1) d eligible db := by
  rw [kappaDatabaseScore_eq_kappaScore, kappaDatabaseScore_eq_kappaScore]
  exact kappaScore_le_kappaScore hκ (unionProbability_mem_Icc ..).2 (unionProbability_le_succ ..)

end SLHDSA.SHAKE128s.AdaptiveFors
