/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.ForsPotential
public import VCVio.Quantum.Oracle.Compressed.CheckedReadBound
import all VCVio.Quantum.Oracle.Compressed.CheckedReadBound

/-!
# Coherent queries at a fixed FORS disclosure ledger

In a response-character block of the compressed oracle, an occupied entry contributes its
candidate's backward coverage value. The increase in the square root of this weighted mass
is controlled by the mean value of a uniform raw digest at the current ledger.
-/

public section

open Matrix Quantum
open scoped BigOperators

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage
variable {Y : Type} [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

private theorem row_error (χ : AddChar Y ℂ) (ψ : Option Y → ℂ) (y : Y) :
    ‖(phaseCell Y χ *ᵥ ψ) (some y) - χ y * ψ (some y)‖ ^ 2 ≤
      (6 / Fintype.card Y) * ∑ u, ‖ψ u‖ ^ 2 := by
  classical
  let r (u : Option Y) := phaseCell Y χ (some y) u - if u = some y then χ y else 0
  have hr : ∑ u, ‖r u‖ ^ 2 ≤ 6 / Fintype.card Y := by
    simpa [r, checkedReadPhaseCell] using
      sum_norm_checkedReadPhaseCell_sub_sq_le χ (Or.inl (rfl : (1 : ℂ) = 1)) y
  have hd : (phaseCell Y χ *ᵥ ψ) (some y) - χ y * ψ (some y) = ∑ u, r u * ψ u := by
    simp [r, sub_mul, Finset.sum_sub_distrib, ite_mul, Matrix.mulVec, dotProduct]
  rw [hd]
  have ht := norm_sum_le Finset.univ (fun u => r u * ψ u)
  simp only [norm_mul] at ht
  exact ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)).trans
    (mul_le_mul_of_nonneg_right hr (by positivity))

/-- For a coherent query in a fixed address and response-character fibre, the increase in
the weighted occupied norm costs at most the square root of six times the mean candidate
score, times the norm of the entire incoming fibre. -/
theorem phaseCell_weighted_le (χ : AddChar Y ℂ) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y)
    (ψ : Option Y → ℂ) :
    Real.sqrt (∑ y, w y * ‖(phaseCell Y χ *ᵥ ψ) (some y)‖ ^ 2) ≤
      Real.sqrt (∑ y, w y * ‖ψ (some y)‖ ^ 2) +
        Real.sqrt (6 * (𝔼 y, w y) * ∑ u, ‖ψ u‖ ^ 2) := by
  let out (y : Y) := (phaseCell Y χ *ᵥ ψ) (some y)
  let ref (y : Y) := χ y * ψ (some y)
  let scale (v : Y → ℂ) : EuclideanSpace ℂ Y := WithLp.toLp 2 fun y => (√(w y) : ℂ) * v y
  have normScale (v : Y → ℂ) : ‖scale v‖ = √(∑ y, w y * ‖v y‖ ^ 2) := by
    simp [scale, EuclideanSpace.norm_eq, mul_pow, Real.sq_sqrt (hw _)]
  have hdecomp : scale out = scale ref + scale (out - ref) := by
    ext y
    change _ * out y = _ * ref y + _ * (out y - ref y)
    ring
  have herror : ∑ y, w y * ‖out y - ref y‖ ^ 2 ≤
      6 * (𝔼 y, w y) * ∑ u, ‖ψ u‖ ^ 2 := by
    calc
      _ ≤ ∑ y, w y * ((6 / Fintype.card Y) * ∑ u, ‖ψ u‖ ^ 2) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (row_error χ ψ y) (hw y)
      _ = _ := by rw [← Finset.sum_mul, Fintype.expect_eq_sum_div_card]; ring
  change √(∑ y, w y * ‖out y‖ ^ 2) ≤ _
  rw [← normScale, hdecomp]
  apply (norm_add_le ..).trans
  simp only [normScale, ref, norm_mul, AddChar.norm_apply, one_mul, Pi.sub_apply]
  exact add_le_add le_rfl (Real.sqrt_le_sqrt herror)

/-- The local coherent-query charge for the FORS backward potential at a fixed ledger.
Averaging over raw candidate answers includes all unused digest bits. -/
theorem completionPotential_query_le (parse : Y → View) (n : ℕ) (d : Disclosures)
    (χ : AddChar Y ℂ) (ψ : Option Y → ℂ) :
    let w (y : Y) := completionPotential parse (parse y) n d
    Real.sqrt (∑ y, w y * ‖(phaseCell Y χ *ᵥ ψ) (some y)‖ ^ 2) ≤
      Real.sqrt (∑ y, w y * ‖ψ (some y)‖ ^ 2) +
        Real.sqrt (6 * meanCandidatePotential parse n d * ∑ u, ‖ψ u‖ ^ 2) :=
  by
    simpa only [meanCandidatePotential] using phaseCell_weighted_le χ
      (fun y => completionPotential parse (parse y) n d)
      (fun _ => (completionPotential_mem_Icc ..).1) ψ

/-- The concave score used by honest signing has a coherent-query coefficient of twelve
against the mean of the original backward coverage probability. -/
theorem completionPotential_score_query_le (parse : Y → View) (n : ℕ) (d : Disclosures)
    (χ : AddChar Y ℂ) (ψ : Option Y → ℂ) :
    let w (y : Y) := coverageScore (completionPotential parse (parse y) n d)
    Real.sqrt (∑ y, w y * ‖(phaseCell Y χ *ᵥ ψ) (some y)‖ ^ 2) ≤
      Real.sqrt (∑ y, w y * ‖ψ (some y)‖ ^ 2) +
        Real.sqrt (12 * meanCandidatePotential parse n d * ∑ u, ‖ψ u‖ ^ 2) := by
  intro w
  have hscore : ∀ y, 0 ≤ w y := fun _ =>
    (coverageScore_mem_Icc (completionPotential_mem_Icc ..)).1
  have hmean : (𝔼 y, w y) ≤ 2 * meanCandidatePotential parse n d := by
    rw [meanCandidatePotential, Finset.mul_expect]
    exact Finset.expect_le_expect fun y _ => coverageScore_le_two_mul _
  refine (phaseCell_weighted_le χ w hscore ψ).trans ?_
  refine add_le_add le_rfl (Real.sqrt_le_sqrt ?_)
  calc
    6 * (𝔼 y, w y) * (∑ u, ‖ψ u‖ ^ 2) ≤
        6 * (2 * meanCandidatePotential parse n d) * (∑ u, ‖ψ u‖ ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmean (by norm_num : (0 : ℝ) ≤ 6))
        (Finset.sum_nonneg fun u _ => sq_nonneg ‖ψ u‖)
    _ = _ := by ring

end SLHDSA.SHAKE128s.AdaptiveFors
