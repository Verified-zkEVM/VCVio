/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Union
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Adaptive

/-!
# Reading a fresh terminal digest

In a table of actual raw answers the decompressed cell has zero amplitude on the empty
symbol. The honest read on such a fibre returns a covered answer with amplitude bounded by
the recorded coverage amplitude plus the uniform covered fraction's square root times the
empty-cell amplitude. The ledger can have unused signing budget.
-/

public section

open Quantum Matrix
open scoped BigOperators

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage
variable {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- The selected cell of a decompressed total table has no empty-symbol amplitude. -/
def validReadCell (ψ : Option Y → ℂ) : Prop := (cellCompress Y *ᵥ ψ) none = 0

omit [Nonempty Y] in
/-- An empty compressed cell represents a uniform total-table entry. -/
theorem validReadCell_empty (z : ℂ) : validReadCell (Pi.single none z : Option Y → ℂ) := by
  simp [validReadCell, mulVec, dotProduct, Pi.single_apply]

/-- Revealing an honest read preserves total-table validity on the selected cell in each
answer branch. -/
theorem validReadCell_readBranch (fallback y : Y) {ψ : Option Y → ℂ} (h : validReadCell ψ) :
    validReadCell (readBranch fallback y ψ) := by
  unfold validReadCell readBranch
  simp only [mulVec_mulVec, cellCompress_mul_self, one_mulVec]
  simp [show (cellCompress Y *ᵥ ψ) none = 0 from h]

/-- Each response-character block preserves total-table validity on its queried cell. -/
theorem validReadCell_phaseCell [AddCommGroup Y] (χ : AddChar Y ℂ)
    {ψ : Option Y → ℂ} (h : validReadCell ψ) : validReadCell (phaseCell Y χ *ᵥ ψ) := by
  unfold validReadCell
  rw [phaseCell, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_mulVec _ (cellCompress Y) (cellCompress Y), cellCompress_mul_self, one_mulVec,
    mulVec_diagonal]
  rw [show (cellCompress Y *ᵥ ψ) none = 0 from h, mul_zero]

/-- The honest terminal read on a valid fibre, for any accepted subset of full raw answers. -/
theorem sqrt_readMass_le (fallback : Y) (s : Finset Y) (ψ : Option Y → ℂ) (h : validReadCell ψ) :
    √(readMass fallback s ψ) ≤ √(∑ y ∈ s, ‖ψ (some y)‖ ^ 2) +
      √((s.card : ℝ) / Fintype.card Y * ‖ψ none‖ ^ 2) := by
  have hzero : (cellCompress Y *ᵥ ψ) none = 0 := h
  have amp : cellAmp Y ≠ 0 := by
    intro hz
    have hN := cellAmp_mul_self Y
    simp [hz] at hN
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card Y : ℂ) ≠ 0) hN.symm
  have hs : ∑ y, ψ (some y) = 0 := by
    simpa [mulVec, dotProduct, Fintype.sum_option, ← Finset.mul_sum, amp] using hzero
  have component (y : Y) : (cellCompress Y *ᵥ ψ) (some y) = ψ (some y) + cellAmp Y * ψ none := by
    simp [mulVec, dotProduct, Fintype.sum_option, sub_mul, Finset.sum_sub_distrib,
      ite_mul, ← Finset.mul_sum, hs, add_comm]
  have read : readMass fallback s ψ = ∑ y ∈ s, ‖ψ (some y) + cellAmp Y * ψ none‖ ^ 2 := by
    rw [readMass_eq, Fintype.sum_option]
    simp [hzero, component]
  rw [read]
  let x : EuclideanSpace ℂ s := WithLp.toLp 2 fun i => ψ (some i.val)
  let b : EuclideanSpace ℂ s := WithLp.toLp 2 fun _ => cellAmp Y * ψ none
  have bound := norm_add_le x b
  simp only [EuclideanSpace.norm_eq, PiLp.add_apply, x, b] at bound
  rw [Finset.sum_coe_sort s (fun y => ‖ψ (some y) + cellAmp Y * ψ none‖ ^ 2),
    Finset.sum_coe_sort s (fun y => ‖ψ (some y)‖ ^ 2)] at bound
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, norm_mul, mul_pow, norm_cellAmp_sq, div_eq_mul_inv, mul_assoc] using bound

omit [DecidableEq Y] in
private theorem covered_value (parse : Y → View) (v : View) (n : ℕ) (d : Disclosures)
    (hv : Covered d v) : completionPotential parse v n d = 1 := by
  classical
  induction n generalizing d with
  | zero => simp [completionPotential, disclosureAverage, coveredIndicator, hv]
  | succ n ih =>
    change (𝔼 y, completionPotential parse v n (disclose d (parse y))) = 1
    simp only [ih _ (covered_disclose _ hv), Fintype.expect_const]

open Classical in
/-- On a valid fibre, reading an eligible forgery address costs at most the square root
of the backward mean times the empty-cell amplitude beyond the joint `κ`-score. -/
theorem unionKappaScore_terminal_read_mean_le {X : Type} [DecidableEq X] {κ : ℝ}
    (hκ : κ ∈ Set.Icc 0 1) (parse : Y → View) (τ : ℝ)
    (n : ℕ) (d : Disclosures) (eligible : Finset X) (D : Database X Y) (a : X)
    (fresh : a ∈ eligible) (fallback : Y)
    (ψ : Option Y → ℂ) (valid : validReadCell ψ) :
    √(readMass fallback (Finset.univ.filter fun y => Covered d (parse y)) ψ) ≤
      √(∑ u, kappaScore κ (unionProbability parse τ
        (eligibleViews parse eligible (Function.update D a u)) n d) * ‖ψ u‖ ^ 2) +
        √(meanCandidatePotential parse n d * ‖ψ none‖ ^ 2) := by
  classical
  let s := Finset.univ.filter fun y => Covered d (parse y)
  have dens : (s.card : ℝ) / Fintype.card Y ≤ meanCandidatePotential parse n d := by
    rw [meanCandidatePotential, Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      (s.card : ℝ) = ∑ y ∈ s, completionPotential parse (parse y) n d := by
        rw [Finset.sum_congr rfl (fun y hy =>
          covered_value parse _ n d (Finset.mem_filter.mp hy).2)]
        simp [s]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
        (completionPotential_mem_Icc ..).1
  let f (u : Option Y) := kappaScore κ (unionProbability parse τ
    (eligibleViews parse eligible (Function.update D a u)) n d)
  have marked (y : Y) (hy : y ∈ s) : f (some y) = 1 := by
    dsimp only [f]
    rw [unionProbability_of_covered parse τ _ ?_ n d (Finset.mem_filter.mp hy).2,
      kappaScore_one_right]
    rw [eligibleViews_update]
    simp [fresh]
  have hn u : 0 ≤ f u := (kappaScore_mem_Icc hκ (unionProbability_mem_Icc ..)).1
  apply (sqrt_readMass_le fallback s ψ valid).trans
  apply add_le_add (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right dens (sq_nonneg _)))
  change (∑ y ∈ s, ‖ψ (some y)‖ ^ 2) ≤ ∑ u, f u * ‖ψ u‖ ^ 2
  rw [Fintype.sum_option]
  apply le_add_of_nonneg_of_le (mul_nonneg (hn _) (sq_nonneg _))
  calc
    _ = ∑ y ∈ s, f (some y) * ‖ψ (some y)‖ ^ 2 :=
      Finset.sum_congr rfl fun y hy => by rw [marked y hy, one_mul]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      mul_nonneg (hn _) (sq_nonneg _)

open Classical in
/-- On a valid fibre, reading an eligible forgery address costs at most the square root
of the backward mean times the empty-cell amplitude beyond the joint score. -/
theorem unionScore_terminal_read_mean_le {X : Type} [DecidableEq X] (parse : Y → View) (τ : ℝ)
    (n : ℕ) (d : Disclosures) (eligible : Finset X) (D : Database X Y) (a : X)
    (fresh : a ∈ eligible) (fallback : Y)
    (ψ : Option Y → ℂ) (valid : validReadCell ψ) :
    √(readMass fallback (Finset.univ.filter fun y => Covered d (parse y)) ψ) ≤
      √(∑ u, coverageScore (unionProbability parse τ
        (eligibleViews parse eligible (Function.update D a u)) n d) * ‖ψ u‖ ^ 2) +
        √(meanCandidatePotential parse n d * ‖ψ none‖ ^ 2) := by
  simpa only [kappaScore_one_left] using unionKappaScore_terminal_read_mean_le
    ⟨zero_le_one, le_rfl⟩ parse τ n d eligible D a fresh fallback ψ valid

open Classical in
/-- Below the ledger threshold, the threshold bounds the empty-cell contribution to
reading an eligible forgery address. -/
theorem unionScore_terminal_read_le {X : Type} [DecidableEq X] (parse : Y → View) (τ : ℝ)
    (n : ℕ) (d : Disclosures) (eligible : Finset X) (D : Database X Y) (a : X)
    (fresh : a ∈ eligible) (live : meanCandidatePotential parse n d < τ) (fallback : Y)
    (ψ : Option Y → ℂ) (valid : validReadCell ψ) :
    √(readMass fallback (Finset.univ.filter fun y => Covered d (parse y)) ψ) ≤
      √(∑ u, coverageScore (unionProbability parse τ
        (eligibleViews parse eligible (Function.update D a u)) n d) * ‖ψ u‖ ^ 2) +
        √(τ * ‖ψ none‖ ^ 2) :=
  (unionScore_terminal_read_mean_le parse τ n d eligible D a fresh fallback ψ valid).trans
    (add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right live.le (sq_nonneg _))) _)

end SLHDSA.SHAKE128s.AdaptiveFors
