/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Occupancy
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Occupancy
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionSigning
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Adaptive

/-!
# The mean coverage budget at a fresh signing read

The scaled backward mean changes with the honest digest. Averaging its score on the
unnormalized read branches charges at most five times the scale times the occupied mass.
Retiring the attempted frame's address family pays that charge.
-/

public section

open Quantum
open scoped BigOperators

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage

variable {X Y E R M : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype E] [Fintype R] [Nonempty R] [DecidableEq M]

/-- The mass of the scored backward mean after a fresh signing read. The randomizer is
uniform and the read's answer determines the successor ledger on each branch. -/
noncomputable def signingPostMeanScore (parse : Y → View) (bound : ℝ) (remaining : E → ℕ)
    (ledger : E → Disclosures) (addr : E → R → X) (fallback : Y)
    (ψ : E → Database X Y → ℂ) : ℝ :=
  𝔼 r, ∑ e,
    let a := addr e r
    ∑ t : Rest (Y := Y) a, ∑ y,
      scaledCoverageScore bound
        (meanCandidatePotential parse (remaining e) (disclose (ledger e) (parse y))) *
          readMass fallback {y} (fibre ψ e a t)

omit [DecidableEq M] in
private theorem signingPostMeanScore_le_add_occupied (parse : Y → View) (bound : ℝ)
    (hbound : 0 < bound) (remaining : E → ℕ) (ledger : E → Disclosures)
    (hcap : ∀ e y,
      meanCandidatePotential parse (remaining e) (disclose (ledger e) (parse y)) ≤ bound)
    (addr : E → R → X) (fallback : Y) (ψ : E → Database X Y → ℂ) :
    signingPostMeanScore parse bound remaining ledger addr fallback ψ ≤
      (∑ e, scaledCoverageScore bound (meanCandidatePotential parse (remaining e + 1)
        (ledger e)) * ∑ D, ‖ψ e D‖ ^ 2) + 5 * bound * signingOccupiedMass addr ψ := by
  classical
  let prior (e : E) :=
    scaledCoverageScore bound (meanCandidatePotential parse (remaining e + 1) (ledger e))
  let occupied (r : R) (e : E) := ∑ t : Rest (Y := Y) (addr e r), ∑ y,
    ‖fibre ψ e (addr e r) t (some y)‖ ^ 2
  have weighted :
      signingPostMeanScore parse bound remaining ledger addr fallback ψ ≤
        𝔼 r, ∑ e, (prior e * (∑ D, ‖ψ e D‖ ^ 2) + 5 * bound * occupied r e) := by
    apply Finset.expect_le_expect
    intro r _
    apply Finset.sum_le_sum
    intro e _
    refine (Finset.sum_le_sum fun t _ =>
      meanCandidatePotential_scaled_read_le parse (remaining e) (ledger e) bound hbound
        (hcap e) fallback (fibre ψ e (addr e r) t)).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, occupied, prior]
    congr 1
    rw [← (Equiv.funSplitAt (addr e r) (Option Y)).symm.sum_comp (fun D => ‖ψ e D‖ ^ 2),
      Fintype.sum_prod_type_right]
    rfl
  have hW : ∑ r, ∑ e, occupied r e =
      ∑ e, ∑ D, ((Finset.univ.filter fun r => (D (addr e r)).isSome).card : ℝ) *
        ‖ψ e D‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [occupied, sum_filled]
  apply weighted.trans_eq
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect, signingOccupiedMass]
  rw [Fintype.expect_eq_sum_div_card, hW]

/-- After the first signature of a frame, its retired occupancy pays for the increase of
the scaled backward mean summed over the honest read outcomes. The ceiling on the
successor mean must hold for every answer. -/
theorem signingPostMeanScore_add_occupancy_le (parse : Y → View) (bound : ℝ)
    (hbound : 0 < bound) (remaining : E → ℕ) (ledger : E → Disclosures)
    (hcap : ∀ e y,
      meanCandidatePotential parse (remaining e) (disclose (ledger e) (parse y)) ≤ bound)
    (addr : R × M ↪ X) (signed : E → Finset M) (frame : E → M)
    (fresh : ∀ e, frame e ∉ signed e) (fallback : Y) (ψ : E → Database X Y → ℂ) :
    let sample e r := addr (r, frame e)
    let rate := 5 * bound / (Fintype.card R : ℝ)
    signingPostMeanScore parse bound remaining ledger sample fallback ψ +
      rate * signingPostOccupancy
        (fun e => unsignedFrameCells addr (insert (frame e) (signed e))) sample fallback ψ ≤
      (∑ e, scaledCoverageScore bound (meanCandidatePotential parse (remaining e + 1)
        (ledger e)) * ∑ D, ‖ψ e D‖ ^ 2) +
      rate * occupancyMass (fun e => unsignedFrameCells addr (signed e)) ψ := by
  intro sample rate
  have drop := signingPostOccupancy_add_family_eq (fun e => unsignedFrameCells addr (signed e))
    (fun e => frameFamily addr (frame e))
    (fun e r => (mem_unsignedFrameCells_iff addr _ r _).2 (fresh e)) fallback ψ
  simp_rw [← unsignedFrameCells_insert] at drop
  have gain := signingPostMeanScore_le_add_occupied parse bound hbound remaining ledger hcap
    sample fallback ψ
  rw [← drop, mul_add, ← mul_assoc]
  have hN : (Fintype.card R : ℝ) ≠ 0 := by positivity
  rw [show rate * Fintype.card R = 5 * bound from div_mul_cancel₀ _ hN]
  change (signingPostMeanScore _ _ _ _ sample _ _ + _) ≤
    _ + (_ + 5 * bound * signingOccupiedMass sample ψ)
  rw [add_comm _ (5 * bound * signingOccupiedMass sample ψ), ← add_assoc]
  exact add_le_add gain le_rfl

end SLHDSA.SHAKE128s.AdaptiveFors
