/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Union
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.SigningAddresses
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Adaptive

/-!
# The score of a signing read at one address

The fixed-address bound sums the coverage score over the read outcomes on one
database fibre. The incoming occupied mass averages the addressed-cell occupancy
over the randomizer.
-/

public section

open Quantum
open scoped BigOperators

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage
variable {X Y E R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] [Fintype E] [Fintype R]

private abbrev restore (a : X) (t : Rest (Y := Y) a) (u : Option Y) : Database X Y :=
  (Equiv.funSplitAt a (Option Y)).symm (u, t)

omit [Fintype X] [Fintype Y] [DecidableEq Y] [Nonempty Y] in
private theorem restore_update (a : X) (t : Rest (Y := Y) a) (u : Option Y) :
    Function.update (restore a t none) a u = restore a t u := by
  funext i
  by_cases h : i = a <;> simp [restore, Equiv.funSplitAt_symm_apply, h]

omit [Fintype X] in
private theorem fibre_score_le {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (parse : Y → View) (τ : ℝ)
    (n : ℕ) (d : Disclosures)
    (eligible : Finset X) (a : X) (t : Rest (Y := Y) a) (fallback : Y) (φ : Option Y → ℂ) :
    (∑ y, ∑ u, kappaScore κ (unionProbability parse τ
        (eligibleViews parse (eligible.erase a) (restore a t u)) n (disclose d (parse y))) *
        ‖readBranch fallback y φ u‖ ^ 2) ≤
      (∑ u, kappaScore κ (unionProbability parse τ (eligibleViews parse eligible (restore a t u))
        (n + 1) d) * ‖φ u‖ ^ 2) + kappaReserve κ * ∑ y, ‖φ (some y)‖ ^ 2 := by
  have same (u) := eligibleViews_erase_update parse eligible (restore a t none) a u
  simp only [restore_update] at same
  simp_rw [same, ← Finset.mul_sum]
  simpa only [restore_update, readMass, Finset.sum_singleton] using
    unionKappaScore_sign_read_le hκ parse τ n d eligible (restore a t none) a fallback φ

/-- Incoming mass on the occupied cell of a uniformly selected signing address. -/
noncomputable def signingOccupiedMass (addr : E → R → X) (ψ : E → Database X Y → ℂ) : ℝ :=
  (∑ e, ∑ D, ((Finset.univ.filter fun r => (D (addr e r)).isSome).card : ℝ) *
    ‖ψ e D‖ ^ 2) / Fintype.card R

end SLHDSA.SHAKE128s.AdaptiveFors
