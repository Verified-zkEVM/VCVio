/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.ForsUnion
public import HashSig.SLHDSA.SHAKE128s.Quantum.SigningAddresses
import all HashSig.SLHDSA.SHAKE128s.Quantum.AdaptiveFors

/-!
# A fresh signing read on the joint workspace and database

A fresh uniform randomizer selects a raw signing address. Averaging the joint score over
the actual answer and the recompressed database gives one charge proportional to the
occupied fraction of that address family.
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

/-- Post-signing score for a fresh uniform randomizer. The honest answer comes from the
incoming fibre and the score is evaluated on the actual recompressed cell content. -/
noncomputable def freshUnionScore (parse : Y → View) (τ : ℝ) (remaining : E → ℕ)
    (ledger : E → Disclosures) (eligible : E → Finset X) (addr : E → R → X)
    (fallback : Y) (ψ : E → Database X Y → ℂ) : ℝ :=
  𝔼 r, ∑ e, let a := addr e r
            ∑ t : Rest (Y := Y) a, ∑ y, ∑ u, coverageScore (unionProbability parse τ
              (eligibleViews parse ((eligible e).erase a) (restore a t u))
              (remaining e) (disclose (ledger e) (parse y))) *
              ‖readBranch fallback y (fibre ψ e a t) u‖ ^ 2

omit [Fintype X] in
private theorem fibre_score_le (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X) (a : X) (t : Rest (Y := Y) a) (fallback : Y) (φ : Option Y → ℂ) :
    (∑ y, ∑ u, coverageScore (unionProbability parse τ
        (eligibleViews parse (eligible.erase a) (restore a t u)) n (disclose d (parse y))) *
        ‖readBranch fallback y φ u‖ ^ 2) ≤
      (∑ u, coverageScore (unionProbability parse τ (eligibleViews parse eligible (restore a t u))
        (n + 1) d) * ‖φ u‖ ^ 2) + 5 * ∑ y, ‖φ (some y)‖ ^ 2 := by
  have same (u) := eligibleViews_erase_update parse eligible (restore a t none) a u
  simp only [restore_update] at same
  simp_rw [same, ← Finset.mul_sum]
  simpa only [restore_update, readMass, Finset.sum_singleton] using
    unionScore_sign_read_le parse τ n d eligible (restore a t none) a fallback φ

/-- Incoming mass on the occupied cell of a uniformly selected signing address. -/
noncomputable def signingOccupiedMass (addr : E → R → X) (ψ : E → Database X Y → ℂ) : ℝ :=
  (∑ e, ∑ D, ((Finset.univ.filter fun r => (D (addr e r)).isSome).card : ℝ) *
    ‖ψ e D‖ ^ 2) / Fintype.card R

/-- An honest signing read increases the expected union score by at most five times
the incoming occupied mass of its uniformly selected address. -/
theorem freshUnionScore_le_add_occupied [Nonempty R] (parse : Y → View) (τ : ℝ)
    (remaining : E → ℕ) (ledger : E → Disclosures) (eligible : E → Finset X)
    (addr : E → R → X) (fallback : Y) (ψ : E → Database X Y → ℂ) :
    freshUnionScore parse τ remaining ledger eligible addr fallback ψ ≤
      (∑ e, ∑ D, coverageScore (unionProbability parse τ (eligibleViews parse (eligible e) D)
        (remaining e + 1) (ledger e)) * ‖ψ e D‖ ^ 2) + 5 * signingOccupiedMass addr ψ := by
  classical
  let prior (e : E) (D : Database X Y) := coverageScore (unionProbability parse τ
    (eligibleViews parse (eligible e) D) (remaining e + 1) (ledger e)) * ‖ψ e D‖ ^ 2
  let W (r : R) (e : E) := ∑ t : Rest (Y := Y) (addr e r), ∑ y,
    ‖fibre ψ e (addr e r) t (some y)‖ ^ 2
  have step (r : R) (e : E) := fun t => fibre_score_le parse τ (remaining e) (ledger e)
    (eligible e) (addr e r) t fallback (fibre ψ e (addr e r) t)
  have bound : freshUnionScore parse τ remaining ledger eligible addr fallback ψ ≤
      𝔼 r, ∑ e, ((∑ D, prior e D) + 5 * W r e) := by
    apply Finset.expect_le_expect
    intro r _
    apply Finset.sum_le_sum
    intro e _
    refine (Finset.sum_le_sum fun t _ => step r e t).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, W]
    congr 1
    rw [← (Equiv.funSplitAt (addr e r) (Option Y)).symm.sum_comp (prior e),
      Fintype.sum_prod_type_right]
    rfl
  have hW : ∑ r, ∑ e, W r e =
      ∑ e, ∑ D, ((Finset.univ.filter fun r => (D (addr e r)).isSome).card : ℝ) *
        ‖ψ e D‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [W, sum_filled]
  apply bound.trans_eq
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect, signingOccupiedMass]
  rw [Fintype.expect_eq_sum_div_card, hW]

/-- One honest digest read, averaged over fresh randomizers. Only incoming basis
configurations of nonzero mass need the occupied-randomizer bound. -/
theorem freshUnionScore_le [Nonempty R] (parse : Y → View) (τ : ℝ) (remaining : E → ℕ)
    (ledger : E → Disclosures) (eligible : E → Finset X) (addr : E → R → X)
    (fallback : Y) (ψ : E → Database X Y → ℂ) (k : ℕ)
    (hstate : (∑ e, ∑ D, ‖ψ e D‖ ^ 2) ≤ 1)
    (hk : ∀ e D, ψ e D ≠ 0 → (Finset.univ.filter fun r => (D (addr e r)).isSome).card ≤ k) :
    freshUnionScore parse τ remaining ledger eligible addr fallback ψ ≤
      (∑ e, ∑ D, coverageScore (unionProbability parse τ (eligibleViews parse (eligible e) D)
        (remaining e + 1) (ledger e)) * ‖ψ e D‖ ^ 2) + 5 * k / Fintype.card R := by
  have occ : signingOccupiedMass addr ψ ≤ k / Fintype.card R := by
    unfold signingOccupiedMass
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∑ e, ∑ D, k * ‖ψ e D‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro e _
        apply Finset.sum_le_sum
        intro D _
        by_cases hz : ψ e D = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk e D hz) (sq_nonneg _)
      _ ≤ _ := by simp_rw [← Finset.mul_sum]; simpa using
                    mul_le_mul_of_nonneg_left hstate (Nat.cast_nonneg (α := ℝ) k)
  refine (freshUnionScore_le_add_occupied parse τ remaining ledger eligible addr
    fallback ψ).trans ?_
  rw [mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left occ (by norm_num))

/-- SHAKE-128s specialization for a newly framed message under the raw-address provenance
invariant. The charge is independent of the finite address type's cardinality. -/
theorem freshUnionScore_shake_le (enc : Y ≃ HashOutput) (τ : ℝ) (remaining : E → ℕ)
    (ledger : E → Disclosures) (eligible : E → Finset X) (bytes : X → Bytes) (pk : PublicKey)
    (prf : Digest) (past : E → Finset Bytes) (m : E → Bytes) (addr : E → Digest → X)
    (fallback : Y) (ψ : E → Database X Y → ℂ) (q : ℕ)
    (fresh : ∀ e, m e ∉ past e)
    (raw : ∀ e r, bytes (addr e r) = Hashing.messageInput r pk (m e))
    (hstate : (∑ e, ∑ D, ‖ψ e D‖ ^ 2) ≤ 1)
    (hD : ∀ e D, ψ e D ≠ 0 → Explained D (fun x => HonestCell pk prf (past e) (bytes x)) q) :
    let parse (y : Y) := MessageDigest.parse (enc y)
    freshUnionScore parse τ remaining ledger eligible addr fallback ψ ≤
      (∑ e, ∑ D, coverageScore (unionProbability parse τ (eligibleViews parse (eligible e) D)
        (remaining e + 1) (ledger e)) * ‖ψ e D‖ ^ 2) + 5 * ((q : ℝ) + 2) / 2 ^ 128 := by
  intro parse
  have h := freshUnionScore_le parse τ remaining ledger eligible addr fallback ψ (q + 2)
    hstate fun e D hn => occupied_randomizers_le bytes pk prf (past e) (m e)
      (fresh e) (addr e) (raw e) (hD e D hn)
  have hcard : Fintype.card Digest = 2 ^ 128 := Fintype.card_bitVec _
  simpa only [hcard, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow] using h

/-- Arithmetic for charging each fresh digest read once at the SHAKE-128s test budgets. -/
theorem unionSigningCharge_at_cap :
    (2 ^ 64 : ℝ) * (5 * (2 ^ 48 + 2) / 2 ^ 128) = 5 / 2 ^ 16 + 5 / 2 ^ 63 := by norm_num

end SLHDSA.SHAKE128s.AdaptiveFors
