/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.Birthday

/-!
# North star, tier 4: standard calculations

The calculations a paper does in one line: the collision probability of two uniform draws, the
birthday bound for `q` queries, guessing a uniform secret in `q` tries, the failure probability
of a retry loop and its expected number of trials.

| | `pvcgen` alone | with a hint | gap |
|---|---|---|---|
| Calculation | 0 | 0 | 5 |

Each of these combines the gaps of the earlier tiers. A two-draw event lowers to nested
integrals (the integral form of `NorthStar/OneSample.lean`) that no rule evaluates, and an
adversary's draw before the secret's is not averaged out (the averaging gap of
`NorthStar/Expectation.lean`). The birthday bound is a library theorem about a logged run, and
`pvcgen` applies no `Pr` bound from the library. A recursive retry loop needs induction, which a
reader supplies; `pvcgen` then has to unfold one iteration, which it does not do for a recursive
definition, and use the induction hypothesis, which its finish does not.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.NorthStar.Calculation

/-! ## Collisions and guessing -/

/- gap(pvcgen, 2026-12-02): `pvcgen` stops at
`∫⁻ y, y ∂𝒟[(fun a => ∫⁻ y, y ∂𝒟[(𝟙⟦a = ·⟧) <$> $ᵗ α]) <$> $ᵗ α] = (card α)⁻¹`. Missing: the
averaged form for a uniform draw (`OracleComp.Lower.wp_uniformSample_eq_tsum`), and evaluation of
the inner singleton event before the outer average. -/
example {α : Type} [SampleableType α] [Fintype α] :
    Pr{let x ← $ᵗ α; let y ← $ᵗ α}[x = y] = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  fail_if_success (pvcgen; done)
  simpa only [map_bind, id_map] using prEvent_bind_eq_of_forall_eq ($ᵗ α) (by simp)
    (fun a => (a = ·) <$> ($ᵗ α : ProbComp α)) id
    fun a => by simpa using SampleableType.prEvent_uniformSample_eq_singleton' a

/- gap(pvcgen, 2026-12-02): an adversary that outputs `q` guesses before the secret is drawn
finds it with probability at most `q / |α|`. `pvcgen` stops at
`Std.WP.wp adv (fun g => ∫⁻ y, y ∂𝒟[…]) ⊥ ≤ q / card α`. Missing: bounding an expectation over an
opaque prefix by a bound on every continuation (`prEvent_bind_le_of_forall_le`), and the union
bound over the guesses (`SampleableType.prEvent_uniformSample_exists_eq_le`). -/
example {α : Type} [SampleableType α] [Fintype α] {q : ℕ} (adv : ProbComp (Fin q → α)) :
    Pr{let g ← adv; let s ← $ᵗ α}[∃ i, g i = s] ≤ q / Fintype.card α := by
  fail_if_success (pvcgen; done)
  simpa only [map_bind, id_map] using prEvent_bind_le_of_forall_le adv
    (fun g => (fun s => ∃ i, g i = s) <$> ($ᵗ α : ProbComp α)) id
    fun g => by simpa using SampleableType.prEvent_uniformSample_exists_eq_le g

/- gap(pvcgen, 2026-12-02): the birthday bound. A computation making at most `q` queries to
uniform oracles sees two distinct inputs with equal answers in its log with probability at most
`q ^ 2 / (2 * |Range default|)`. Missing: applying a library `Pr` bound whose hypotheses
(`IsTotalQueryBound`) are in context. -/
example {ι : Type} [Inhabited ι] {spec : OracleSpec.{0, 0} ι} [spec.UniformAnswerMeasure]
    [∀ t, Fintype (spec.Range t)] {α : Type} (oa : OracleComp spec α) (q : ℕ)
    (hq : IsTotalQueryBound oa q)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t)) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[LogHasCollision z.2] ≤
      (q ^ 2 : ℝ≥0∞) / (2 * Fintype.card (spec.Range default)) := by
  fail_if_success (pvcgen; done)
  exact prEvent_logCollision_le_birthday_total oa q hq hrange

/-! ## A retry loop

`retry n` flips a coin up to `n` times and stops at the first `true`; `trials n` counts the flips.
A reader proves both facts by induction on `n`. gap(pvcgen, 2026-12-02), for the section: after
`induction n`, `pvcgen` does not unfold one iteration of the recursive definition, and after
`simp only [retry]` it leaves `(if True then 1 else 0) = 2⁻¹ ^ 0` in the base case and the integral
form in the step. Missing: unfolding equations of recursive definitions, `ite` and `pow_zero`
in the finish, the averaged form for the coin, and use of the induction hypothesis. -/

/-- Flip a coin up to `n` times, stopping at the first `true`. -/
def retry : ℕ → ProbComp Bool
  | 0 => pure false
  | n + 1 => do
      let b ← $ᵗ Bool
      if b then pure true else retry n

/-- Flip a coin up to `n` times, stopping at the first `true`, and count the flips. -/
def trials : ℕ → ProbComp ℕ
  | 0 => pure 0
  | n + 1 => do
      let b ← $ᵗ Bool
      if b then pure 1 else (· + 1) <$> trials n

/-- All `n` tries fail with probability `2⁻¹ ^ n`. -/
example (n : ℕ) : Pr{let b ← retry n}[b = false] = 2⁻¹ ^ n := by
  fail_if_success (induction n <;> (simp only [retry]; pvcgen; done))
  induction n with
  | zero => simp [retry]
  | succ n ih =>
    simp only [retry]
    rw [prEvent_bind_eq_sum_fintype]
    simp [Finset.filter_eq', ih, pow_succ, mul_comm]

/-- The loop makes at most two flips on average. -/
example (n : ℕ) : wp⟦trials n⟧ (fun k => (k : ℝ≥0∞)) ≤ 2 := by
  fail_if_success (induction n <;> (simp only [trials]; pvcgen; done))
  induction n with
  | zero => simp [trials]
  | succ n ih =>
    calc wp⟦trials (n + 1)⟧ (fun k => (k : ℝ≥0∞))
        = (wp⟦trials n⟧ (fun k => (k : ℝ≥0∞)) + 1 + 1) / 2 := by
          rw [trials]
          simp only [wp_bind, wp_ite, wp_pure, wp_map, Function.comp_def,
            OracleComp.Lower.wp_uniformSample_eq_tsum, tsum_bool, Nat.card_eq_fintype_card,
            Fintype.card_bool, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, wp_add, wp_const,
            Bool.false_eq_true, ↓reduceIte]
      _ ≤ 2 := by
          refine ENNReal.div_le_of_le_mul ?_
          calc wp⟦trials n⟧ (fun k => (k : ℝ≥0∞)) + 1 + 1 ≤ 2 + 1 + 1 := by gcongr
            _ = 2 * 2 := by norm_num

end VCVioTest.ProgramLogic.NorthStar.Calculation
