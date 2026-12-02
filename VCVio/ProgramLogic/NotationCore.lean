/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.ProgramLogic.Unary.HoareTriple
public import VCVio.EvalDist.MeasureTVDist.Basic
public import VCVio.ProgramLogic.Relational.Basic
public import VCVio.ProgramLogic.Relational.QuantitativeDefs
public import ToMathlib.Control.Monad.RelWP

/-!
# Program Logic Notation and Advantage Bounds

This file defines the scoped notation for VCVio's unary and relational program logics, and the
predicate `OracleComp.ProgramLogic.AdvBound` that bounds the advantage of a Boolean game. It
also proves that a quantitative triple whose postcondition is the indicator of an event states
a lower bound on the probability of the event, and transfers advantage bounds between games.

The tactics for these logics are in `VCVio.ProgramLogic.Tactics`.

## Notation

Activate the notation with `open scoped OracleComp.ProgramLogic`.

* `𝟙⟦P⟧`: `OracleComp.ProgramLogic.propInd P`, which is `1` if `P` holds and `0` otherwise.
* `wp⟦c⟧ post`: `OracleComp.ProgramLogic.wp c post`, the expectation of `post` on the output of
  `c`. On its own, `wp⟦c⟧` is `fun post => wp c post`.
* `⦃P⦄ c ⦃Q⦄`: core's quantitative Hoare triple, `P ≤ wp c Q`. This notation also needs
  `open scoped Std.WP OracleComp.Lower`.
* `g₁ =ᵈ g₂`: `g₁` and `g₂` have the same output distribution (`EvalDistEq`, defined in
  `VCVio.EvalDist.EvalDistEq`).
* `rwp⟦c₁ ~ c₂ | post; e₁, e₂⟧`: `VCVio.ProgramLogic.rwp c₁ c₂ post e₁ e₂`, the relational
  weakest precondition of `c₁` and `c₂` for the joint postcondition `post` and the exception
  postconditions `e₁` and `e₂`.
* `⟪c₁ ~ c₂ | R⟫`: the pRHL (probabilistic relational Hoare logic) triple
  `OracleComp.ProgramLogic.Relational.RelTriple c₁ c₂ R`. Some coupling of the two output
  distributions satisfies `R` with probability `1`.
* `⟪c₁ ≈[ε] c₂ | R⟫`: the approximate coupling triple
  `OracleComp.ProgramLogic.Relational.ApproxRelTriple ε c₁ c₂ R`: `R` holds except with
  probability at most `ε`, that is `1 - ε ≤ eRelWP c₁ c₂ (RelPost.indicator R)`.
* `⦃f⦄ c₁ ≈ₑ c₂ ⦃g⦄`: the eRHL triple `VCVio.ProgramLogic.RelTriple f c₁ c₂ g`, with
  `ℝ≥0∞`-valued pre- and postconditions: `f ≤ rwp c₁ c₂ g`. For `OracleComp` with finite answer
  types, `open scoped OracleComp.Rel.Quantitative` provides the instance
  `OracleComp.Rel.Quantitative.instRelWP`, under which `rwp c₁ c₂ g` is
  `OracleComp.ProgramLogic.Relational.eRelWP c₁ c₂ g`, the supremum over couplings of the two
  output distributions of the expectation of `g`.

## Main definitions

* `OracleComp.ProgramLogic.AdvBound game ε`: the probability that `game` returns `true` is
  within `ε` of `1 / 2`.

## Main statements

* `OracleComp.ProgramLogic.triple_propInd_iff_le_prEvent`: `Triple r oa (fun x => 𝟙⟦p x⟧)`
  holds exactly when `r ≤ Pr{let x ← oa}[p x]`.
* `OracleComp.ProgramLogic.triple_propInd_iff_prEvent_eq_one`: the triple with precondition `1`
  holds exactly when the event has probability `1`.
* `OracleComp.ProgramLogic.triple_propInd_of_support`: an event that holds at every possible
  output gives the triple with precondition `1`.
* `OracleComp.ProgramLogic.markov_bound`: Markov's inequality. If `a ≤ f x` for every `x`
  satisfying `p`, then `a * Pr{let x ← oa}[p x] ≤ wp oa f`.
* `OracleComp.ProgramLogic.AdvBound.of_measureETVDist`: an advantage bound moves to a second
  game at the cost of the total variation distance between the games.
* `OracleComp.ProgramLogic.AdvBound.of_evalDistEq`: games with the same distribution have the
  same advantage bounds.

## Implementation notes

This file imports only the definitions of the quantitative relational logic
(`VCVio.ProgramLogic.Relational.QuantitativeDefs`), not its theorems.
`VCVio.ProgramLogic.Notation` adds the theorems of `VCVio.ProgramLogic.Relational.Quantitative`.
-/

@[expose] public section

open ENNReal OracleSpec OracleComp

universe u

namespace OracleComp.ProgramLogic

variable {ι₁ : Type u}
variable {spec₁ : OracleSpec.{u, 0} ι₁}
  [AnswerMeasure spec₁]
variable {α β : Type}

/-! ## Convenience predicates -/

/-- `AdvBound game ε` says that the advantage of the Boolean game `game` is at most `ε`:
`|Pr[game = true] - 1 / 2| ≤ ε`, where the probability is the mass of `true` under the output
distribution `𝒟[game]`. -/
def AdvBound (game : OracleComp spec₁ Bool) (ε : ℝ≥0∞) : Prop :=
  ENNReal.absDiff (𝒟[game] {true}) (1 / 2) ≤ ε

/-! ## Notation -/

/-- Numeric proposition indicator: `𝟙⟦P⟧ = 1` if `P` holds, `0` otherwise.
The true branch is the numeric value `1`, including for the unbounded expectation carrier. -/
scoped notation "𝟙⟦" P "⟧" => propInd P

/-- Quantitative WP notation. `wp⟦c⟧ post` directly elaborates to
`wp c post`; `wp⟦c⟧` standalone elaborates to
the lambda `fun post => wp c post` for partial
application sites (e.g. `change wp⟦c⟧` or composition with `≤`). -/
scoped syntax:max (name := wpBracket) "wp⟦" term "⟧" : term
/-- `wp⟦c⟧ post`, the bracket notation applied to a postcondition. -/
scoped syntax:max (name := wpBracketApp) "wp⟦" term "⟧" term:max : term

scoped macro_rules
  | `(wp⟦ $c ⟧ $post:term) => `(wp $c $post)
  | `(wp⟦ $c ⟧)            => `(fun post => wp $c post)

/-- Raw relational WP notation.
`rwp⟦c₁ ~ c₂ | post; epost₁, epost₂⟧` elaborates to `VCVio.ProgramLogic.rwp`.
The normal assertion carrier and both exception-post carriers are inferred from
`post`, `epost₁`, and `epost₂`, so this notation also works for stateful and
exception-aware `RelWP` instances. -/
scoped syntax:max (name := relWpBracket)
  "rwp⟦" term:lead " ~ " term:lead " | " term ";" term ", " term "⟧" : term

scoped macro_rules (kind := relWpBracket)
  | `(rwp⟦ $c₁ ~ $c₂ | $post; $epost₁, $epost₂ ⟧) =>
      `(VCVio.ProgramLogic.rwp $c₁ $c₂ $post $epost₁ $epost₂)

/-- pRHL coupling: `⟪c₁ ~ c₂ | R⟫` means `RelTriple c₁ c₂ R`. -/
scoped notation "⟪" c₁ " ~ " c₂ " | " R "⟫" => Relational.RelTriple c₁ c₂ R

/-- Approximate coupling: `⟪c₁ ≈[ε] c₂ | R⟫` means `ApproxRelTriple ε c₁ c₂ R`. -/
scoped notation "⟪" c₁ " ≈[" ε "] " c₂ " | " R "⟫" =>
  Relational.ApproxRelTriple ε c₁ c₂ R

/-- eRHL quantitative relational triple:
`⦃f⦄ c₁ ≈ₑ c₂ ⦃g⦄` means the quantitative `VCVio.ProgramLogic.RelTriple` form. -/
scoped syntax:lead "⦃" term "⦄ " term:lead " ≈ₑ " term:lead " ⦃" term "⦄" : term
macro_rules
  | `(⦃$f⦄ $c₁ ≈ₑ $c₂ ⦃$g⦄) =>
      `(VCVio.ProgramLogic.RelTriple $f $c₁ $c₂ $g Lean.Order.bot Lean.Order.bot)

/-! ## Indicator postconditions and event probabilities -/

/-- `RelPost.indicator` is pointwise `𝟙⟦_⟧`. -/
lemma Relational.RelPost.indicator_eq_propInd {α β : Type}
    (R : Relational.RelPost α β) (a : α) (b : β) :
    Relational.RelPost.indicator R a b = 𝟙⟦R a b⟧ := rfl

/-- Almost-sure correctness: `Triple 𝟙⟦True⟧ c (fun x => 𝟙⟦p x⟧)` iff
`Pr{let x ← c}[p x] = 1`. -/
lemma triple_propInd_iff_prEvent_eq_one {ι : Type u} {spec : OracleSpec ι}
    [OracleSpec.AnswerMeasure spec] {α : Type}
    (oa : OracleComp spec α) (p : α → Prop) :
    Triple (𝟙⟦True⟧ : ℝ≥0∞) oa (fun x => 𝟙⟦p x⟧) ↔
      Pr{let x ← oa}[p x] = 1 := by
  rw [triple_iff_le_wp, propInd_true, ← prEvent_eq_wp_propInd]
  exact ⟨fun h ↦ le_antisymm
    ((MeasureTheory.measure_mono (Set.subset_univ _)).trans
      (evalDist_apply_univ_le_one (p <$> oa))) h, fun h ↦ h.ge⟩

/-- Lower-bound event goals are exactly quantitative triples with indicator postconditions. -/
lemma triple_propInd_iff_le_prEvent {ι : Type u} {spec : OracleSpec ι}
    [OracleSpec.AnswerMeasure spec] {α : Type}
    (oa : OracleComp spec α) (p : α → Prop) (r : ℝ≥0∞) :
    Triple r oa (fun x => 𝟙⟦p x⟧) ↔ r ≤ Pr{let x ← oa}[p x] := by
  rw [triple_iff_le_wp, ← prEvent_eq_wp_propInd]

/-- Almost-sure correctness of a proposition-valued computation, such as the computation of an
event over several draws, as a triple with the indicator of its result. -/
lemma triple_propInd_self_iff_prEvent_eq_one {ι : Type u} {spec : OracleSpec ι}
    [OracleSpec.AnswerMeasure spec] (mx : OracleComp spec Prop) :
    Triple (𝟙⟦True⟧ : ℝ≥0∞) mx (fun P => 𝟙⟦P⟧) ↔ prEvent mx = 1 := by
  simpa using triple_propInd_iff_prEvent_eq_one mx id

/-- Lower bounds on the probability of a proposition-valued computation are triples with the
indicator of its result. -/
lemma triple_propInd_self_iff_le_prEvent {ι : Type u} {spec : OracleSpec ι}
    [OracleSpec.AnswerMeasure spec] (mx : OracleComp spec Prop) (r : ℝ≥0∞) :
    Triple r mx (fun P => 𝟙⟦P⟧) ↔ r ≤ prEvent mx := by
  simpa using triple_propInd_iff_le_prEvent mx id r

/-! ## Expectation-level bridge lemmas -/

/-- WP of a disjunction indicator is bounded by the sum of individual WP indicators. -/
theorem wp_propInd_or_le {ι : Type u} {spec : OracleSpec ι}
    [OracleSpec.AnswerMeasure spec] {α : Type}
    (oa : OracleComp spec α) (p q : α → Prop) :
    wp oa (fun x => 𝟙⟦p x ∨ q x⟧) ≤
        wp oa (fun x => 𝟙⟦p x⟧) +
          wp oa (fun x => 𝟙⟦q x⟧) := by
  rw [← wp_add]
  apply wp_mono
  intro x
  by_cases hp : p x <;> by_cases hq : q x <;> simp [propInd, hp, hq]

/-- Markov inequality: if `a ≤ f x` whenever `p x`, then `a * Pr{let x ← oa}[p x] ≤ wp oa f`. -/
theorem markov_bound {ι : Type u} {spec : OracleSpec ι}
    [OracleSpec.AnswerMeasure spec] {α : Type}
    (oa : OracleComp spec α) (f : α → ℝ≥0∞) (a : ℝ≥0∞) (p : α → Prop)
    (hf : ∀ x, p x → a ≤ f x) :
    a * Pr{let x ← oa}[p x] ≤ wp oa f := by
  rw [prEvent_eq_wp_propInd, ← wp_mul_const]
  refine wp_mono oa fun x => ?_
  unfold propInd
  split_ifs with hp
  · simpa using hf x hp
  · simp

/-- If every possible output of `oa` satisfies `p`, then `oa` satisfies `p` with probability `1`:
`Triple` holds with precondition `1` and the indicator of `p` as postcondition. -/
theorem triple_propInd_of_support {ι : Type u} {spec : OracleSpec ι}
    [OracleSpec.AnswerMeasure spec] {α : Type}
    (oa : OracleComp spec α) (p : α → Prop) (h : ∀ x ∈ support oa, p x) :
    Triple (1 : ℝ≥0∞) oa (fun x => 𝟙⟦p x⟧) := by
  apply triple_ofLE
  rw [← wp_const oa 1]
  apply wp_mono_of_support
  intro x hx
  simp [propInd, h x hx]

/-! ## Bridge lemmas: advantage -/

/-- If `game₁` has advantage at most `ε₁` and the total variation distance from `game₁` to
`game₂` is at most `ε₂`, then `game₂` has advantage at most `ε₁ + ε₂`. -/
theorem AdvBound.of_measureETVDist {game₁ game₂ : OracleComp spec₁ Bool} {ε₁ ε₂ : ℝ≥0∞}
    (hbound : AdvBound game₁ ε₁) (htv : measureETVDist game₁ game₂ ≤ ε₂) :
    AdvBound game₂ (ε₁ + ε₂) := by
  unfold AdvBound at *
  calc ENNReal.absDiff (𝒟[game₂] {true}) (1 / 2)
      ≤ ENNReal.absDiff (𝒟[game₂] {true}) (𝒟[game₁] {true}) +
          ENNReal.absDiff (𝒟[game₁] {true}) (1 / 2) := ENNReal.absDiff_triangle _ _ _
    _ ≤ ε₂ + ε₁ := by
      refine add_le_add ?_ hbound
      rw [ENNReal.absDiff_comm]
      exact (measure_absDiff_apply_le_measureETVDist game₁ game₂
        (measurableSet_singleton true)).trans htv
    _ = ε₁ + ε₂ := add_comm _ _

/-- Transfer advantage bounds across games equal in distribution. -/
theorem AdvBound.of_evalDistEq
    {g₁ g₂ : OracleComp spec₁ Bool} {ε : ℝ≥0∞}
    (heq : g₁ =ᵈ g₂) (hbound : AdvBound g₁ ε) :
    AdvBound g₂ ε := by
  unfold AdvBound at *
  rwa [← heq.evalDist_eq]

end OracleComp.ProgramLogic
