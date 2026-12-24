/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# North star, tier 3: the algebra of expectations

The laws a paper uses without comment: constants, linearity and scaling of expectations;
independence, reordering and dropping of draws whose results an event does not mix; monotonicity,
the union bound, the complement, averaging over a draw, and conditioning on a coin.

| | `pvcgen` alone | with a hint | gap |
|---|---|---|---|
| Expectation | 11 | 0 | 0 |

Every event is an expectation (`prEvent_eq_wp`), and the laws close as laws of `wp`: the
expectation of an independent product event factors through `wp_const_mul`, two independent draws
commute (`wp_bind_bind_swap`), and a draw whose result the event ignores has the constant
expectation `wp_const`. A comparison of two events of one program becomes a comparison of their
indicators on its support (`wp_mono_of_support`), and a complement is a difference
(`prEvent_not_eq_one_sub`).
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic Std.WP OracleComp.Lower

namespace VCVioTest.ProgramLogic.NorthStar.Expectation

variable {α β : Type}

/-! ## Expectations -/

example (oa : ProbComp α) (c : ℝ≥0∞) : wp⟦oa⟧ (fun _ => c) = c := by
  pvcgen

example (oa : ProbComp α) (f g : α → ℝ≥0∞) :
    wp⟦oa⟧ (fun x => f x + g x) = wp⟦oa⟧ f + wp⟦oa⟧ g := by
  pvcgen

example (oa : ProbComp α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    wp⟦oa⟧ (fun x => c * f x) = c * wp⟦oa⟧ f := by
  pvcgen

/-! ## Draws in an event -/

example (oa : ProbComp α) (ob : ProbComp β) (p : α → Prop) (q : β → Prop) :
    Pr{let x ← oa; let y ← ob}[p x ∧ q y] = Pr{let x ← oa}[p x] * Pr{let y ← ob}[q y] := by
  pvcgen

example (oa : ProbComp α) (ob : ProbComp β) (r : α → β → Prop) :
    Pr{let x ← oa; let y ← ob}[r x y] = Pr{let y ← ob; let x ← oa}[r x y] := by
  pvcgen

example (oa : ProbComp α) (ob : ProbComp β) (p : α → Prop) :
    Pr{let x ← oa; let _ ← ob}[p x] = Pr{let x ← oa}[p x] := by
  pvcgen

/-! ## Comparing events -/

example (oa : ProbComp α) (p q : α → Prop) (h : ∀ x, p x → q x) :
    Pr{let x ← oa}[p x] ≤ Pr{let x ← oa}[q x] := by
  pvcgen

example (oa : ProbComp α) (p q : α → Prop) :
    Pr{let x ← oa}[p x ∨ q x] ≤ Pr{let x ← oa}[p x] + Pr{let x ← oa}[q x] := by
  pvcgen

example (oa : ProbComp α) (p : α → Prop) :
    Pr{let x ← oa}[¬ p x] = 1 - Pr{let x ← oa}[p x] := by
  pvcgen

example (oa : ProbComp α) (f : α → ProbComp β) (q : β → Prop) (ε : ℝ≥0∞)
    (h : ∀ x, Pr{let y ← f x}[q y] ≤ ε) :
    Pr{let x ← oa; let y ← f x}[q y] ≤ ε := by
  pvcgen

example (oa ob : ProbComp α) (q : α → Prop) :
    Pr{let b ← $ᵗ Bool; let y ← if b then oa else ob}[q y] =
      (Pr{let y ← oa}[q y] + Pr{let y ← ob}[q y]) / 2 := by
  pvcgen

end VCVioTest.ProgramLogic.NorthStar.Expectation
