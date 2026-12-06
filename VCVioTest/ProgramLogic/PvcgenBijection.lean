/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import Mathlib.Data.ZMod.Defs

/-!
# Bijections and bad events in `pvcgen`

Regression tests for two steps of `pvcgen`: the finish reindexes a finite sum along a bijection
that it finds in the body (`reindexSum`, `reindexTsum`), and the `compute` route bounds an event by
a second one plus a bad event, which it reads off a hypothesis.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.PvcgenBijection

/-! ## Reindexing a finite sum

Each positive example fails if the simproc loses the way it proves its bijection: an
involution, a group translation, an equivalence or a hypothesis. The negative examples fail if it
reindexes along a map it has not proved bijective, or abstracts a subterm while the index still
occurs outside it. -/

example (n : ℕ) (m : BitVec n) (post : BitVec n → ℝ≥0∞) :
    ∑ x, post (m ^^^ x) = ∑ x, post x := by
  simp only [↓reindexSum]

example (q : ℕ) [NeZero q] (a : ZMod q) (post : ZMod q → ℝ≥0∞) :
    ∑ x, post (a + x) = ∑ x, post x := by
  simp only [↓reindexSum]

example (n : ℕ) (a : Fin (n + 1)) (post : Fin (n + 1) → ℝ≥0∞) :
    ∑ x, post (x - a) = ∑ x, post x := by
  simp only [↓reindexSum]

example {α : Type} [Fintype α] (e : α ≃ α) (post : α → ℝ≥0∞) :
    ∑ x, post (e x) = ∑ x, post x := by
  simp only [↓reindexSum]

example {α : Type} [Fintype α] (f : α → α) (hf : Function.Bijective f) (post : α → ℝ≥0∞) :
    ∑ x, post (f x) = ∑ x, post x := by
  simp only [↓reindexSum]

example {α : Type} (e : α ≃ α) (post : α → ℝ≥0∞) :
    ∑' x, post (e x) = ∑' x, post x := by
  simp only [↓reindexTsum]

example {α : Type} [Fintype α] (f : α → α) (post : α → ℝ≥0∞) :
    ∑ x, post (f x) = ∑ x, post (f x) + 0 := by
  fail_if_success simp only [↓reindexSum]
  rw [add_zero]

example (n : ℕ) (m : BitVec n) (post : BitVec n → BitVec n → ℝ≥0∞) :
    ∑ x, post (m ^^^ x) x = ∑ x, post (m ^^^ x) x + 0 := by
  fail_if_success simp only [↓reindexSum]
  rw [add_zero]

/-! ## Transport through `pvcgen`

The finish reindexes the average of any uniform draw, finite sum or not. These fail if the
simprocs leave the finish. -/

example (n : ℕ) (j c : Fin (n + 1)) :
    Pr{let i ← $[0..n]}[i + j = c] = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  pvcgen

example {α : Type} [SampleableType α] (f : α → α) (hf : Function.Bijective f) (p : α → Prop) :
    Pr{let k ← $ᵗ α}[p (f k)] = Pr{let k ← $ᵗ α}[p k] := by
  pvcgen

/-! ## Up to bad

`pvcgen` takes the complement of the premise of a hypothesis as the bad event. The first example
fails if the `compute` route stops trying bad events when it is selected alone. The second needs no
bad event: the `compute` route compares the two sides pointwise. In the third, the first hypothesis
gives a bad event whose probability the route cannot bound by `ε`, and the second one that it can:
the example fails if the route stops trying bad events, or if the first candidate counts as closing
the goal. -/

example {α : Type} [SampleableType α] [Fintype α] (x₀ : α) (f g : α → Bool)
    (h : ∀ x, x ≠ x₀ → f x = g x) :
    Pr{let x ← $ᵗ α}[f x = true] ≤ Pr{let x ← $ᵗ α}[g x = true] + Pr{let x ← $ᵗ α}[x = x₀] := by
  pvcgen compute

example {α : Type} (oa : ProbComp α) (bad p q : α → Prop) (h : ∀ x, ¬ bad x → p x → q x) :
    Pr{let x ← oa}[p x] ≤ Pr{let x ← oa}[q x] + Pr{let x ← oa}[bad x] := by
  pvcgen

example {α : Type} (oa : ProbComp α) (p q A bad : α → Prop) (ε : ℝ≥0∞)
    (_h₁ : ∀ x, A x → p x → q x) (h₂ : ∀ x, ¬ bad x → p x → q x)
    (hε : Pr{let x ← oa}[bad x] ≤ ε) :
    Pr{let x ← oa}[p x] ≤ Pr{let x ← oa}[q x] + ε := by
  pvcgen

end VCVioTest.ProgramLogic.PvcgenBijection
