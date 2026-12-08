/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics

/-!
# North star, tier 6: game hops

The steps between two games of a security proof, stated on events: two games identical until a
bad event, a subcomputation replaced by one equal in distribution, a uniform draw re-randomized
through a bijection, and one step of a hybrid argument.

| | `pvcgen` alone | with a hint | gap |
|---|---|---|---|
| Game hop | 4 | 0 | 0 |

A hypothesis `oa =ᵈ oa'` is an equality of every expectation of `oa` and `oa'`
(`evalDistEq_iff_forall_wp_eq`), so replacing a subcomputation, and each step of a hybrid,
closes by rewriting the expectations of the two sides. A re-randomization leaves the two averages
over the key, which the finish reindexes along the bijection `k ↦ m ^^^ k`
(`reindexTsum`). For identical until bad, `pvcgen` takes the complement of the premise
of the hypothesis `∀ x, x ≠ x₀ → f x = g x` as the bad event, bounds the first event by the
second plus the bad one (`prEvent_le_prEvent_add_prEvent_of_imp`), and evaluates the bad event.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.NorthStar.GameHop

/-- Identical until bad: two games on the same draw that differ only at `x₀` differ by at most
the probability of drawing `x₀`. -/
example {α : Type} [SampleableType α] [Fintype α] (x₀ : α) (f g : α → Bool)
    (h : ∀ x, x ≠ x₀ → f x = g x) :
    Pr{let x ← $ᵗ α}[f x = true] ≤
      Pr{let x ← $ᵗ α}[g x = true] + (Fintype.card α : ℝ≥0∞)⁻¹ := by
  pvcgen

/-- A subcomputation equal in distribution may replace another. -/
example {α β : Type} (oa oa' : ProbComp α) (f : α → ProbComp β) (q : β → Prop)
    (h : oa =ᵈ oa') :
    Pr{let x ← oa; let y ← f x}[q y] = Pr{let x ← oa'; let y ← f x}[q y] := by
  pvcgen

/-- Re-randomizing a uniform key through `k ↦ m ^^^ k` changes no event. -/
example {β : Type} (n : ℕ) (m : BitVec n) (f : BitVec n → ProbComp β) (q : β → Prop) :
    Pr{let k ← $ᵗ BitVec n; let y ← f (m ^^^ k)}[q y] =
      Pr{let k ← $ᵗ BitVec n; let y ← f k}[q y] := by
  pvcgen

/-- One hybrid step at a time: replacing two independent components by ones equal in
distribution, through the hybrid that has replaced only the first. -/
example {α β : Type} (oa oa' : ProbComp α) (ob ob' : ProbComp β) (r : α → β → Prop)
    (h₁ : oa =ᵈ oa') (h₂ : ob =ᵈ ob') :
    Pr{let x ← oa; let y ← ob}[r x y] = Pr{let x ← oa'; let y ← ob'}[r x y] := by
  pvcgen

end VCVioTest.ProgramLogic.NorthStar.GameHop
