/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# North star, tier 6: game hops

The steps between two games of a security proof, stated on events: two games identical until a
bad event, a subcomputation replaced by one equal in distribution, a uniform draw re-randomized
through a bijection, and one step of a hybrid argument.

| | `pvcgen` alone | with a hint | gap |
|---|---|---|---|
| Game hop | 2 | 0 | 2 |

A hypothesis `oa =ᵈ oa'` is an equality of every expectation of `oa` and `oa'`
(`evalDistEq_iff_forall_wp_eq`), so replacing a subcomputation, and each step of a hybrid,
closes by rewriting the expectations of the two sides. The gaps relate the two sides in other
ways. A re-randomization leaves the two averages over the key, which differ by a reindexing along
the bijection `k ↦ m ^^^ k`, and identical until bad leaves two counts that the bad event
relates. Missing: a transport step along a bijection, and the up-to-bad event bounds
(`prEvent_le_prEvent_add_prEvent_of_imp`) as rules.

The relational tactics are no substitute here yet: `rvcgen` on `(oa >>= f) =ᵈ (oa' >>= f)` with
`h : oa =ᵈ oa'` stops with `unexpected bound variable` at the continuation goal
`∀ a b, EqRel α a b → ⟪f a ~ f b | EqRel β⟫` for an opaque `f`, and on the re-randomization above
it panics with a loose bound variable at the same kind of goal. Those goals are not in this file,
since a panic is not caught by `fail_if_success`.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.NorthStar.GameHop

/-- Identical until bad: two games on the same draw that differ only at `x₀` differ by at most
the probability of drawing `x₀`. gap(pvcgen, 2026-12-03): `pvcgen` leaves the two counts
`#{x | f x} / card α ≤ #{x | g x} / card α + (card α)⁻¹`. -/
example {α : Type} [SampleableType α] [Fintype α] (x₀ : α) (f g : α → Bool)
    (h : ∀ x, x ≠ x₀ → f x = g x) :
    Pr{let x ← $ᵗ α}[f x = true] ≤
      Pr{let x ← $ᵗ α}[g x = true] + (Fintype.card α : ℝ≥0∞)⁻¹ := by
  fail_if_success (pvcgen; done)
  rw [← SampleableType.prEvent_uniformSample_eq_singleton x₀]
  exact prEvent_le_prEvent_add_prEvent_of_imp ($ᵗ α) (p := fun x => f x = true)
    (q := fun x => g x = true) fun x hf hx => by rwa [← h x hx]

/-- A subcomputation equal in distribution may replace another. -/
example {α β : Type} (oa oa' : ProbComp α) (f : α → ProbComp β) (q : β → Prop)
    (h : oa =ᵈ oa') :
    Pr{let x ← oa; let y ← f x}[q y] = Pr{let x ← oa'; let y ← f x}[q y] := by
  pvcgen

/-- Re-randomizing a uniform key through `k ↦ m ^^^ k` changes no event. gap(pvcgen, 2026-12-03):
`pvcgen` stops at `(∑ k, wp (f (m ^^^ k)) post) / 2 ^ n = (∑ k, wp (f k) post) / 2 ^ n`. -/
example {β : Type} (n : ℕ) (m : BitVec n) (f : BitVec n → ProbComp β) (q : β → Prop) :
    Pr{let k ← $ᵗ BitVec n; let y ← f (m ^^^ k)}[q y] =
      Pr{let k ← $ᵗ BitVec n; let y ← f k}[q y] := by
  fail_if_success (pvcgen; done)
  have h : ((m ^^^ ·) <$> ($ᵗ BitVec n : ProbComp _)) =ᵈ ($ᵗ BitVec n : ProbComp _) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective
      ⟨fun a b h => by simpa using h, fun b => ⟨m ^^^ b, by simp⟩⟩
  simpa only [map_bind, bind_map_left] using (h.bind_left f).prEvent_eq q

/-- One hybrid step at a time: replacing two independent components by ones equal in
distribution, through the hybrid that has replaced only the first. -/
example {α β : Type} (oa oa' : ProbComp α) (ob ob' : ProbComp β) (r : α → β → Prop)
    (h₁ : oa =ᵈ oa') (h₂ : ob =ᵈ ob') :
    Pr{let x ← oa; let y ← ob}[r x y] = Pr{let x ← oa'; let y ← ob'}[r x y] := by
  pvcgen

end VCVioTest.ProgramLogic.NorthStar.GameHop
