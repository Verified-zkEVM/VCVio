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
| Game hop | 0 | 0 | 4 |

A game hop compares two events, and `pvcgen` lowers each side on its own, leaving an equation or
inequality between two expectations. Nothing relates the two sides: no rule uses a hypothesis
`oa =ᵈ oa'` to replace one program by another, and no rule splits an event on a bad event. On a
re-randomization `pvcgen` steps through the shared draw and stops at the relational goal
`⟪f (m ^^^ k) ~ f k | EqRel β⟫` for each `k`. That step is sound but drops the bijection
`k ↦ m ^^^ k`, without which the goal left does not hold for every `f`. Missing: a coupling of the
two draws along the bijection in place of that step, a rule that uses `oa =ᵈ oa'`, and the up-to-bad
event bounds (`prEvent_le_prEvent_add_prEvent_of_imp`) as rules.

The relational tactics go further with a hint: `rvcgen` on `(oa >>= f) =ᵈ (oa' >>= f)` leaves
`⟪oa ~ oa' | EqRel α⟫`, which `Relational.relTriple_eqRel_of_evalDistEq h` closes for
`h : oa =ᵈ oa'` (`Examples/ProgramLogic/RelationalStep.lean`).
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.NorthStar.GameHop

/-- Identical until bad: two games on the same draw that differ only at `x₀` differ by at most
the probability of drawing `x₀`. gap(pvcgen, 2026-12-02): `pvcgen` leaves two integrals and the
singleton probability. -/
example {α : Type} [SampleableType α] [Fintype α] (x₀ : α) (f g : α → Bool)
    (h : ∀ x, x ≠ x₀ → f x = g x) :
    Pr{let x ← $ᵗ α}[f x = true] ≤
      Pr{let x ← $ᵗ α}[g x = true] + (Fintype.card α : ℝ≥0∞)⁻¹ := by
  fail_if_success (pvcgen; done)
  rw [← SampleableType.prEvent_uniformSample_eq_singleton x₀]
  exact prEvent_le_prEvent_add_prEvent_of_imp ($ᵗ α) (p := fun x => f x = true)
    (q := fun x => g x = true) fun x hf hx => by rwa [← h x hx]

/-- A subcomputation equal in distribution may replace another. gap(pvcgen, 2026-12-02): `pvcgen`
leaves `Std.WP.wp oa (…) ⊥ = Std.WP.wp oa' (…) ⊥` and does not use `h`. -/
example {α β : Type} (oa oa' : ProbComp α) (f : α → ProbComp β) (q : β → Prop)
    (h : oa =ᵈ oa') :
    Pr{let x ← oa; let y ← f x}[q y] = Pr{let x ← oa'; let y ← f x}[q y] := by
  fail_if_success (pvcgen; done)
  simpa only [map_bind] using (h.bind_left f).prEvent_eq q

/-- Re-randomizing a uniform key through `k ↦ m ^^^ k` changes no event. gap(pvcgen, 2026-12-03):
`pvcgen` stops at `⟪f (m ^^^ k) ~ f k | EqRel β⟫` for each `k` (see the module docstring). -/
example {β : Type} (n : ℕ) (m : BitVec n) (f : BitVec n → ProbComp β) (q : β → Prop) :
    Pr{let k ← $ᵗ BitVec n; let y ← f (m ^^^ k)}[q y] =
      Pr{let k ← $ᵗ BitVec n; let y ← f k}[q y] := by
  fail_if_success (pvcgen; done)
  have h : ((m ^^^ ·) <$> ($ᵗ BitVec n : ProbComp _)) =ᵈ ($ᵗ BitVec n : ProbComp _) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective
      ⟨fun a b h => by simpa using h, fun b => ⟨m ^^^ b, by simp⟩⟩
  simpa only [map_bind, bind_map_left] using (h.bind_left f).prEvent_eq q

/-- One hybrid step at a time: replacing two independent components by ones equal in
distribution, through the hybrid that has replaced only the first. gap(pvcgen, 2026-12-02):
`pvcgen` leaves an equation between the two lowered expectations and uses neither hypothesis. -/
example {α β : Type} (oa oa' : ProbComp α) (ob ob' : ProbComp β) (r : α → β → Prop)
    (h₁ : oa =ᵈ oa') (h₂ : ob =ᵈ ob') :
    Pr{let x ← oa; let y ← ob}[r x y] = Pr{let x ← oa'; let y ← ob'}[r x y] := by
  fail_if_success (pvcgen; done)
  calc Pr{let x ← oa; let y ← ob}[r x y] = Pr{let x ← oa'; let y ← ob}[r x y] := by
        simpa only [id_map] using (h₁.bind_left fun x => r x <$> ob).prEvent_eq id
    _ = Pr{let x ← oa'; let y ← ob'}[r x y] := by
        simpa only [id_map] using
          (EvalDistEq.bind_right oa' fun x => h₂.map_congr (r x)).prEvent_eq id

end VCVioTest.ProgramLogic.NorthStar.GameHop
