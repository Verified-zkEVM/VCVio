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
| Expectation | 3 | 0 | 8 |

The laws stated on `wp⟦oa⟧` close. The same laws stated on events do not. A two-draw event
`Pr{let x ← oa; let y ← ob}[r x y]` elaborates to `prEvent (oa >>= fun x => r x <$> ob)`, which
`pvcgen` lowers to `Std.WP.wp oa (fun x => wp ob (…)) ⊥`; the swap planner matches only the
`Pr{let z ← oa >>= f}[q z]` shape, and nothing splits a product event or drops a draw whose result
the event ignores. Comparisons between two events (`≤`, union bound, complement) leave an
inequality between two lowered expectations. Missing: rules for the event algebra stated on
`prEvent` (PolyFun's `prEvent_bind_bind_and`, `prEvent_bind_const`, `prEvent_mono`, VCVio's
`prEvent_or_le`, `prEvent_bind_bind_swap`) in the lowering, or lowering both sides of an
event comparison to one expectation so that `wp` monotonicity and linearity apply.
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

/-! ## Draws in an event

gap(pvcgen, 2026-12-02), for the section: independence, reordering and dropping an unused draw.
`pvcgen` stops at `Std.WP.wp oa (fun x => wp ob (…)) ⊥` on each side. -/

example (oa : ProbComp α) (ob : ProbComp β) (p : α → Prop) (q : β → Prop) :
    Pr{let x ← oa; let y ← ob}[p x ∧ q y] = Pr{let x ← oa}[p x] * Pr{let y ← ob}[q y] := by
  fail_if_success (pvcgen; done)
  exact prEvent_bind_bind_and oa ob p q

example (oa : ProbComp α) (ob : ProbComp β) (r : α → β → Prop) :
    Pr{let x ← oa; let y ← ob}[r x y] = Pr{let y ← ob; let x ← oa}[r x y] := by
  fail_if_success (pvcgen; done)
  simp only [map_eq_bind_pure_comp]
  exact prEvent_bind_bind_swap oa ob fun x y => pure (r x y)

example (oa : ProbComp α) (ob : ProbComp β) (p : α → Prop) :
    Pr{let x ← oa; let _ ← ob}[p x] = Pr{let x ← oa}[p x] := by
  fail_if_success (pvcgen; done)
  calc Pr{let x ← oa; let _ ← ob}[p x]
      = prEvent (oa >>= fun x => ob >>= fun _ => pure (p x)) := by
        simp only [map_eq_bind_pure_comp]; rfl
    _ = prEvent (ob >>= fun _ => oa >>= fun x => pure (p x)) := prEvent_bind_bind_swap oa ob _
    _ = Pr{let x ← oa}[p x] := by
        rw [OracleComp.prEvent_bind_const, map_eq_bind_pure_comp]; rfl

/-! ## Comparing events

gap(pvcgen, 2026-12-02), for the section: monotonicity, the union bound, the complement, averaging
over a draw, and conditioning on a coin. `pvcgen` leaves an inequality or equation between lowered
expectations, and the integral form for the coin. -/

example (oa : ProbComp α) (p q : α → Prop) (h : ∀ x, p x → q x) :
    Pr{let x ← oa}[p x] ≤ Pr{let x ← oa}[q x] := by
  fail_if_success (pvcgen; done)
  exact prEvent_mono oa p q h

example (oa : ProbComp α) (p q : α → Prop) :
    Pr{let x ← oa}[p x ∨ q x] ≤ Pr{let x ← oa}[p x] + Pr{let x ← oa}[q x] := by
  fail_if_success (pvcgen; done)
  exact prEvent_or_le oa p q

example (oa : ProbComp α) (p : α → Prop) :
    Pr{let x ← oa}[¬ p x] = 1 - Pr{let x ← oa}[p x] := by
  fail_if_success (pvcgen; done)
  exact prEvent_not_eq_one_sub oa p

example (oa : ProbComp α) (f : α → ProbComp β) (q : β → Prop) (ε : ℝ≥0∞)
    (h : ∀ x, Pr{let y ← f x}[q y] ≤ ε) :
    Pr{let x ← oa; let y ← f x}[q y] ≤ ε := by
  fail_if_success (pvcgen; done)
  simpa only [map_bind] using prEvent_bind_le_of_forall_le oa f q h

example (oa ob : ProbComp α) (q : α → Prop) :
    Pr{let b ← $ᵗ Bool; let y ← if b then oa else ob}[q y] =
      (Pr{let y ← oa}[q y] + Pr{let y ← ob}[q y]) / 2 := by
  fail_if_success (pvcgen; done)
  simp only [← apply_ite, ← map_bind]
  rw [prEvent_bind_eq_sum_fintype]
  simp [ENNReal.div_eq_inv_mul, mul_add, Finset.filter_insert, Finset.filter_singleton]

end VCVioTest.ProgramLogic.NorthStar.Expectation
