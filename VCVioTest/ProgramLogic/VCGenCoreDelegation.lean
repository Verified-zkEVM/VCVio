/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics

/-!
# `pvcgen` on core `vcgen`

`pvcgen` lowers an event over several draws to a triple with the indicator of the event, hands
the triple to core `vcgen` with the `@[spec]` rules of the lower reading, and closes the
arithmetic that remains with `simp`. Probability-one goals take the pointwise rules and descend
through every draw; fractional bounds take the exact rules, which keep the averages of the draws.
`vcstep` stays a single step. `pvcgen r` runs the route `r` alone, and `pvcgen?` suggests the route
that closed the goal.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal

namespace VCVioTest.ProgramLogic.VCGenCoreDelegation

example : Pr{let b ← $ᵗ Bool}[(b || true) = true] = 1 := by
  pvcgen

example : Pr{let b ← $ᵗ Bool; let c ← $ᵗ Bool}[(b || c || true) = true] = 1 := by
  pvcgen

example : (1 : ℝ≥0∞) ≤ Pr{let b ← $ᵗ Bool; let c ← $ᵗ Bool}[(b || c || true) = true] := by
  pvcgen

example (n : ℕ) : Pr{let i ← $[0..n]; let b ← $ᵗ Bool}[i.val ≤ n ∨ b = true] = 1 := by
  pvcgen

example :
    Pr{let b ← $ᵗ Bool
       let c ← (match b with | true => pure false | false => $ᵗ Bool : ProbComp Bool)}[
        (c || true) = true] = 1 := by
  pvcgen

example : (4⁻¹ : ℝ≥0∞) ≤ Pr{let b ← $ᵗ Bool; let c ← $ᵗ Bool}[(b && c) = true] := by
  pvcgen
  norm_num [ENNReal.div_eq_inv_mul, Finset.filter_insert, Finset.filter_singleton,
    ← ENNReal.mul_inv]

variable {ι : Type} {spec : OracleSpec ι} [OracleSpec.AnswerMeasure spec]

example (t : spec.Domain) (p : spec.Range t → spec.Range t → Prop) (hp : ∀ u v, p u v) :
    Pr{let u ← (query t : OracleComp spec _)
       let v ← (query t : OracleComp spec _)}[p u v] = 1 := by
  pvcgen

example {oa : OracleComp spec ι} {f : ι → OracleComp spec Bool}
    {pre : ℝ≥0∞} {cut : ι → ℝ≥0∞} {post : Bool → ℝ≥0∞}
    (hoa : Triple pre oa cut) (hob : ∀ x, Triple (cut x) (f x) post) :
    Triple pre (oa >>= f) post := by
  vcstep
  vcstep with hoa
  vcstep with hob

section

open scoped OracleComp.ProgramLogic Std.WP OracleComp.Lower

-- With the automatic constant rule disabled, `pvcgen` evaluates the constant expectation with
-- `wp_const`.
attribute [-simp] ExpectationWP.Lower.wp_const_of_oracle in
example {α : Type} (oa : OracleComp spec α) (n : ℕ) (I : ℝ≥0∞) :
    ⦃ I ⦄ oa.replicate n ⦃ fun _ => I ⦄ := by
  pvcgen

end

/-! ## Routes -/

example : Pr{let b ← $ᵗ Bool; let c ← $ᵗ Bool}[(b || c || true) = true] = 1 := by
  pvcgen pointwise

example : Pr{let b ← $ᵗ Bool}[b = true] = 2⁻¹ := by
  pvcgen compute

/-- error: pvcgen lower: this route does not close the goal -/
#guard_msgs in
example : Pr{let b ← $ᵗ Bool}[b = true] = 2⁻¹ := by
  pvcgen lower

/-- info: Try this:

  [apply] pvcgen compute -/
#guard_msgs in
example : Pr{let b ← $ᵗ Bool}[b = true] = 2⁻¹ := by
  pvcgen?

/-- info: Try this:

  [apply] pvcgen triple inv (fun _ _ s => I s) -/
#guard_msgs in
open scoped OracleComp.ProgramLogic Std.WP OracleComp.Lower in
example {α σ : Type} {f : σ → α → OracleComp spec σ} {l : List α} {s₀ : σ} {I : σ → ℝ≥0∞}
    (hstep : ∀ s x, x ∈ l → ⦃ I s ⦄ f s x ⦃ I ⦄) :
    ⦃ I s₀ ⦄ l.foldlM f s₀ ⦃ I ⦄ := by
  pvcgen?

open scoped OracleComp.ProgramLogic Std.WP OracleComp.Lower in
example {α σ : Type} {f : σ → α → OracleComp spec σ} {l : List α} {s₀ : σ} {I : σ → ℝ≥0∞}
    (hstep : ∀ s x, x ∈ l → ⦃ I s ⦄ f s x ⦃ I ⦄) :
    ⦃ I s₀ ⦄ l.foldlM f s₀ ⦃ I ⦄ := by
  pvcgen triple inv (fun _ _ s => I s)

/-! ## Hypotheses that rewrite into each other

`simp_all` splits `hf : ∀ b, f (!b) =ᵈ f b` at `true` and `false` into two equations that rewrite
into each other, and reaches the recursion limit. A route on which that happens does not close the
goal, and when no route closes it, `pvcgen` leaves it evaluated. -/

example {β : Type} (f : Bool → ProbComp β) (q : β → Prop) :
    Pr{let b ← $ᵗ Bool; let y ← f (!b)}[q y] = Pr{let b ← $ᵗ Bool; let y ← f b}[q y] := by
  pvcgen

example {β : Type} (f : Bool → ProbComp β) (q : β → Prop) (_hf : ∀ b, f (!b) =ᵈ f b) :
    Pr{let b ← $ᵗ Bool; let y ← f (!b)}[q y] = Pr{let b ← $ᵗ Bool; let y ← f b}[q y] := by
  pvcgen

open scoped OracleComp.Lower in
example {β : Type} (f : Bool → ProbComp β) (q : β → Prop) (hf : ∀ b, f (!b) =ᵈ f b) :
    Pr{let b ← $ᵗ Bool; let y ← f (!b)}[q y] = Pr{let y ← f true}[q y] := by
  pvcgen
  have h : Std.WP.wp (f false) (fun y => 𝟙⟦q y⟧) Lean.Order.bot =
      Std.WP.wp (f true) (fun y => 𝟙⟦q y⟧) Lean.Order.bot := hf true _
  rw [tsum_bool, Bool.not_false, Bool.not_true, h, Nat.card_eq_fintype_card, Fintype.card_bool,
    ← two_mul, Nat.cast_ofNat, mul_comm,
    ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

end VCVioTest.ProgramLogic.VCGenCoreDelegation
