/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.ProgramLogic.Unary.WP.Measure
public import VCVio.OracleComp.EvalDist.Measure

/-!
# Expectation weakest preconditions of oracle computations without measurability

This file proves laws of the expectation reading `ExpectationWP.Lower`
(`VCVio.ProgramLogic.Unary.WP.Measure`) for oracle computations `mx : OracleComp spec α`, in which
`wp mx post` is the expected value of `post` over the outputs of `mx`. Unlike the general laws,
these need no measurable space on `α` and no measurability of the postcondition, and they replace
almost-everywhere hypotheses by hypotheses on the possible outputs `support mx`: a bound that holds
at every possible output holds almost everywhere under the answer measures. Answer types carry
the discrete σ-algebra. The lemmas assume only `[OracleSpec.AnswerMeasure spec]`: the answer
measures need not be uniform, and an answer may have probability zero. The output measure of an
oracle computation has total mass one. A constant postcondition `c` therefore has weakest
precondition `c`.

## Main statements

* `ExpectationWP.Lower.wp_mono_of_support`: if `f ≤ g` at every possible output, then
  `wp mx f ≤ wp mx g`.
* `ExpectationWP.Lower.wp_const_of_oracle`: `wp mx (fun _ ↦ c) = c`.
* `ExpectationWP.Lower.wp_add_of_oracle`, `ExpectationWP.Lower.wp_const_mul_of_oracle`,
  `ExpectationWP.Lower.wp_finsetSum_of_oracle`: `wp mx` is linear in the postcondition.
* `ExpectationWP.Lower.wp_le_const_of_support`: if `f ≤ c` at every possible output, then
  `wp mx f ≤ c`.
-/

public section

open MeasureTheory Std.WP
open scoped ENNReal ExpectationWP.Lower

universe u

namespace ExpectationWP.Lower

variable {ι : Type u} {spec : OracleSpec.{u, 0} ι}
  [OracleSpec.AnswerMeasure spec]
  {α : Type}

/-- If `f x ≤ g x` at every possible output `x` of `mx`, then `wp mx f ≤ wp mx g`. -/
@[gcongr]
theorem wp_mono_of_support (mx : OracleComp spec α) {f g : α → ENNReal}
    (hfg : ∀ x ∈ support mx, f x ≤ g x) : wp mx f Lean.Order.bot ≤ wp mx g Lean.Order.bot := by
  change MAlgOrdered.μ (mx >>= fun x ↦ pure (f x)) ≤ MAlgOrdered.μ (mx >>= fun x ↦ pure (g x))
  rw [μ_eq_lintegral, μ_eq_lintegral]
  apply OracleComp.lintegral_evalDist_bind_mono_of_support mx _ _ measurable_id measurable_id
  intro a ha
  simpa only [evalDist_pure, lintegral_dirac, id_eq] using hfg a ha

/-- A constant postcondition `c` has weakest precondition `c`, because the output measure of an
oracle computation has total mass one. -/
@[simp]
theorem wp_const_of_oracle (mx : OracleComp spec α) (c : ENNReal)
    (epost : EStack⟨⟩ := Lean.Order.bot) : wp mx (fun _ ↦ c) epost = c := by
  change wp mx (fun _ ↦ c) Lean.Order.bot = c
  rw [wp_eq_lintegral_map]
  simp

/-- Expectation is additive in the postcondition, with no measurability hypothesis. -/
theorem wp_add_of_oracle (mx : OracleComp spec α) (f g : α → ENNReal) :
    wp mx (fun x ↦ f x + g x) Lean.Order.bot = wp mx f Lean.Order.bot + wp mx g Lean.Order.bot := by
  let obs : α → ENNReal × ENNReal := fun x ↦ (f x, g x)
  let : MeasurableSpace α := MeasurableSpace.comap obs inferInstance
  have hobs : Measurable obs := comap_measurable obs
  exact wp_add mx f g (measurable_fst.comp hobs) (measurable_snd.comp hobs)

/-- Scaling the postcondition by `c` scales its expectation by `c`, with no measurability
hypothesis. -/
theorem wp_const_mul_of_oracle (mx : OracleComp spec α) (c : ENNReal) (f : α → ENNReal) :
    wp mx (fun x ↦ c * f x) Lean.Order.bot = c * wp mx f Lean.Order.bot := by
  let : MeasurableSpace α := MeasurableSpace.comap f inferInstance
  exact wp_const_mul mx c f (comap_measurable f)

/-- The expectation of a finite sum of postconditions is the sum of their expectations. -/
theorem wp_finsetSum_of_oracle {κ : Type*} (mx : OracleComp spec α) (s : Finset κ)
    (f : κ → α → ENNReal) :
    wp mx (fun x ↦ ∑ i ∈ s, f i x) Lean.Order.bot = ∑ i ∈ s, wp mx (f i) Lean.Order.bot := by
  let obs : α → (κ → ENNReal) := fun x i ↦ f i x
  let : MeasurableSpace α := MeasurableSpace.comap obs inferInstance
  have hobs : Measurable obs := comap_measurable obs
  exact wp_finsetSum mx s f fun i _ ↦ (measurable_pi_apply i).comp hobs

/-- If `f x ≤ c` at every possible output `x` of `mx`, then `wp mx f ≤ c`. -/
theorem wp_le_const_of_support (mx : OracleComp spec α) {f : α → ENNReal} {c : ENNReal}
    (hf : ∀ x ∈ support mx, f x ≤ c) : wp mx f Lean.Order.bot ≤ c :=
  (wp_mono_of_support mx hf).trans_eq (wp_const_of_oracle mx c)

/-- If `f x ≤ c + g x` at every possible output `x` of `mx`, then `wp mx f ≤ c + wp mx g`. -/
theorem wp_le_const_add_of_support (mx : OracleComp spec α) {f g : α → ENNReal} {c : ENNReal}
    (hfg : ∀ x ∈ support mx, f x ≤ c + g x) :
    wp mx f Lean.Order.bot ≤ c + wp mx g Lean.Order.bot := by
  refine (wp_mono_of_support mx hfg).trans_eq ?_
  rw [wp_add_of_oracle, wp_const_of_oracle]

end ExpectationWP.Lower
