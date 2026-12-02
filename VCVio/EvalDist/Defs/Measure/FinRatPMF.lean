/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import ToMathlib.ProbabilityTheory.FinRatPMF.Measure
public import VCVio.EvalDist.Defs.Measure.Core

/-!
# Measure semantics for executable rational sampling

`FinRatPMF.Raw α` is a distribution stored as an array of outcomes in `α` with nonnegative
rational weights that sum to one. It is a computable monad, and this file gives it measure
semantics. A value `p` denotes the finite sum of weighted Dirac measures
`FinRatPMF.Raw.toMeasure p`, on any measurable space on `α`. The semantics sends `pure` to a
Dirac measure and satisfies the bind law for measurable continuations. Every value has total
mass one. The probability of a single outcome, or of a measurable event with decidable
membership, is a rational sum that can be computed.

## Main definitions

* `FinRatPMF.Raw.instEvalDistSemantics`: `𝒟[p]` is the weighted sum of Dirac measures of `p`.
* `FinRatPMF.Raw.instLawfulEvalDistSemantics`: the semantics satisfies the `pure` and bind laws.

## Main statements

* `FinRatPMF.Raw.evalDist_apply_singleton_eq_prob`: `𝒟[p] {x}` is the rational probability
  `p.prob x`.
* `FinRatPMF.Raw.evalDist_apply`: the probability of a measurable event is the sum of the
  weights of the entries whose outcome lies in the event.
* `FinRatPMF.Raw.evalDist_uniform`: `FinRatPMF.Raw.uniform` denotes the uniform distribution.
-/

public section

open MeasureTheory

universe u

namespace FinRatPMF.Raw

/-- A raw distribution `p` denotes `p.toMeasure`, the sum over its entries `(a, w)` of `w` times
the Dirac measure at `a`. -/
noncomputable instance instEvalDistSemantics : EvalDistSemantics Raw where
  denote := toMeasure
  apply_univ_le_one p := le_of_eq (toMeasure_apply_univ p)

instance instLawfulEvalDistSemantics : LawfulEvalDistSemantics Raw where
  denote_pure := toMeasure_pure
  denote_bind := toMeasure_bind

variable {α : Type u} [MeasurableSpace α]

/-- The denotation is the measure of the raw distribution. -/
theorem evalDist_eq_toMeasure (p : Raw α) : 𝒟[p] = p.toMeasure := rfl

/-- Executable rational sampling has total mass one. -/
theorem evalDist_apply_univ (p : Raw α) : 𝒟[p] Set.univ = 1 := toMeasure_apply_univ p

instance instIsProbabilityMeasureEvalDist (p : Raw α) : IsProbabilityMeasure 𝒟[p] :=
  inferInstanceAs (IsProbabilityMeasure p.toMeasure)

/-- The probability of the outcome `x` is the rational number `p.prob x`, the sum of the weights
of the entries of `p` with outcome `x`. -/
@[simp]
theorem evalDist_apply_singleton_eq_prob [MeasurableSingletonClass α] [DecidableEq α]
    (p : Raw α) (x : α) : 𝒟[p] {x} = ((p.prob x : NNReal) : ENNReal) :=
  toMeasure_apply_singleton p x

/-- `FinRatPMF.Raw.uniform`, which gives each element of a finite inhabited type the same weight,
denotes the uniform probability measure. -/
@[simp]
theorem evalDist_uniform [MeasurableSingletonClass α] [FinEnum α] [Inhabited α] :
    𝒟[Raw.uniform (α := α)] = ProbabilityTheory.uniformOn Set.univ :=
  toMeasure_uniform

/-- The probability of a measurable event with decidable membership is a rational sum: the sum
of the weights of the entries of `p` whose outcome lies in the event. -/
theorem evalDist_apply (p : Raw α) {event : Set α} (hevent : MeasurableSet event)
    [DecidablePred (· ∈ event)] :
    𝒟[p] event = (((p.toList.filter fun a ↦ a.1 ∈ event).map Prod.snd).sum : NNReal) :=
  toMeasure_apply p hevent

end FinRatPMF.Raw
