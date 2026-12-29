/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.OracleComp.ProbCompLift
import VCVio.OracleComp.EvalDist.Measure

/-!
# Sampling Laws for Runtimes

A `ProbCompRuntime` is required only to commute with measurable maps. Its measure need not send
`pure x` to the Dirac measure, nor turn a bind into an integral. This file defines
`ProbCompRuntime.SamplingLaws runtime`, which asserts these two laws. A proof that splits a
computation in an arbitrary runtime at a bind takes them as a hypothesis. The bind law holds for
subprobability measures as they are: it does not condition on the first stage terminating, and
mass lost by either stage stays missing.

## Main definitions

* `ProbCompRuntime.SamplingLaws runtime`: the pure and bind laws for `runtime.evalDist`.

## Main statements

* `ProbCompRuntime.samplingLaws_probComp`: the runtime `ProbCompRuntime.probComp` satisfies them.
-/

public section

namespace ProbCompRuntime

universe v

variable {m : Type → Type v} [Monad m]

/-- The pure and bind laws for the measure of `runtime`, stated with every subset of the output
type measurable. `pure x` has the Dirac measure at `x`. For an event `p` on the final output, the
probability of `p` after `c >>= f` is the integral, against the output measure of `c`, of the
probability of `p` after `f x`. -/
structure SamplingLaws (runtime : ProbCompRuntime m) : Prop where
  /-- Pure computations denote the Dirac measure. -/
  pure_eq : ∀ {α : Type} (x : α),
    letI : MeasurableSpace α := ⊤
    runtime.evalDist (pure x) = MeasureTheory.Measure.dirac x
  /-- The probability of `p` after `c >>= f` is the integral over the outputs `x` of `c` of the
  probability of `p` after `f x`, with no normalization by the mass of `c`. -/
  bind_eq : ∀ {α β : Type} (c : m α) (f : α → m β) (p : β → Prop),
    letI : MeasurableSpace α := ⊤
    runtime.evalDist (p <$> (c >>= f)) {True} =
      ∫⁻ x, runtime.evalDist (p <$> f x) {True} ∂runtime.evalDist c

/-- The runtime `ProbCompRuntime.probComp` satisfies the pure and bind laws. -/
theorem samplingLaws_probComp : SamplingLaws probComp where
  pure_eq x := by simp [probComp_evalDist]
  bind_eq {α} {β} c f p := by
    let : MeasurableSpace α := ⊤
    simpa only [probComp_evalDist, ← prEvent_eq_evalDist_map]
      using prEvent_bind_eq_lintegral_of_discrete c f p

end ProbCompRuntime
