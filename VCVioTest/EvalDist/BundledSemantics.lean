/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import PolyFun.Control.Monad.Measure.Deterministic
public import VCVio.EvalDist.Defs.Measure.Core
public import VCVio.EvalDist.ProbabilityNotation
public import ToMathlib.Control.Except
public import ToMathlib.Control.Option
public import VCVio.EvalDist.MeasureSemantics

/-!
# Bundled measure and kernel inference canaries

Local semantics bundles expose their mass certificates to the simplifier: a bundle's mass bound,
the unit mass of a lossless computation under the bundle built from the global semantics, and the
zero mass of an optional failure close by `simp`. A bundle's kernel over an environment in its own
universe is Markov when every output measure is a probability measure. The import surface contains
no `PMF` backend.
-/

public section

open MeasureTheory ProbabilityTheory

run_cmd do
  let env ← Lean.getEnv
  if env.contains `PMF then
    throwError "bundled semantics unexpectedly import PMF"

namespace VCVioTest.BundledSemantics

universe u v w

section observations

variable {m : Type u → Type v} [Monad m] {α : Type u} {ρ : Type w}
  [MeasurableSpace α] [MeasurableSpace ρ] (sem : SemanticsVia m) (mx : m α)

example : sem.evalDist mx Set.univ ≤ 1 := by simp

example (f : ρ → m α) (hf : Measurable fun r ↦ sem.evalDist (f r))
    [∀ r, IsProbabilityMeasure (sem.evalDist (f r))] :
    IsMarkovKernel (sem.evalDistKernel f hf) := inferInstance

end observations

section global

variable {m : Type u → Type v} [Monad m] [EvalDistSemantics m]
  {α : Type u} [MeasurableSpace α]

example (mx : m α) [IsProbabilityMeasure 𝒟[mx]] :
    (SemanticsVia.ofEvalDistSemantics m).evalDist mx Set.univ = 1 := by simp

variable [LawfulPureEvalDistSemantics m]

example : (SemanticsVia.optionT m).evalDist (failure : OptionT m α) = 0 := by
  simp

end global

end VCVioTest.BundledSemantics
