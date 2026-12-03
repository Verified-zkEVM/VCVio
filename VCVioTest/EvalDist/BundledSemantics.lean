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
universe is Markov when every output measure is a probability measure. Under a total semantics,
the `OptionT`, `ExceptT` and `WriterT` denotations have total mass one by `simp`. The import surface
contains no `PMF` backend.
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

section total

variable {m : Type u → Type v} {α ε ω : Type u}
  [MeasurableSpace α] [MeasurableSpace ε] [MeasurableSpace ω] (sem : ProbabilitySemantics m)

-- A total semantics keeps `none`, errors and logs in its outcome space: each of `optionT`,
-- `exceptT` and `writerT` denotes a probability measure that `simp` sees. This fails if one of the
-- three instances in `VCVio/EvalDist/MeasureSemantics.lean` stops being an instance.
example (mx : OptionT m α) (my : ExceptT ε m α) (mz : WriterT ω m α) :
    sem.optionT mx Set.univ = 1 ∧ sem.exceptT my Set.univ = 1 ∧ sem.writerT mz Set.univ = 1 := by
  simp

-- The control for the example above: without the `optionT` instance, `simp` cannot close the
-- `optionT` goal.
attribute [-instance] ProbabilitySemantics.isProbabilityMeasure_optionT in
example (mx : OptionT m α) : sem.optionT mx Set.univ = 1 := by
  fail_if_success simp
  exact measure_univ (μ := sem.denote mx.run)

end total

end VCVioTest.BundledSemantics
