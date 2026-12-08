/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import VCVio.OracleComp.Coinductive.Responder
public import VCVio.EvalDist.Defs.Measure
public import PolyFun.Control.Monad.Measure.WithFailure
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Measure.GiryMonad
public import VCVio.EvalDist.ProbabilityNotation
public import VCVioTest.MeasureSemantics
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Canaries for kernel-valued semantics

Checks the `StateT` first-marginal laws, a reader kernel at a continuous environment, the kernel of
a computation family that can fail, the coherent executable responder bridge (a `ProbComp` handler
whose output measures are the kernel), and a kernel-native responder whose state space is genuinely
continuous.
-/

public section

open MeasureTheory ProbabilityTheory OracleSpec

namespace VCVioTest.KernelSemantics

/-! ## `StateT` marginals and a continuous reader environment

`simp` and `grind` reach `StateT.evalDist_run'` and the first marginal of the state kernel; they
fail if either law leaves its set. The reader kernel at a real-valued environment fails if the
measurability premise of `ReaderT.evalDistKernel` can no longer be discharged off a discrete
space. -/

example (mx : StateT Bool ProbComp ℝ) (state : Bool) :
    𝒟[mx.run' state] = (𝒟[mx state]).fst := by simp

example (mx : StateT Bool ProbComp Bool) (state : Bool) {bound : ENNReal}
    (h : (𝒟[mx state]).fst {true} ≤ bound) : 𝒟[mx.run' state] {true} ≤ bound := by grind

example (mx : StateT Bool ProbComp ℝ) (state : Bool) :
    (StateT.evalDistKernelOfDiscrete mx).fst state Set.univ = 1 := by simp

open VCVioTest.MeasureSemantics in
example (f : ℝ → ℝ) (hf : Measurable f) :
    let family : ReaderT ℝ (PFunctor.FreeM gaussSpec) ℝ := fun x ↦ pure (f x)
    IsMarkovKernel (ReaderT.evalDistKernel family (by
      simpa only [family, evalDist_pure, Function.comp_def] using
        Measure.measurable_dirac.comp hf)) := by
  dsimp only
  infer_instance

-- The only check that the discrete reader kernel is found to be Markov for a computation that
-- cannot fail.
example (mx : ReaderT Bool ProbComp ℝ) :
    IsMarkovKernel (ReaderT.evalDistKernelOfDiscrete mx) := inferInstance

/-! ## Subprobability computation families -/

-- The only checks that the discrete reader and state wrappers over `OptionT ProbComp` are found
-- to be subprobability kernels.
example (mx : ReaderT Bool (OptionT ProbComp) ℝ) :
    IsSubprobabilityKernel (ReaderT.evalDistKernelOfDiscrete mx) := inferInstance

example (mx : StateT Bool (OptionT ProbComp) ℝ) :
    IsSubprobabilityKernel (StateT.evalDistKernelOfDiscrete mx) := inferInstance

-- The only check at a continuous output space (the Gaussian specification) that the law of a
-- computation that can fail, with its failure mass kept, is found to be a probability measure.
open VCVioTest.MeasureSemantics in
example (mx : OptionT (PFunctor.FreeM gaussSpec) ℝ) :
    IsProbabilityMeasure (evalDistWithFailure mx) := inferInstance

@[expose] noncomputable def lossyFamily (input : Bool) :
    OptionT (PFunctor.FreeM VCVioTest.MeasureSemantics.gaussSpec) Bool :=
  if input then pure true else failure

noncomputable def lossyKernel : Kernel Bool Bool :=
  evalDistKernelOfDiscrete lossyFamily

example : lossyKernel true = Measure.dirac true := by
  simp [lossyKernel, lossyFamily]

example : lossyKernel false = 0 := by
  simp [lossyKernel, lossyFamily]

/-! ## Executable responders

A toggling responder runs against an echoing strategy, read through
`iterateAgainstKernel_eq_evalDist` at one and two steps. These fail if a step swaps the responder
and strategy states, updates the strategy with anything but the answer, or applies the wrong
number of steps. -/

@[expose, reducible] def boolAnswerSpec : OracleSpec PUnit := fun _ => Bool

@[reducible] noncomputable def togglingResponder : ProbResponder boolAnswerSpec :=
  .ofQueryImpl ⟨fun _ state => pure (state, !state)⟩

section DiscreteWiredCanaries

noncomputable local instance : MeasurableSpace Bool :=
  togglingResponder.instMeasurableSpaceRange PUnit.unit
local instance : DiscreteMeasurableSpace Bool := ⟨fun _ => trivial⟩

def echoStrategy : OracleStrategy Bool boolAnswerSpec :=
  PFunctor.DynSystem.mk' (fun _ => PUnit.unit) fun _ answer => answer

theorem echoUpdate_measurable : ∀ p : togglingResponder.State × Bool,
    letI := togglingResponder.instMeasurableSpaceRange
      (echoStrategy.expose p.2)
    Measurable fun q : boolAnswerSpec.Range (echoStrategy.expose p.2) ×
        togglingResponder.State =>
      (q.2, echoStrategy.update p.2 q.1) :=
  fun _ => Measurable.of_discrete

theorem echoStepFamily_measurable : Measurable
    (OracleStrategy.stepAgainstMeasure echoStrategy togglingResponder
      echoUpdate_measurable) :=
  Measurable.of_discrete

noncomputable def togglingIterKernel (n : ℕ) : Kernel (Bool × Bool) (Bool × Bool) :=
  OracleStrategy.iterateAgainstKernel echoStrategy togglingResponder
    echoUpdate_measurable echoStepFamily_measurable n

example (p : Bool × Bool) :
    togglingIterKernel 1 p = Measure.dirac (!p.1, p.1) := by
  rw [togglingIterKernel, OracleStrategy.iterateAgainstKernel_eq_evalDist]
  simp [OracleStrategy.iterateAgainst_succ, OracleStrategy.stepAgainst_apply, togglingResponder,
    echoStrategy]

example (p : Bool × Bool) :
    togglingIterKernel 2 p = Measure.dirac (p.1, !p.1) := by
  rw [togglingIterKernel, OracleStrategy.iterateAgainstKernel_eq_evalDist]
  simp [OracleStrategy.iterateAgainst_succ, OracleStrategy.stepAgainst_apply, togglingResponder,
    echoStrategy]

end DiscreteWiredCanaries

/-! ## A kernel-native continuous-state responder

`realEchoResponder` is the test: a `ProbResponder` whose state space is `ℝ`. It fails to elaborate
if `ProbResponder` comes to require a discrete or countable state. -/

@[expose, reducible] def realAnswerSpec : OracleSpec PUnit := fun _ => ℝ

noncomputable def realEchoResponder : ProbResponder realAnswerSpec where
  State := ℝ
  instMeasurableSpaceState := inferInstance
  instMeasurableSpaceRange := fun _ => inferInstance
  answerKernel _ := Kernel.deterministic (fun state => (state, state)) (by fun_prop)
  answerKernel_isSubprobability _ := by infer_instance

end VCVioTest.KernelSemantics
