/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import VCVio.EvalDist.ResumptionMeasure
public import VCVio.EvalDist.Divergence.KLDivergence
public import VCVio.EvalDist.MeasureTVDist.Basic
public import VCVio.OracleComp.EvalDist.Measure
public import PolyFun.Control.Monad.Measure.Relational
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.Probability.Divergence.RenyiTotalVariation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import ToCslib.MeasureTheory.MeasurableSpace.Instances
public import Examples.OneTimePad.Basic

/-!
# Canaries for the measure denotation

Checks on the measure denotation of `PolyFun.PFunctor.Free.Measure`, kept in the test library so
they stay out of the timed build.

The continuous oracle is the capability check. Its answers are drawn from
`ProbabilityTheory.gaussianReal`, which has no atoms, so no countably supported distribution can
express it; the measure denotation gives it a meaning. The discrete coin interface then checks
a composition law, transformer stacks and fuelled resumptions on a finite interface.
-/

public section

open MeasureTheory ProbabilityTheory PFunctor OracleSpec OracleComp ENNReal

namespace VCVioTest.MeasureSemantics

/-! ## Optional measure kernels

`fun_prop` proves that eliminating an `Option` into `0` or a Dirac measure after a measurable map
is measurable. It fails if `fun_prop` loses its rule for `Option.elim` into measures. -/

example {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : β → Option α) (hf : Measurable f) :
    Measurable (fun b => (f b).elim (0 : Measure α) Measure.dirac) := by
  fun_prop

/-! ## A continuous oracle -/

/-- An interface with a single operation, answered by a real number. -/
@[expose, reducible] def gaussSpec : PFunctor.{0, 0} := ⟨PUnit, fun _ => ℝ⟩

/-- The operation is answered by a standard Gaussian, a law with no atoms. -/
noncomputable instance : gaussSpec.AnswerMeasure where
  toMeasure _ := gaussianReal 0 1
  isProbabilityMeasure _ := instIsProbabilityMeasureGaussianReal 0 1

/-- Sampling the oracle once denotes the standard Gaussian on `ℝ`.

Its subject is not countably supported, so no discrete semantics can state it. -/
theorem denote_gauss_lift :
    FreeM.denote (P := gaussSpec) (FreeM.lift PUnit.unit) = gaussianReal 0 1 :=
  FreeM.denote_lift (P := gaussSpec) PUnit.unit

/-- A genuinely continuous continuation composes through the Giry bind once its measurability is
made explicit. -/
@[expose] noncomputable def shiftedGaussian : FreeM gaussSpec ℝ :=
  FreeM.liftBind PUnit.unit fun sample => pure (sample + 1)

theorem denote_shiftedGaussian :
    FreeM.denote shiftedGaussian =
      Measure.bind (gaussianReal 0 1) fun sample => Measure.dirac (sample + 1) := by
  apply FreeM.denote_liftBind (P := gaussSpec)
  change AEMeasurable (fun sample : ℝ => Measure.dirac (sample + 1)) (gaussianReal 0 1)
  fun_prop

/-- The continuous composition remains a probability measure. This proof is the canary for the
measurable-continuation boundary that a discrete semantics cannot state. -/
theorem isProbabilityMeasure_denote_shiftedGaussian :
    IsProbabilityMeasure (FreeM.denote shiftedGaussian) := by
  apply FreeM.isProbabilityMeasure_denote_liftBind
  · change AEMeasurable (fun sample : ℝ => Measure.dirac (sample + 1)) (gaussianReal 0 1)
    fun_prop
  · exact Filter.Eventually.of_forall fun _ => ⟨by simp⟩

/-! ## A discrete interface -/

/-- An interface with a single operation, answered by a coin flip. -/
@[expose, reducible] def coinSpec : PFunctor.{0, 0} := ⟨PUnit, fun _ => Bool⟩

noncomputable instance : coinSpec.AnswerMeasure := AnswerMeasure.uniformOfFiniteNonempty _

/-! ## Product measures

The product law is applied to a `do` block, the spelling that users write. It fails if `do`
notation stops elaborating to the `FreeM.bind` that `denote_bind_bind_prod_mk_eq_prod` is stated
with (gotcha 13). -/

/-- Two answer-independent executions denote the Mathlib product measure. -/
example (first second : FreeM coinSpec Bool) :
    FreeM.denote (do
      let x ← first
      let y ← second
      pure (x, y)) = (FreeM.denote first).prod (FreeM.denote second) :=
  FreeM.denote_bind_bind_prod_mk_eq_prod first second

/-! ## Transformer stacks retain their effects

The reader kernel passes its environment to the computation, and the state kernel runs the
computation from its input state; `rfl` checks both at concrete inputs. They fail if either kernel
drops or reorders its input. -/

/-- The reusable total semantics for the discrete coin interface. -/
noncomputable def coinMeasureSemantics : ProbabilitySemantics (FreeM coinSpec) :=
  ProbabilitySemantics.freeM

/-- A reader computation exposes its environment as the input of a Markov kernel. -/
@[expose] def echoEnvironment : ReaderT Bool (FreeM coinSpec) Bool :=
  fun environment => pure environment

noncomputable def echoEnvironmentKernel : Kernel Bool Bool :=
  coinMeasureSemantics.readerTKernel echoEnvironment Measurable.of_discrete

example (environment : Bool) :
    echoEnvironmentKernel environment = Measure.dirac environment := rfl

/-- A stateful computation denotes a Markov kernel from initial states to result/final-state
pairs. Discreteness makes the kernel's measurability obligation immediate. -/
@[expose] def rememberState : StateT Bool (FreeM coinSpec) Bool :=
  fun state => pure (state, !state)

noncomputable def rememberStateKernel : Kernel Bool (Bool × Bool) :=
  coinMeasureSemantics.stateTKernel rememberState Measurable.of_discrete

example (state : Bool) :
    rememberStateKernel state = Measure.dirac (state, !state) := rfl

/-! ## Finite observations of possible nontermination

A resumption that returns after one query has no output mass at fuel `0`, which `simp` closes
alone, returns `true` at fuel `1`, and has returned mass one. These fail on an off-by-one fuel
count, on cutoff mass counted as output, or if `outputMeasure_query_zero` leaves the simp set. -/

/-- A resumption that needs one visible query before returning. -/
@[expose] def delayedTrue : Resumption coinSpec Bool :=
  Resumption.query PUnit.unit fun _ => pure true

/-- At zero fuel the computation has no returned-output mass. -/
example : Resumption.outputMeasure 0 delayedTrue = 0 := by
  simp [delayedTrue]

-- The control for the zero-fuel example: without `outputMeasure_query_zero` in the simp set,
-- `simp` leaves the goal open, so that example checks the lemma's simp attribute.
attribute [-simp] Resumption.outputMeasure_query_zero in
example : Resumption.outputMeasure 0 delayedTrue = 0 := by
  fail_if_success (simp [delayedTrue]; done)
  rw [delayedTrue, Resumption.outputMeasure_query_zero (P := coinSpec)]

/-- At one unit of fuel it has returned `true`; the cutoff marker has not been conflated with a
failure result. -/
theorem outputMeasure_one_delayedTrue :
    Resumption.outputMeasure 1 delayedTrue = Measure.dirac true := by
  rw [delayedTrue, Resumption.outputMeasure_query_succ (P := coinSpec)]
  rw [Measure.bind_const,
    (AnswerMeasure.isProbabilityMeasure (P := coinSpec) PUnit.unit).measure_univ, one_smul]
  exact Resumption.outputMeasure_pure (P := coinSpec) 0 true

/-- The fuel-free returned-output semantics sees the delayed return with total mass one. -/
example : Resumption.returnedMeasure delayedTrue Set.univ = 1 := by
  apply le_antisymm (Resumption.returnedMeasure_apply_univ_le_one delayedTrue)
  calc
    1 = Resumption.outputMeasure 1 delayedTrue Set.univ := by
      rw [outputMeasure_one_delayedTrue]
      simp
    _ ≤ Resumption.returnedMeasure delayedTrue Set.univ :=
      (Resumption.outputMeasure_le_returnedMeasure 1 delayedTrue) Set.univ

/-! ## Relational and divergence laws beyond the discrete case

Each of these holds where no discrete semantics applies, and is the only check of that generality:
reflexivity of relational reasoning on a continuous program, divergence post-processing at output
types that are any measurable space (not only discrete ones), and Rényi reflexivity on a Gaussian
at every order. -/

open InformationTheory

/-- Relational reasoning applies directly to a continuous denotation. -/
example : ExpectationWP.RelWP shiftedGaussian shiftedGaussian (· = ·) :=
  ExpectationWP.relWP_refl shiftedGaussian

/-- Post-processing two computations by the same continuation cannot increase their divergence.

This is the game-hopping shape, and it is Mathlib's `klDiv_comp_right_le`: `Measure.bind` and
kernel composition are the same operation, so no transport is involved. -/
example {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    (mx my : FreeM coinSpec α) (f : α → FreeM coinSpec β) :
    klDiv (FreeM.denote (mx >>= f)) (FreeM.denote (my >>= f))
      ≤ klDiv (FreeM.denote mx) (FreeM.denote my) :=
  FreeM.klDiv_denote_bind_le mx my f

/-- The same for post-processing by a function. -/
example {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    (g : α → β) (mx my : FreeM coinSpec α) :
    klDiv (FreeM.denote (g <$> mx)) (FreeM.denote (g <$> my))
      ≤ klDiv (FreeM.denote mx) (FreeM.denote my) :=
  FreeM.klDiv_denote_map_le g mx my

/-- Renyi between two continuous laws. -/
example (a : ℝ) : renyiMGF a (gaussianReal 0 1) (gaussianReal 0 1) = 1 := renyiMGF_self a _

end VCVioTest.MeasureSemantics
