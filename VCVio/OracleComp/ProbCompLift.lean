/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import PolyFun.Control.Monad.Measure.SemanticsVia
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Measure.GiryMonad
public import PolyFun.Control.Monad.Hom
import VCVio.EvalDist.Monad.Measure

/-!
# Runtimes for Security Experiments

A security experiment runs in an ambient monad `m`, often `OracleComp spec` for a `spec` with
oracles besides `unifSpec`. To state the probability that the experiment succeeds, a proof needs
two things that `m` does not fix by itself:

1. a measure on the successful outputs of each computation in `m`. For `m = OracleComp spec` it
   fixes how the oracles of `spec` answer;
2. a way to run a plain `ProbComp` sampler inside `m`, to sample fresh public randomness.

This file packages the second as `ProbCompLift m`, a monad morphism `ProbComp →ᵐ m`, and both
together as `ProbCompRuntime m`. An experiment takes a `runtime : ProbCompRuntime m` as an
argument, samples with `runtime.liftProbComp` (for example `runtime.liftProbComp ($ᵗ Bool)` for a
challenge bit), and its advantage is a probability under `runtime.evalDist`. The runtime of plain
`ProbComp` is `ProbCompRuntime.probComp`. The runtimes `ProbCompRuntime.withStateOracle`, for an
oracle implemented by a stateful handler, and `ProbCompRuntime.rom`, for the random oracle model,
are defined in `VCVio/OracleComp/SimSemantics/StateT/BundledSemantics.lean` and
`VCVio/OracleComp/QueryTracking/RandomOracle/Simulation.lean`.

## Main definitions

* `ProbCompLift m`: a monad morphism that runs `ProbComp` computations inside `m`.
* `ProbCompRuntime m`: a measure semantics of `m` together with a `ProbCompLift m`, such that the
  semantics commutes with measurable maps.
* `ProbCompRuntime.evalDist`: the subprobability measure on the successful outputs of a
  computation in `m`.
* `ProbCompRuntime.prFail`: the probability of failure, the mass missing from `evalDist`.
* `ProbCompRuntime.liftProbComp`: the lift of `ProbComp` computations into `m`.
* `ProbCompRuntime.probComp`: the runtime of `ProbComp` itself, with the usual distribution `𝒟[·]`
  and the identity lift.

## Main statements

* `ProbCompRuntime.evalDist_map`: mapping a measurable function over a computation pushes its
  output measure forward.
* `ProbCompRuntime.evalDist_bind_pure`: the same for `mx >>= fun x => pure (f x)`.

## Implementation notes

The runtime is an argument of an experiment, not part of a scheme. Executable scheme data then
stays computable: it does not carry the noncomputable measure semantics.
-/

@[expose] public section

open MeasureTheory

universe v w

/-- A way to run plain probabilistic computations inside the monad `m`, that is, to sample fresh
public randomness inside `m`. It is a monad morphism `ProbComp →ᵐ m`: it commutes with `pure`
and `bind`. -/
structure ProbCompLift (m : Type → Type v) [Monad m] where
  /-- Inject a plain `ProbComp` computation into `m`. -/
  liftProbComp : ProbComp →ᵐ m

namespace ProbCompLift

/-- Build a bundled `ProbCompLift` from an existing lawful `MonadLiftT ProbComp m` instance. -/
def ofMonadLift (m : Type → Type v) [Monad m]
    [MonadLiftT ProbComp m] [LawfulMonadLiftT ProbComp m] : ProbCompLift m where
  liftProbComp := MonadHom.ofLift ProbComp m

/-- The identity lift on `ProbComp` itself. -/
def id : ProbCompLift ProbComp where
  liftProbComp := MonadHom.id ProbComp

end ProbCompLift

/-- A runtime for security experiments in the monad `m`. It fixes two things:

1. `toSemanticsVia`: the measure on the successful outputs of each computation in `m`. For
   `m = OracleComp spec` this fixes how the oracles of `spec` answer.
2. `toProbCompLift`: how a `ProbComp` sampler runs inside `m`.

The measure must commute with measurable maps (`evalDist_map_eq`). An experiment takes the runtime
as an argument, samples with `ProbCompRuntime.liftProbComp` and states its advantage with
`ProbCompRuntime.evalDist`. The runtime is kept apart from the definitions of schemes so that
executable scheme data does not become noncomputable by carrying measure semantics. -/
structure ProbCompRuntime (m : Type → Type v) [Monad m] where
  /-- The measure semantics of `m`: a subprobability measure on the successful outputs of each
  computation. -/
  toSemanticsVia : SemanticsVia.{0, v, w} m
  /-- How a `ProbComp` sampler runs inside `m`. -/
  toProbCompLift : ProbCompLift m
  /-- Observing a measurable map agrees with pushing the output measure forward. -/
  evalDist_map_eq : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β), Measurable f → ∀ mx : m α,
      toSemanticsVia.evalDist (f <$> mx) =
        (toSemanticsVia.evalDist mx).map f

namespace ProbCompRuntime

variable {m : Type → Type v} [Monad m] {α : Type}

/-- The measure on the successful outputs of `mx` under the runtime's semantics. Its total mass
is at most one, and the missing mass is `ProbCompRuntime.prFail`. -/
noncomputable def evalDist (runtime : ProbCompRuntime m) [MeasurableSpace α]
    (mx : m α) : Measure α :=
  runtime.toSemanticsVia.evalDist mx

/-- The probability that `mx` fails under the runtime's semantics: the mass missing from
`ProbCompRuntime.evalDist`. -/
noncomputable def prFail (runtime : ProbCompRuntime m) [MeasurableSpace α]
    (mx : m α) : ENNReal :=
  runtime.toSemanticsVia.prFail mx

/-- The output measure of a runtime has total mass at most one. -/
@[simp]
lemma evalDist_apply_univ_le_one (runtime : ProbCompRuntime m) [MeasurableSpace α]
    (mx : m α) : runtime.evalDist mx Set.univ ≤ 1 :=
  runtime.toSemanticsVia.evalDist_apply_univ_le_one mx

/-- Every runtime observation is a subprobability measure. Registering the bundled mass bound as
an instance lets the ordinary measure API discharge finite-mass and `≤ 1` side conditions. -/
instance (runtime : ProbCompRuntime m) [MeasurableSpace α] (mx : m α) :
    IsSubprobabilityMeasure (runtime.evalDist mx) :=
  ⟨runtime.evalDist_apply_univ_le_one mx⟩

/-- Runtime observation commutes with measurable maps. -/
@[simp]
lemma evalDist_map (runtime : ProbCompRuntime m) {β : Type}
    [MeasurableSpace α] [MeasurableSpace β] (f : α → β) (hf : Measurable f) (mx : m α) :
    runtime.evalDist (f <$> mx) = (runtime.evalDist mx).map f :=
  runtime.evalDist_map_eq f hf mx

/-- Binding a pure measurable function pushes the runtime's output measure forward. -/
lemma evalDist_bind_pure (runtime : ProbCompRuntime m) {β : Type}
    [LawfulMonad m] [MeasurableSpace α] [MeasurableSpace β]
    (mx : m α) (f : α → β) (hf : Measurable f) :
    runtime.evalDist (mx >>= fun x => pure (f x)) = (runtime.evalDist mx).map f := by
  rw [show (mx >>= fun x => pure (f x)) = f <$> mx from
    (map_eq_bind_pure_comp _ f mx).symm]
  exact runtime.evalDist_map f hf mx

/-- Lift a plain `ProbComp` computation into the ambient monad using the runtime's public
randomness capability. -/
def liftProbComp (runtime : ProbCompRuntime m) : ProbComp →ᵐ m :=
  runtime.toProbCompLift.liftProbComp

/-- The runtime of `ProbComp` itself: its measure is the usual distribution `𝒟[mx]` of a
`ProbComp`, and its lift is the identity. -/
noncomputable def probComp : ProbCompRuntime ProbComp where
  toSemanticsVia := SemanticsVia.ofEvalDistSemantics ProbComp
  toProbCompLift := ProbCompLift.id
  evalDist_map_eq _f hf mx := _root_.evalDist_map mx hf

/-- The runtime `ProbCompRuntime.probComp` measures a `ProbComp` by its distribution `𝒟[mx]`. -/
@[simp]
lemma probComp_evalDist [MeasurableSpace α] (mx : ProbComp α) :
    probComp.evalDist mx = 𝒟[mx] := rfl

/-- The canonical `ProbComp` runtime's randomness capability is the identity lift. -/
lemma probComp_toProbCompLift : probComp.toProbCompLift = ProbCompLift.id := rfl

/-- The canonical `ProbComp` runtime lifts a `ProbComp` computation to itself. -/
@[simp]
lemma probComp_liftProbComp (mx : ProbComp α) : probComp.liftProbComp mx = mx := rfl

/-- The canonical `ProbComp` runtime assigns every computation a probability measure. -/
instance [MeasurableSpace α] (mx : ProbComp α) :
    MeasureTheory.IsProbabilityMeasure (probComp.evalDist mx) := by
  rw [probComp_evalDist]
  infer_instance

/-- The case `ProbCompRuntime.probComp` of `ProbCompRuntime.evalDist_bind_pure`: binding a pure
measurable function `f` after `mx` pushes the output measure of `mx` forward along `f`. -/
lemma probComp_evalDist_bind_pure {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : Measurable f) (mx : ProbComp α) :
    probComp.evalDist (mx >>= fun x => pure (f x)) = (probComp.evalDist mx).map f := by
  exact probComp.evalDist_bind_pure mx f hf

end ProbCompRuntime
