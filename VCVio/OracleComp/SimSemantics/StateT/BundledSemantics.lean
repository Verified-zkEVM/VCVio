/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import VCVio.OracleComp.ProbCompLift
public import VCVio.OracleComp.Coercions.Add.Basic
public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import PolyFun.Control.Monad.Measure.SemanticsVia
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Measure.GiryMonad
public import ToMathlib.Control.StateT

/-!
# Measure semantics for computations with a stateful oracle

This file gives a measure semantics to computations in `OracleComp (unifSpec + hashSpec)` whose
`unifSpec` queries are public randomness and whose `hashSpec` queries are answered by a stateful
handler `hashImpl : QueryImpl hashSpec (StateT σ ProbComp)`, for example a hash oracle whose state
is a cache. The semantics does three things:

1. it simulates the computation in `StateT σ ProbComp`, answering `unifSpec` queries by uniform
   sampling and `hashSpec` queries with `hashImpl`;
2. it runs the result from a fixed initial state `s` and discards the final state;
3. it takes the output measure `𝒟[·]` of the resulting `ProbComp`.

`ProbCompRuntime.withStateOracle` bundles this semantics with the lift of plain `ProbComp`
sampling into the `unifSpec` summand. It is the runtime of an experiment in which some oracles
keep hidden state.

## Main definitions

* `SemanticsVia.withStateOracle hashImpl s`: the measure semantics described above.
* `ProbCompRuntime.withStateOracle hashImpl s`: the same semantics together with the lift of
  `ProbComp` computations.

## Main statements

* `SemanticsVia.withStateOracle_evalDist`, `ProbCompRuntime.withStateOracle_evalDist`: the
  measure of `mx` is the output measure of the simulated run of `mx` from `s`, with the final
  state discarded.
* `SemanticsVia.withStateOracle_evalDist_map`: mapping a measurable function over a computation
  maps its measure.
-/

@[expose] public section

open OracleComp OracleSpec

namespace SemanticsVia

/-- Measure semantics for computations with public randomness (`unifSpec`) and a stateful oracle
`hashImpl` for `hashSpec`. A computation is simulated in `StateT σ ProbComp`, with `unifSpec`
queries answered by uniform sampling and `hashSpec` queries by `hashImpl`. Its measure is the
output measure of that simulation run from `s` with the final state discarded. -/
noncomputable def withStateOracle
    {ι : Type} {hashSpec : OracleSpec ι} {σ : Type}
    (hashImpl : QueryImpl hashSpec (StateT σ ProbComp)) (s : σ) :
    SemanticsVia (OracleComp (unifSpec + hashSpec)) where
  Sem := StateT σ ProbComp
  instMonadSem := inferInstance
  interpret := simulateQ'
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + hashImpl)
  observe := fun mx => 𝒟[StateT.run' mx s]
  observe_apply_univ_le_one := fun mx =>
    _root_.evalDist_apply_univ_le_one (StateT.run' mx s)

/-- The state-oracle measure semantics exposes the measure of the simulated run from its initial
state. -/
lemma withStateOracle_evalDist
    {ι : Type} {hashSpec : OracleSpec ι} {σ α : Type}
    (hashImpl : QueryImpl hashSpec (StateT σ ProbComp)) (s : σ)
    [MeasurableSpace α] (mx : OracleComp (unifSpec + hashSpec) α) :
    (SemanticsVia.withStateOracle hashImpl s).evalDist mx =
      𝒟[StateT.run' (simulateQ'
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + hashImpl) mx) s] :=
  rfl

/-- Mapping a measurable function over a state-oracle computation maps its visible measure. -/
@[simp]
lemma withStateOracle_evalDist_map
    {ι : Type} {hashSpec : OracleSpec ι} {σ α β : Type}
    (hashImpl : QueryImpl hashSpec (StateT σ ProbComp)) (s : σ)
    [MeasurableSpace α] [MeasurableSpace β] (f : α → β) (hf : Measurable f)
    (mx : OracleComp (unifSpec + hashSpec) α) :
    (SemanticsVia.withStateOracle hashImpl s).evalDist (f <$> mx) =
      ((SemanticsVia.withStateOracle hashImpl s).evalDist mx).map f := by
  simp only [withStateOracle_evalDist, simulateQ_map,
    StateT.run'_map', evalDist_map _ hf]

/-- Binding a pure measurable function after a state-oracle computation maps its visible measure. -/
lemma withStateOracle_evalDist_bind_pure
    {ι : Type} {hashSpec : OracleSpec ι} {σ α β : Type}
    (hashImpl : QueryImpl hashSpec (StateT σ ProbComp)) (s : σ)
    [MeasurableSpace α] [MeasurableSpace β] (mx : OracleComp (unifSpec + hashSpec) α)
    (f : α → β) (hf : Measurable f) :
    (SemanticsVia.withStateOracle hashImpl s).evalDist (mx >>= fun x => pure (f x)) =
      ((SemanticsVia.withStateOracle hashImpl s).evalDist mx).map f := by
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    withStateOracle_evalDist_map hashImpl s f hf mx

end SemanticsVia

namespace ProbCompRuntime

/-- Runtime for an oracle world consisting of public randomness plus a hidden stateful oracle
implementation `hashImpl` started from `s`. Experiments are observed through
`SemanticsVia.withStateOracle`, and plain `ProbComp` sampling lifts into the uniform
summand. -/
noncomputable def withStateOracle
    {ι : Type} {hashSpec : OracleSpec ι} {σ : Type}
    (hashImpl : QueryImpl hashSpec (StateT σ ProbComp)) (s : σ) :
    ProbCompRuntime (OracleComp (unifSpec + hashSpec)) where
  toSemanticsVia := SemanticsVia.withStateOracle hashImpl s
  toProbCompLift := ProbCompLift.ofMonadLift _
  evalDist_map_eq f hf mx := SemanticsVia.withStateOracle_evalDist_map _ _ f hf mx

/-- The state-oracle runtime observes the measure of the simulated run from its initial
state. -/
lemma withStateOracle_evalDist
    {ι : Type} {hashSpec : OracleSpec ι} {σ α : Type}
    (hashImpl : QueryImpl hashSpec (StateT σ ProbComp)) (s : σ)
    [MeasurableSpace α] (mx : OracleComp (unifSpec + hashSpec) α) :
    (ProbCompRuntime.withStateOracle hashImpl s).evalDist mx =
      𝒟[(simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + hashImpl)
          mx).run' s] :=
  rfl

end ProbCompRuntime
