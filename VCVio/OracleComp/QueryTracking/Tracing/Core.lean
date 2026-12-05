/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.QueryTracking.Structures
public import VCVio.OracleComp.SimSemantics.QueryImpl.Constructions.Core
public import VCVio.OracleComp.SimSemantics.WriterT.Core
public import PolyFun.Control.Trace
public import ToMathlib.Control.WriterT

/-!
# Trace instrumentation for query handlers

This file defines four handler transformers that add a writer trace to a handler
`so : QueryImpl spec m`. The new handler answers each query `t` exactly as `so` does and also
records a value `traceFn t` (before the query) or `traceFn t u` (after `so` returns the answer
`u`) in a `WriterT ω m` layer. Run the instrumented computation with
`(simulateQ (so.withTraceBefore traceFn) oa).run : m (α × ω)` to get the result together with
the trace accumulated over all queries in execution order.

The four transformers differ along two axes:

* when the trace is recorded: before the query, from the query alone (`withTraceBefore`,
  `withTraceAppendBefore`), or after the query, from the query and its answer (`withTrace`,
  `withTraceAppend`);
* how traces combine: by `*` in a `Monoid ω` (`withTraceBefore`, `withTrace`), or by `++`
  starting from `∅` (`withTraceAppendBefore`, `withTraceAppend`). The append forms serve
  writers such as `QueryLog spec`, which is a `List`.

Several handlers in `QueryTracking/` are these transformers with a fixed trace function:

* `QueryImpl.withCost` (in `CountingOracle/Core.lean`) is `withTraceBefore`
  (`QueryImpl.withCost_eq_withTraceBefore`). The handlers built from `withCost` are therefore
  instances too: `QueryImpl.withCounting` and the oracles `costOracle` and
  `OracleSpec.countingOracle` (in `CountingOracle/Core.lean`), `QueryImpl.withAddCost` and
  `QueryImpl.withUnitCost` (in `WriterCost.lean`), and `addCostOracle` (in `CostModel.lean`).
* `QueryImpl.withLogging` (in `LoggingOracle/Core.lean`) is `withTraceAppend` with the trace
  `fun t u => [⟨t, u⟩]` (`QueryImpl.withLogging_eq_withTraceAppend`). Through it,
  `OracleSpec.loggingOracle` and `OracleComp.withQueryLog` are also instances.
* `withTrace` and `withTraceAppendBefore` have no named specialisation in this directory.

Handlers whose behaviour depends on stored state are not instances of these transformers:
`QueryImpl.withCaching`, `QueryImpl.withPregen`, and `QueryImpl.withCachingTraceAppend` in
`CachingLoggingOracle.lean`. The last one keeps its trace in `StateT`, next to the cache.
`QueryImpl.appendInputLog` is not an instance either: it records query inputs in `StateT`
through `QueryImpl.preInsert`.

## Main definitions

* `QueryImpl.withTraceBefore`: records `traceFn t` in a monoid writer before answering `t`.
* `QueryImpl.withTrace`: records `traceFn t u` in a monoid writer after `so` returns `u`.
* `QueryImpl.withTraceAppendBefore`: `withTraceBefore` for a writer combined by `++`.
* `QueryImpl.withTraceAppend`: `withTrace` for a writer combined by `++`.

## Main statements

* `QueryImpl.fst_map_run_withTraceBefore`, `QueryImpl.fst_map_run_withTrace`,
  `QueryImpl.fst_map_run_withTraceAppendBefore`, `QueryImpl.fst_map_run_withTraceAppend`:
  discarding the trace gives back `simulateQ so oa`. The trace leaves the computation in `m`
  unchanged.
* `QueryImpl.run_simulateQ_withTraceBefore_const_one`,
  `QueryImpl.run_simulateQ_withTrace_const_one`: a trace that is constantly `1` pairs each result
  with `1`.
* `QueryImpl.support_fst_run_withTraceBefore` and its three analogues: the possible results
  are those of `simulateQ so oa`.

Query bounds transfer through these transformers in both directions
(`OracleComp.isTotalQueryBound_run_simulateQ_withTraceBefore_iff` and its analogues in
`QueryBound/Simulation.lean`).

## Implementation notes

* Each transformer is PolyFun's handler transformer of the same name (for example
  `PFunctor.Handler.withTraceBefore`) transported through `QueryImpl.toHandler` and
  `QueryImpl.ofHandler`. The `_apply` lemmas unfold one query; `HandlerSimp.lean` adds them to
  the `handler_simp` simp set.
* Failure in the base monad: with a writer over a failing monad such as `Option`, a failure
  can discard the whole trace. In `withTrace` and `withTraceAppend`, a handler failure also
  skips the trace step for that query, because there is no answer to trace.
* The projection lemmas for the append forms need `LawfulAppend ω`, which makes `∅` and `++`
  a monoid structure.
* The writer `ω` lives in the response universe `u`, as `WriterT ω m` requires.
-/

public section

open OracleSpec OracleComp

universe uι u v w

variable {ι : Type uι} {spec : OracleSpec ι} {α β γ : Type u}

namespace QueryImpl

variable {m : Type u → Type v} [Monad m]

/-! ### `withTraceBefore`: response-independent trace, recorded before handler -/

section withTraceBefore

variable {ω : Type u} [Monoid ω]

/-- The handler that answers each query `t` like `so` and first records `traceFn t` in a
`WriterT ω m` layer, combining records by `*` in the monoid `ω`. The record depends only on the
query. Run it as `(simulateQ (so.withTraceBefore traceFn) oa).run`, which returns the result
with the product of all records in execution order. `QueryImpl.withCost` is this transformer,
and through it query counting and additive cost. Failure in the base monad can discard the
entire writer result. -/
@[expose] def withTraceBefore (so : QueryImpl spec m) (traceFn : spec.Domain → ω) :
    QueryImpl spec (WriterT ω m) :=
  ofHandler (so.toHandler.withTraceBefore traceFn)

@[simp, grind =]
lemma withTraceBefore_apply (so : QueryImpl spec m) (traceFn : spec.Domain → ω) (t : spec.Domain) :
    so.withTraceBefore traceFn t = (do tell (traceFn t); so t) := by
  exact PFunctor.Handler.withTraceBefore_apply so.toHandler traceFn t

/-- Discarding the trace of `so.withTraceBefore traceFn` gives back the simulation with `so`. -/
lemma fst_map_run_withTraceBefore [LawfulMonad m]
    (so : QueryImpl spec m) (traceFn : spec.Domain → ω) (mx : OracleComp spec α) :
    Prod.fst <$> (simulateQ (so.withTraceBefore traceFn) mx).run = simulateQ so mx := by
  have h : so.withTraceBefore traceFn =
      so.preInsert (fun t => tell (traceFn t)) :=
    congrArg ofHandler (PFunctor.Handler.withTraceBefore_eq_preInsert so.toHandler traceFn)
  rw [h]
  exact proj_simulateQ_preInsert so (fun t => tell (traceFn t))
    (proj := fun {γ} (x : WriterT ω m γ) => Prod.fst <$> x.run)
    WriterT.fst_map_run_pure WriterT.fst_map_run_bind
    (fun t => by simp) mx

/-- When every query traces to the monoid identity `1`, `withTraceBefore` is a
no-op up to pairing with `1`. -/
@[simp]
lemma run_simulateQ_withTraceBefore_const_one [LawfulMonad m]
    (so : QueryImpl spec m) (mx : OracleComp spec α) :
    (simulateQ (so.withTraceBefore (fun _ => (1 : ω))) mx).run =
      (·, 1) <$> simulateQ so mx := by
  induction mx using OracleComp.inductionOn <;> simp [*]

lemma support_fst_run_withTraceBefore [LawfulMonad m] [MonadAttach m]
    (so : QueryImpl spec m) (traceFn : spec.Domain → ω) (mx : OracleComp spec α) :
    support (Prod.fst <$> (simulateQ (so.withTraceBefore traceFn) mx).run) =
      support (simulateQ so mx) := by
  rw [fst_map_run_withTraceBefore]

end withTraceBefore

/-! ### `withTrace`: response-dependent trace, recorded after handler -/

section withTrace

variable {ω : Type u} [Monoid ω]

/-- The handler that answers each query `t` like `so` and, after `so` returns the answer `u`,
records `traceFn t u` in a `WriterT ω m` layer, combining records by `*` in the monoid `ω`.
Use it when the record depends on the answer. Run it as
`(simulateQ (so.withTrace traceFn) oa).run`. A handler failure skips the record, because there
is no answer to trace. -/
@[expose] def withTrace (so : QueryImpl spec m)
    (traceFn : (t : spec.Domain) → spec.Range t → ω) :
    QueryImpl spec (WriterT ω m) :=
  ofHandler (so.toHandler.withTrace traceFn)

@[simp, grind =]
lemma withTrace_apply (so : QueryImpl spec m) (traceFn : (t : spec.Domain) → spec.Range t → ω)
    (t : spec.Domain) :
    so.withTrace traceFn t = (do let u ← so t; tell (traceFn t u); return u) := by
  exact PFunctor.Handler.withTrace_apply so.toHandler traceFn t

/-- Discarding the trace of `so.withTrace traceFn` gives back the simulation with `so`. -/
lemma fst_map_run_withTrace [LawfulMonad m]
    (so : QueryImpl spec m) (traceFn : (t : spec.Domain) → spec.Range t → ω)
    (mx : OracleComp spec α) :
    Prod.fst <$> (simulateQ (so.withTrace traceFn) mx).run = simulateQ so mx := by
  have h : so.withTrace traceFn =
      so.postInsert (fun t u => tell (traceFn t u)) :=
    congrArg ofHandler (PFunctor.Handler.withTrace_eq_postInsert so.toHandler traceFn)
  rw [h]
  exact proj_simulateQ_postInsert so (fun t u => tell (traceFn t u))
    (proj := fun {γ} (x : WriterT ω m γ) => Prod.fst <$> x.run)
    WriterT.fst_map_run_pure WriterT.fst_map_run_bind
    (fun t => by simp) mx

/-- When every query/response pair traces to the monoid identity `1`,
`withTrace` is a no-op up to pairing with `1`. -/
@[simp]
lemma run_simulateQ_withTrace_const_one [LawfulMonad m]
    (so : QueryImpl spec m) (mx : OracleComp spec α) :
    (simulateQ (so.withTrace (fun _ _ => (1 : ω))) mx).run =
      (·, 1) <$> simulateQ so mx := by
  induction mx using OracleComp.inductionOn <;> simp [*]

lemma support_fst_run_withTrace [LawfulMonad m] [MonadAttach m]
    (so : QueryImpl spec m) (traceFn : (t : spec.Domain) → spec.Range t → ω)
    (mx : OracleComp spec α) :
    support (Prod.fst <$> (simulateQ (so.withTrace traceFn) mx).run) =
      support (simulateQ so mx) := by
  rw [fst_map_run_withTrace]

end withTrace

/-! ### `withTraceAppendBefore`: response-independent trace, recorded before
handler, accumulating via `∅` / `++` -/

section withTraceAppendBefore

variable {ω : Type u} [EmptyCollection ω] [Append ω]

/-- The handler that answers each query `t` like `so` and first records `traceFn t` in a
`WriterT ω m` layer whose records combine by `++` starting from `∅` (the
`[EmptyCollection ω] [Append ω]` monad instance of `WriterT`). This is `withTraceBefore` for
list-like writers. The record depends only on the query. Failure in the base monad can discard
the entire writer result. -/
@[expose] def withTraceAppendBefore (so : QueryImpl spec m) (traceFn : spec.Domain → ω) :
    QueryImpl spec (WriterT ω m) :=
  ofHandler (so.toHandler.withTraceAppendBefore traceFn)

@[simp, grind =]
lemma withTraceAppendBefore_apply (so : QueryImpl spec m) (traceFn : spec.Domain → ω)
    (t : spec.Domain) :
    so.withTraceAppendBefore traceFn t = (do tell (traceFn t); so t) := by
  exact PFunctor.Handler.withTraceAppendBefore_apply so.toHandler traceFn t

/-- Discarding the trace of `so.withTraceAppendBefore traceFn` gives back the simulation with
`so`. -/
lemma fst_map_run_withTraceAppendBefore [LawfulMonad m] [LawfulAppend ω]
    (so : QueryImpl spec m) (traceFn : spec.Domain → ω) (mx : OracleComp spec α) :
    Prod.fst <$> (simulateQ (so.withTraceAppendBefore traceFn) mx).run = simulateQ so mx := by
  have h : so.withTraceAppendBefore traceFn =
      so.preInsert (fun t => tell (traceFn t)) :=
    congrArg ofHandler (PFunctor.Handler.withTraceAppendBefore_eq_preInsert so.toHandler traceFn)
  rw [h]
  exact proj_simulateQ_preInsert so (fun t => tell (traceFn t))
    (proj := fun {γ} (x : WriterT ω m γ) => Prod.fst <$> x.run)
    WriterT.fst_map_run_pure' WriterT.fst_map_run_bind'
    (fun t => by simp [seqRight_eq_bind]) mx
lemma support_fst_run_withTraceAppendBefore [LawfulMonad m] [LawfulAppend ω] [MonadAttach m]
    (so : QueryImpl spec m) (traceFn : spec.Domain → ω) (mx : OracleComp spec α) :
    support (Prod.fst <$> (simulateQ (so.withTraceAppendBefore traceFn) mx).run) =
      support (simulateQ so mx) := by
  rw [fst_map_run_withTraceAppendBefore]

end withTraceAppendBefore

/-! ### `withTraceAppend`: response-dependent trace, recorded after handler,
accumulating via `∅` / `++` -/

section withTraceAppend

variable {ω : Type u} [EmptyCollection ω] [Append ω]

/-- The handler that answers each query `t` like `so` and, after `so` returns the answer `u`,
records `traceFn t u` in a `WriterT ω m` layer whose records combine by `++` starting from `∅`
(the `[EmptyCollection ω] [Append ω]` monad instance of `WriterT`). This is `withTrace` for
list-like writers. `QueryImpl.withLogging` is this transformer with the trace
`fun t u => [⟨t, u⟩]`. A handler failure skips the record, because there is no answer to
trace. -/
@[expose] def withTraceAppend (so : QueryImpl spec m)
    (traceFn : (t : spec.Domain) → spec.Range t → ω) :
    QueryImpl spec (WriterT ω m) :=
  ofHandler (so.toHandler.withTraceAppend traceFn)

@[simp, grind =]
lemma withTraceAppend_apply (so : QueryImpl spec m) (traceFn : (t : spec.Domain) → spec.Range t → ω)
    (t : spec.Domain) :
    so.withTraceAppend traceFn t = (do let u ← so t; tell (traceFn t u); return u) := by
  exact PFunctor.Handler.withTraceAppend_apply so.toHandler traceFn t

/-- Discarding the trace of `so.withTraceAppend traceFn` gives back the simulation with `so`. -/
lemma fst_map_run_withTraceAppend [LawfulMonad m] [LawfulAppend ω]
    (so : QueryImpl spec m) (traceFn : (t : spec.Domain) → spec.Range t → ω)
    (mx : OracleComp spec α) :
    Prod.fst <$> (simulateQ (so.withTraceAppend traceFn) mx).run = simulateQ so mx := by
  have h : so.withTraceAppend traceFn =
      so.postInsert (fun t u => tell (traceFn t u)) :=
    congrArg ofHandler (PFunctor.Handler.withTraceAppend_eq_postInsert so.toHandler traceFn)
  rw [h]
  exact proj_simulateQ_postInsert so (fun t u => tell (traceFn t u))
    (proj := fun {γ} (x : WriterT ω m γ) => Prod.fst <$> x.run)
    WriterT.fst_map_run_pure' WriterT.fst_map_run_bind'
    (fun t => by simp) mx
lemma support_fst_run_withTraceAppend [LawfulMonad m] [LawfulAppend ω] [MonadAttach m]
    (so : QueryImpl spec m) (traceFn : (t : spec.Domain) → spec.Range t → ω)
    (mx : OracleComp spec α) :
    support (Prod.fst <$> (simulateQ (so.withTraceAppend traceFn) mx).run) =
      support (simulateQ so mx) := by
  rw [fst_map_run_withTraceAppend]

end withTraceAppend

end QueryImpl
