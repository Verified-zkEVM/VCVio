/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import PolyFun.PFunctor.Handler.Normalization
public import VCVio.OracleComp.QueryTracking.CachingLoggingOracle
public import VCVio.OracleComp.QueryTracking.CountingOracle.Core
public import VCVio.OracleComp.QueryTracking.SeededOracle
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Handler Normalization for Query Handlers

This file fills the simp set `handler_simp` (declared in `VCVio/Prelude/Core.lean`) with the
equations that unfold one step of a VCVio handler. It extends PolyFun's `handler_nf` set, which
unfolds `PFunctor.FreeM.liftM`, stateful PolyFun handlers and the `StateT` and `WriterT` run
operations. The added equations are:

* `simulateQ` of `pure`, of a bind and of a query;
* the two summands of a sum of query handlers;
* the one-query equations of the handler transformers for traces, caching, logging,
  costs, counting, seeds, bad flags and extended state, and of the oracles
  `OracleSpec.cachingOracle`, `OracleSpec.seededOracle` and `OracleSpec.cachingLoggingOracle`;
* the `WriterT` run equations for bind, lift and `pure` from `ToMathlib/Control/WriterT.lean`;
* `StateT.run_ite` and `StateT.run_get_bind`, for a handler that reads its state and then
  branches on it.

Call it as `simp only [handler_nf, handler_simp]`, or with the tactic `handler_step` (in
`VCVio/ProgramLogic/Tactics/Handler.lean`), which runs that call. It exposes the next step of a
handler as a plain computation. The proof then continues with `pvcgen`, `vcstep`, `rvcstep` or
ordinary support reasoning.
-/

@[expose] public section

attribute [handler_simp]
  simulateQ_pure
  simulateQ_bind
  simulateQ_query
  simulateQ_spec_query
  simulateQ_query_bind
  OracleQuery.input_query
  OracleQuery.cont_query
  QueryImpl.add_apply_inl
  QueryImpl.add_apply_inr
  QueryImpl.withTraceBefore_apply
  QueryImpl.withTrace_apply
  QueryImpl.withTraceAppendBefore_apply
  QueryImpl.withTraceAppend_apply
  QueryImpl.withCaching_apply
  QueryImpl.withLogging_apply
  QueryImpl.appendInputLog_apply
  QueryImpl.withCost_apply
  QueryImpl.withCounting_apply
  QueryImpl.withPregen_apply
  QueryImpl.withCachingTraceAppend_apply
  QueryImpl.withCachingLogging_apply
  QueryImpl.extendState_apply
  QueryImpl.withBadFlag_apply_run
  QueryImpl.withBadUpdate_apply_run
  QueryImpl.withBadEntry_apply_run
  cachingOracle.apply_eq
  seededOracle.apply_eq
  cachingLoggingOracle.apply_eq
  WriterT.run_bind'
  WriterT.run_monadLift
  WriterT.run_monadLift'
  WriterT.run_pure'
  StateT.run_ite

-- A pre-rule, so that it applies before `StateT.run_bind` splits the read off.
attribute [handler_simp↓] StateT.run_get_bind
