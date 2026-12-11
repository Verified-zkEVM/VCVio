/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import VCVio.OracleComp.QueryTracking.CachingOracle
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-!
# North star, tier 5: stateful oracles

Facts about oracles that keep state, which a paper states as properties of the oracle: a lazy
random oracle answers a repeated query consistently and has the distribution of an eagerly sampled
table, logging and caching leave the output distribution unchanged, and a query bound survives a
handler.

| | `pvcgen` alone | with a hint | gap |
|---|---|---|---|
| Stateful oracle | 6 | 0 | 1 |

A run `(simulateQ impl oa).run s` of a concrete program under a standard handler unfolds into
closed arithmetic, which `pvcgen` closes. When a cache lookup depends on whether two queries of
the program are equal, `pvcgen` splits on their equality. A fact about a handler for every program
goes through the library's equation for the whole run (`VCVio.ProgramLogic.Unary.HandlerRuns`): a
logged run is the program, and a lazy random oracle is a table sampled up front. The gap is a query
bound, which is not a goal form of `pvcgen`.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.NorthStar.StatefulOracle

/-! ## A lazy random oracle

Two queries at the same input get the same answer. -/

example {D R : Type} [DecidableEq D] [SampleableType R] (d : D) :
    Pr{let z ← (simulateQ (D →ₒ R).randomOracle
      (do let u ← query (spec := D →ₒ R) d; let v ← query (spec := D →ₒ R) d
          pure (u, v))).run' ∅}[z.1 = z.2] = 1 := by
  pvcgen

/-- With a query at `d'` in between, the second lookup at `d` depends on whether `d' = d`; `pvcgen`
splits on it. -/
example {D R : Type} [DecidableEq D] [SampleableType R] (d d' : D) :
    Pr{let z ← (simulateQ (D →ₒ R).randomOracle
      (do let u ← query (spec := D →ₒ R) d; let _ ← query (spec := D →ₒ R) d'
          let w ← query (spec := D →ₒ R) d; pure (u, w))).run' ∅}[z.1 = z.2] = 1 := by
  pvcgen

example {D R : Type} [DecidableEq D] [SampleableType R] (d : D) (u : R)
    (c : (D →ₒ R).QueryCache) (hc : c d = some u) :
    Pr{let v ← (simulateQ (D →ₒ R).randomOracle (query (spec := D →ₒ R) d)).run' c}[v = u] =
      1 := by
  pvcgen

/-! ## Logging and caching -/

/-- Logging leaves every event of the output unchanged. -/
example {ι : Type} {spec : OracleSpec ι} [spec.AnswerMeasure] {α : Type}
    (oa : OracleComp spec α) (p : α → Prop) :
    Pr{let z ← (simulateQ spec.loggingOracle oa).run}[p z.1] = Pr{let x ← oa}[p x] := by
  pvcgen

/-- Caching a single query from the empty cache leaves its distribution unchanged. -/
example {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} [spec.AnswerMeasure] (t : ι)
    (p : spec.Range t → Prop) :
    Pr{let u ← (simulateQ spec.cachingOracle (query t : OracleComp spec _)).run' ∅}[p u] =
      Pr{let u ← (query t : OracleComp spec _)}[p u] := by
  pvcgen

/-! ## Lazy and eager sampling

A lazily sampled random oracle and a table sampled up front give every event of the output the
same probability. -/

example {D R : Type} [DecidableEq D] [Finite D] [SampleableType R] [SampleableType (D → R)]
    {α : Type} (oa : OracleComp (D →ₒ R) α) (p : α → Prop) :
    Pr{let x ← (simulateQ randomOracle oa).run' ∅}[p x] =
      Pr{let g ← $ᵗ (D → R)}[p (evalWithAnswerFn (QueryImpl.ofFn g) oa)] := by
  pvcgen

/-! ## A query bound through a handler

gap(pvcgen, 2026-12-03): a computation making at most `n` queries still makes at most `n` under
the caching oracle. `pvcgen` leaves an `IsTotalQueryBound` goal unchanged, since a query bound is
not an expectation of the output. PolyFun reads such bounds as bounds on the charge fold, whose
upper reading is a core triple (`PFunctor.FreeM.isTotalRollBound_iff_wpFold_charge`), and bounds a
simulation through a handler without state (`PFunctor.FreeM.wpFold_charge_liftM_le`). Missing: the
bound for the run of a handler with state, whose charge at a call depends on the state (a cache
hit costs nothing), and the lowering of `IsTotalQueryBound` to the charge triple in `pvcgen`. -/

example {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} {α : Type} (oa : OracleComp spec α)
    (n : ℕ) (h : IsTotalQueryBound oa n) (cache : spec.QueryCache) :
    IsTotalQueryBound ((simulateQ spec.cachingOracle oa).run cache) n := by
  fail_if_success (pvcgen; done)
  exact cachingOracle.isTotalQueryBound_run_simulateQ h cache

end VCVioTest.ProgramLogic.NorthStar.StatefulOracle
