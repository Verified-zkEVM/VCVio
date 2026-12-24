/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.QueryTracking.CachingOracle

/-!
# `pvcgen` on runs of stateful oracles

Two behaviours of `pvcgen` on a program run under a handler with state.

The `compute` route first rewrites a whole run into the program it runs, with the equations of
`VCVio.ProgramLogic.Unary.HandlerRuns`: an expectation of the output of a logged run is an
expectation of the program, and a lazy random-oracle run from any cache is a table sampled up
front. The examples in the first section fail when either equation leaves the route's `runs` pass.

When no route closes a goal whose evaluation looks up a cache at a query other than the one stored
there, `pvcgen` splits on whether the two queries are equal and tries the routes on each case. The
examples in the second section fail without the split, or when its equal case cannot substitute a
query that is not a variable.

The split goes two levels deep. A program with three distinct queries before a repeated one also
closes, but takes about twice the default heartbeats, so no example here makes one.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal

namespace VCVioTest.ProgramLogic.HandlerRuns

/-! ## Whole runs -/

/-- Logging leaves every expectation of the output unchanged. -/
example {ι : Type} {spec : OracleSpec ι} [spec.AnswerMeasure] {α : Type}
    (oa : OracleComp spec α) (f : α → ℝ≥0∞) :
    wp (simulateQ spec.loggingOracle oa).run (fun z => f z.1) = wp oa f := by
  pvcgen

/-- A lazy random oracle started from a cache `c` answers as `c` where `c` has an answer and as a
uniform table elsewhere. -/
example {D R : Type} [DecidableEq D] [Finite D] [SampleableType R] [SampleableType (D → R)]
    {α : Type} (oa : OracleComp (D →ₒ R) α) (c : (D →ₒ R).QueryCache) (p : α → Prop) :
    Pr{let x ← (simulateQ randomOracle oa).run' c}[p x] =
      Pr{let g ← $ᵗ (D → R)}[p (evalWithAnswerFn (QueryImpl.ofFn (tableExtending c g)) oa)] := by
  pvcgen

/-! ## Splitting on two queries -/

/-- The caching oracle answers a repeated query from its cache, whatever is asked in between. -/
example {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} [spec.AnswerMeasure] (t t' : ι) :
    Pr{let z ← (simulateQ spec.cachingOracle
      (do let u ← query (spec := spec) t; let _ ← query (spec := spec) t'
          let w ← query (spec := spec) t; pure (u, w))).run' ∅}[z.1 = z.2] = 1 := by
  pvcgen

/-- Queries at pairs, neither of which is a variable. -/
example {D R : Type} [DecidableEq D] [SampleableType R] (m m' : D) (r r' : ℕ) :
    Pr{let z ← (simulateQ (D × ℕ →ₒ R).randomOracle
      (do let u ← query (spec := D × ℕ →ₒ R) (m, r); let _ ← query (spec := D × ℕ →ₒ R) (m', r')
          let w ← query (spec := D × ℕ →ₒ R) (m, r); pure (u, w))).run' ∅}[z.1 = z.2] = 1 := by
  pvcgen

end VCVioTest.ProgramLogic.HandlerRuns
