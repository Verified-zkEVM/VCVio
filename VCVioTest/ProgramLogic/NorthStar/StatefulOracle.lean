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
| Stateful oracle | 2 | 0 | 5 |

`pvcgen` does not step a run `(simulateQ impl oa).run s` of a stateful handler: the event lowers
to `wp` of a `StateT` or `WriterT` program applied to its initial state (the transformer gap of
`NorthStar/Structure.lean`). Its finishing `simp` closes the cases whose unfolding is closed
arithmetic, and nothing else. Missing: `@[spec]` rules for `simulateQ` under the standard handlers
(`randomOracle`, `cachingOracle`, `loggingOracle`) stated as triples on the run, with the cache
lookup as a precondition; the library equations about whole runs
(`loggingOracle.fst_map_run_simulateQ`,
`evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable`) as rewrite or relational steps; and
a goal form for query bounds, which no program-logic tactic takes.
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

/- gap(pvcgen, 2026-12-02): with a query at `d'` in between, the finishing `simp` needs the case
split on `d' = d` that decides the second cache lookup. Missing: the random-oracle step rules of the
module docstring, which split on the cache lookup. -/
example {D R : Type} [DecidableEq D] [SampleableType R] (d d' : D) :
    Pr{let z ← (simulateQ (D →ₒ R).randomOracle
      (do let u ← query (spec := D →ₒ R) d; let _ ← query (spec := D →ₒ R) d'
          let w ← query (spec := D →ₒ R) d; pure (u, w))).run' ∅}[z.1 = z.2] = 1 := by
  fail_if_success (pvcgen; done)
  rcases eq_or_ne d' d with rfl | h
  · simp [StateT.run'_eq, StateT.run_bind, QueryCache.cacheQuery]
  · simp [StateT.run'_eq, StateT.run_bind, QueryCache.cacheQuery, Function.update_of_ne h,
      Function.update_of_ne h.symm]

/- gap(pvcgen, 2026-12-02): a query at an input the cache already holds returns the cached answer;
the finish does not use the hypothesis `hc` about the cache. -/
example {D R : Type} [DecidableEq D] [SampleableType R] (d : D) (u : R)
    (c : (D →ₒ R).QueryCache) (hc : c d = some u) :
    Pr{let v ← (simulateQ (D →ₒ R).randomOracle (query (spec := D →ₒ R) d)).run' c}[v = u] =
      1 := by
  fail_if_success (pvcgen; done)
  simp [StateT.run'_eq, hc]

/-! ## Logging and caching -/

/- gap(pvcgen, 2026-12-02): logging leaves every event of the output unchanged. `pvcgen` stops at
`wp (simulateQ loggingOracle oa).run (fun z => 𝟙⟦p z.1⟧) = wp oa (fun x => 𝟙⟦p x⟧)`. Missing:
`loggingOracle.fst_map_run_simulateQ` as a step. -/
example {ι : Type} {spec : OracleSpec ι} [spec.AnswerMeasure] {α : Type}
    (oa : OracleComp spec α) (p : α → Prop) :
    Pr{let z ← (simulateQ spec.loggingOracle oa).run}[p z.1] = Pr{let x ← oa}[p x] := by
  fail_if_success (pvcgen; done)
  conv_rhs => rw [← loggingOracle.fst_map_run_simulateQ oa]
  simp only [Functor.map_map]

/-- Caching a single query from the empty cache leaves its distribution unchanged. -/
example {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} [spec.AnswerMeasure] (t : ι)
    (p : spec.Range t → Prop) :
    Pr{let u ← (simulateQ spec.cachingOracle (query t : OracleComp spec _)).run' ∅}[p u] =
      Pr{let u ← (query t : OracleComp spec _)}[p u] := by
  pvcgen

/-! ## Lazy and eager sampling

A lazily sampled random oracle and a table sampled up front give every event of the output the
same probability. gap(pvcgen, 2026-12-02): `pvcgen` stops at the lowered `wp` of the lazy run on
the left and the integral form on the right. Missing: the library equation
`evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable` as a step. -/

example {D R : Type} [DecidableEq D] [Finite D] [SampleableType R] [SampleableType (D → R)]
    {α : Type} (oa : OracleComp (D →ₒ R) α) (p : α → Prop) :
    Pr{let x ← (simulateQ randomOracle oa).run' ∅}[p x] =
      Pr{let g ← $ᵗ (D → R)}[p (evalWithAnswerFn (QueryImpl.ofFn g) oa)] := by
  fail_if_success (pvcgen; done)
  let : MeasurableSpace α := ⊤
  simpa only [bind_pure_comp, Functor.map_map] using (EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable oa)).prEvent_eq p

/-! ## A query bound through a handler

gap(pvcgen, 2026-12-02): a computation making at most `n` queries still makes at most `n` under
the caching oracle. `pvcgen` leaves an `IsTotalQueryBound` goal unchanged. Missing: query bounds
as a goal form of the program logic, with the handler lemmas
(`cachingOracle.isTotalQueryBound_run_simulateQ`) as its rules. -/

example {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} {α : Type} (oa : OracleComp spec α)
    (n : ℕ) (h : IsTotalQueryBound oa n) (cache : spec.QueryCache) :
    IsTotalQueryBound ((simulateQ spec.cachingOracle oa).run cache) n := by
  fail_if_success (pvcgen; done)
  exact cachingOracle.isTotalQueryBound_run_simulateQ h cache

end VCVioTest.ProgramLogic.NorthStar.StatefulOracle
