/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.EvalDist.EvalDistEq
public import VCVio.OracleComp.Coercions.Add.Basic
public import VCVio.OracleComp.QueryTracking.CachingOracle
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Measure

/-!
# The random oracle model and the self-caching semantics

A computation `oa : OracleComp hashSpec α` has two random-function semantics. The self-caching
semantics runs `oa` against `hashSpec.cachingOracle` and reads the result under uniform answer
measures (`UniformAnswerMeasure hashSpec`): a fresh query is a uniform draw, and a repeated query
returns the cached answer. The random oracle model lifts `oa` into `unifSpec + hashSpec` and runs it
under `hashSpec.romImpl`, which samples each fresh answer with `$ᵗ` and caches it in its state.

This file proves that the two semantics agree in distribution, from any initial cache. Results
proved in the self-caching semantics, such as the bounds for games written with
`OracleSpec.withCacheOverlay`, therefore also hold in the runtime `ProbCompRuntime.rom`.

## Main statements

* `OracleSpec.simulateQ_romImpl_liftComp_run_evalDistEq`: the lifted run under `romImpl` and the
  run under `cachingOracle` have the same joint law of output and final cache.
* `OracleSpec.simulateQ_romImpl_liftComp_run'_evalDistEq`: the lifted run under `romImpl` and
  `withCacheOverlay` have the same output law.
* `ProbCompRuntime.rom_evalDist_liftComp`: the runtime `ProbCompRuntime.rom` gives a lifted
  computation the law of its cache overlay.
-/

public section

open MeasureTheory OracleComp OracleSpec

namespace OracleSpec

variable {ι : Type} {hashSpec : OracleSpec ι} [DecidableEq ι]
  [∀ t : hashSpec.Domain, SampleableType (hashSpec.Range t)] [UniformAnswerMeasure hashSpec]

/-- From every cache, running a lifted computation under `hashSpec.romImpl` gives the same joint
law of output and final cache as running it under `hashSpec.cachingOracle` with uniform answers.
A cache hit returns the cached answer in both runs. On a miss `romImpl` draws the answer with `$ᵗ`,
and `cachingOracle` makes the query, whose answer is uniform. -/
theorem simulateQ_romImpl_liftComp_run_evalDistEq {α : Type} (oa : OracleComp hashSpec α)
    (cache : hashSpec.QueryCache) :
    (simulateQ hashSpec.romImpl (liftComp oa (unifSpec + hashSpec))).run cache =ᵈ
      (simulateQ hashSpec.cachingOracle oa).run cache := by
  let : MeasurableSpace (α × hashSpec.QueryCache) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure x => simp
  | query_bind t f ih =>
    let : MeasurableSpace (hashSpec.Range t) := ⊤
    simp only [liftComp_bind, liftComp_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, simulateQ_bind, simulateQ_query, StateT.run_bind]
    have hquery : simulateQ hashSpec.romImpl
        (liftM (hashSpec.query t) : OracleComp (unifSpec + hashSpec) (hashSpec.Range t)) =
          hashSpec.romImpl (.inr t) := by
      simp
    rw [hquery, romImpl_apply_inr]
    cases hc : cache t with
    | some u =>
      rw [randomOracle, QueryImpl.withCaching_run_some _ hc, cachingOracle,
        QueryImpl.withCaching_run_some _ hc, pure_bind, pure_bind]
      exact ih u cache
    | none =>
      rw [randomOracle, QueryImpl.withCaching_run_none _ hc, cachingOracle,
        QueryImpl.withCaching_run_none _ hc]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      exact evalDist_bind_eq_query_bind_of_uniform t _ SampleableType.evalDist_uniformSample _ _
        fun u => ih u _

/-- From every cache, running a lifted computation under `hashSpec.romImpl` and discarding the
final cache gives the output law of `hashSpec.withCacheOverlay`. -/
theorem simulateQ_romImpl_liftComp_run'_evalDistEq {α : Type} (oa : OracleComp hashSpec α)
    (cache : hashSpec.QueryCache) :
    (simulateQ hashSpec.romImpl (liftComp oa (unifSpec + hashSpec))).run' cache =ᵈ
      hashSpec.withCacheOverlay cache oa := by
  rw [withCacheOverlay, StateT.run'_eq, StateT.run'_eq]
  exact (simulateQ_romImpl_liftComp_run_evalDistEq oa cache).map Prod.fst

end OracleSpec

namespace ProbCompRuntime

/-- The random-oracle-model runtime gives a lifted computation the law of its cache overlay, in
every measurable structure on the outputs. -/
theorem rom_evalDist_liftComp {ι : Type} {hashSpec : OracleSpec ι} [DecidableEq ι]
    [∀ t : hashSpec.Domain, SampleableType (hashSpec.Range t)] [UniformAnswerMeasure hashSpec]
    (cache : hashSpec.QueryCache) {α : Type} [MeasurableSpace α] (oa : OracleComp hashSpec α) :
    (rom hashSpec cache).evalDist (liftComp oa (unifSpec + hashSpec)) =
      𝒟[hashSpec.withCacheOverlay cache oa] := by
  rw [rom_evalDist]
  exact (simulateQ_romImpl_liftComp_run'_evalDistEq oa cache).evalDist_eq

end ProbCompRuntime
