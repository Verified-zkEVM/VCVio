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
  rw [QueryImpl.simulateQ_add_liftComp_right, ← cachingOracle.simulateQ_run_simulateQ]
  exact uniformSampleImpl.evalDistEq_simulateQ _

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
