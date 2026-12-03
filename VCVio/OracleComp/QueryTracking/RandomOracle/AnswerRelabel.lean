/-
Copyright (c) 2026 Tom Wambsgans, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Alexander Hicks
-/

module
public import VCVio.OracleComp.SimSemantics.QueryImpl.Relabel
public import VCVio.OracleComp.SimSemantics.WriterT.Measure
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.RoutingRelabel

/-!
# Relabelling the answers of a lazy random oracle

Let `e input : R input ≃ S input` be a bijection between two answer types at each input of `ι`.
A program for the oracles `R` can run against a lazy random oracle for `S` through
`QueryImpl.relabel e`: each query `input` goes to the `S` oracle unchanged, and the program reads
its answer `v` as `(e input).symm v`. This file proves that this run has the same distribution as
running the program against the lazy random oracle for `R` directly.

Only the stored answers change. Where the `R` run stores the answer `u` at `input`, the `S` run
stores `e input u`. The final caches therefore correspond under
`OracleSpec.QueryCache.mapAnswers`, the query logs under `OracleSpec.QueryLog.mapAnswers`, and the
program's output is the same. The distribution is preserved because each `e input` is a
bijection: a uniform answer in `S input`, read through `(e input).symm`, is a uniform answer in
`R input`. The `S` run starts from the image under `e` of the `R` run's initial cache, and a
cached answer is read back as the cached answer of the `R` run.

The statements are equalities of joint distributions (`=ᵈ`) of the output and the final cache,
together with the query log for the logged versions. The hypotheses are `DecidableEq ι` and
`SampleableType` instances, whose samplers are uniform, for every `R input` and `S input`. The
versions named `world` add uniform-sampling queries (`unifSpec`), which both sides forward
unchanged and which leave the cache and the log alone. The results without logs are the case of
`OracleComp.RandomOracleRouting.evalDistEq_run_relabel` where the map on inputs is the identity.

## Main definitions

* `OracleComp.RandomOracleAnswerRelabel.worldAnswers e`: `e` extended by the identity on the
  answers of uniform-sampling queries.

## Main statements

* `OracleComp.RandomOracleAnswerRelabel.evalDist_run`: running a program through `relabel e`
  against the lazy random oracle for `S` has the joint distribution of output and final cache of
  running it against the lazy random oracle for `R`, with the cache mapped by `e`.
* `OracleComp.RandomOracleAnswerRelabel.evalDist_world_run`: the same with uniform-sampling
  queries forwarded on both sides.
* `OracleComp.RandomOracleAnswerRelabel.evalDist_logged_world_run`: the same with the queries to
  the lazy random oracle logged, the log mapped by `e`.
-/

public section

open OracleComp OracleSpec

namespace OracleComp.RandomOracleAnswerRelabel

/-- The bijections `e` extended to the answers of `unifSpec + R`: the identity on the answers of
uniform-sampling queries and `e input` on the answers of `R`. -/
@[expose] def worldAnswers {ι : Type} {R S : OracleSpec ι}
    (e : ∀ input, R input ≃ S input) :
    ∀ input, (unifSpec + R).Range input ≃ (unifSpec + S).Range input
  | .inl _ => Equiv.refl _
  | .inr input => e input

/-- Running one relabelled query against a stateful handler `impl` for `S` runs `impl input`,
reads its answer back through `(e input).symm` and keeps the state that `impl input` returns. -/
theorem relabel_step_run {ι : Type} {R S : OracleSpec ι} {σ : Type}
    (e : ∀ input, R input ≃ S input) (impl : QueryImpl S (StateT σ ProbComp))
    (input : ι) (state : σ) :
    (simulateQ impl (QueryImpl.relabel e input)).run state =
      (fun output => ((e input).symm output.1, output.2)) <$> (impl input).run state := by
  rw [QueryImpl.relabel_apply, simulateQ_map, simulateQ_spec_query]
  change ((impl input).run state >>= fun output =>
    pure ((e input).symm output.1, output.2)) = _
  rw [bind_pure_comp]

/-- Relabelling world answers transports a program along the relabelling lens that fixes every
input. -/
private theorem simulateQ_relabel_worldAnswers {ι : Type} {R S : OracleSpec ι}
    (e : ∀ input, R input ≃ S input) {α : Type} (program : OracleComp (unifSpec + R) α) :
    simulateQ (QueryImpl.relabel (worldAnswers e)) program =
      program.mapLens (RandomOracleRouting.relabelLens id fun input => (e input).symm) := by
  rw [mapLens_eq_simulateQ]
  congr 1
  ext (n | input) : 1 <;> rfl

/-- With uniform-sampling queries forwarded on both sides, running the relabelled `program`
against the lazy random oracle for `S` from the image of `cache` under `e` has the joint
distribution of output and final cache of running `program` against the lazy random oracle for `R`
from `cache`, with the final cache mapped by `e`. The program may choose its queries adaptively. -/
theorem evalDist_world_run :
  ∀ {ι : Type} [DecidableEq ι] {R S : OracleSpec ι}
    [∀ input, SampleableType (R input)] [∀ input, SampleableType (S input)]
    (e : ∀ input, R input ≃ S input) {α : Type}
    (program : OracleComp (unifSpec + R) α) (cache : R.QueryCache),
      (simulateQ (unifFwdImpl S + S.randomOracle)
        (simulateQ (QueryImpl.relabel (worldAnswers e)) program)).run
          (QueryCache.mapAnswers (fun input => e input) cache) =ᵈ
        Prod.map id (QueryCache.mapAnswers (fun input => e input)) <$>
          (simulateQ (unifFwdImpl R + R.randomOracle) program).run cache := by
  intro ι _ R S _ _ e α program cache
  have h := (RandomOracleRouting.evalDistEq_run_relabel id Function.injective_id
    (fun input => (e input).symm) program
    (QueryCache.mapAnswers (fun input => e input) cache)).map
    (Prod.map id (QueryCache.mapAnswers fun input => e input))
  have hinv := QueryCache.mapAnswers_symm_mapAnswers fun input => (e input).symm
  simp only [Equiv.symm_symm] at hinv
  rw [simulateQ_relabel_worldAnswers]
  simpa only [QueryCache.comap_id_eq_mapAnswers, QueryCache.mapAnswers_symm_mapAnswers,
    Functor.map_map, Prod.map, id_eq, hinv, Prod.mk.eta, id_map'] using h

/-- One query of `evalDist_world_run`: a uniform-sampling query is forwarded unchanged, and a
query to the lazy random oracle has its answer and final cache transported along `e`. -/
theorem world_step {ι : Type} [DecidableEq ι] {R S : OracleSpec ι}
    [∀ input, SampleableType (R input)] [∀ input, SampleableType (S input)]
    (e : ∀ input, R input ≃ S input)
    (input : (unifSpec + R).Domain) (cache : R.QueryCache) :
    (simulateQ (unifFwdImpl S + S.randomOracle)
        (QueryImpl.relabel (worldAnswers e) input)).run
        (QueryCache.mapAnswers (fun input => e input) cache) =ᵈ
      Prod.map id (QueryCache.mapAnswers (fun input => e input)) <$>
        ((unifFwdImpl R + R.randomOracle) input).run cache := by
  simpa only [simulateQ_spec_query] using
    evalDist_world_run e (liftM ((unifSpec + R).query input)) cache

/-- One query of `evalDist_run`: the relabelled query to the lazy random oracle for `S`, from the
image of `cache` under `e`, has the joint distribution of answer and final cache of the query to
the lazy random oracle for `R` from `cache`, with the final cache mapped by `e`. -/
theorem cache_step {ι : Type} [DecidableEq ι] {R S : OracleSpec ι}
    [∀ input, SampleableType (R input)] [∀ input, SampleableType (S input)]
    (e : ∀ input, R input ≃ S input)
    (input : ι) (cache : R.QueryCache) :
    (simulateQ S.randomOracle (QueryImpl.relabel e input)).run
        (QueryCache.mapAnswers (fun input => e input) cache) =ᵈ
      Prod.map id (QueryCache.mapAnswers (fun input => e input)) <$>
        (R.randomOracle input).run cache := by
  have h := world_step e (.inr input) cache
  rw [relabel_step_run] at h
  rw [relabel_step_run]
  exact h

/-- **Relabelling answers preserves the lazy random oracle.** Running `program` through
`QueryImpl.relabel e` against the lazy random oracle for `S`, from the image of `cache` under `e`,
has the joint distribution of output and final cache of running `program` against the lazy
random oracle for `R` from `cache`, with the final cache mapped by `e`. -/
theorem evalDist_run :
  ∀ {ι : Type} [DecidableEq ι] {R S : OracleSpec ι}
    [∀ input, SampleableType (R input)] [∀ input, SampleableType (S input)]
    (e : ∀ input, R input ≃ S input) {α : Type}
    (program : OracleComp R α) (cache : R.QueryCache),
      (simulateQ S.randomOracle (simulateQ (QueryImpl.relabel e) program)).run
          (QueryCache.mapAnswers (fun input => e input) cache) =ᵈ
        Prod.map id (QueryCache.mapAnswers (fun input => e input)) <$>
          (simulateQ R.randomOracle program).run cache := by
  intro ι _ R S _ _ e α program cache
  have h := OracleComp.evalDistEq_simulateQ_run_map
    (QueryImpl.compose S.randomOracle (QueryImpl.relabel e)) R.randomOracle
    (QueryCache.mapAnswers (fun input => e input))
    (fun input current => cache_step e input current) program cache
  simpa only [QueryImpl.simulateQ_compose] using h

/-- One logged query of `evalDist_logged_world_run` to the lazy random oracle: the answer, the
one-entry log and the final cache have the joint distribution of those of the `R` oracle, with the
log and the cache mapped by `e`. -/
theorem loggedPublicStep {ι : Type} [DecidableEq ι] {R S : OracleSpec ι}
    [∀ input, SampleableType (R input)] [∀ input, SampleableType (S input)]
    (e : ∀ input, R input ≃ S input)
    (input : ι) (cache : R.QueryCache) :
    (simulateQ S.randomOracle.withLogging (QueryImpl.relabel e input)).run.run
        (QueryCache.mapAnswers (fun input => e input) cache) =ᵈ
      (fun output => ((output.1.1, QueryLog.mapAnswers e output.1.2),
        QueryCache.mapAnswers (fun input => e input) output.2)) <$>
        (R.randomOracle.withLogging input).run.run cache := by
  have h := (cache_step e input cache).map fun output =>
    ((output.1, ([⟨input, (e input) output.1⟩] : QueryLog S)), output.2)
  simpa [QueryImpl.relabel_apply, simulateQ_map, simulateQ_spec_query,
    QueryImpl.run_withLogging_apply, WriterT.run_map', StateT.run_bind, StateT.run_map,
    StateT.run_pure, bind_pure_comp, Functor.map_map, Function.comp_def, Prod.map] using h

/-- One query of `evalDist_logged_world_run`: a uniform-sampling query is forwarded unchanged
and logs nothing, and a query to the lazy random oracle behaves as in `loggedPublicStep`. -/
theorem loggedWorldStep {ι : Type} [DecidableEq ι] {R S : OracleSpec ι}
    [∀ input, SampleableType (R input)] [∀ input, SampleableType (S input)]
    (e : ∀ input, R input ≃ S input)
    (input : (unifSpec + R).Domain) (cache : R.QueryCache) :
    (simulateQ
      ((unifFwdImpl S).liftTarget (WriterT (QueryLog S) (StateT S.QueryCache ProbComp)) +
        S.randomOracle.withLogging)
      (QueryImpl.relabel (worldAnswers e) input)).run.run
        (QueryCache.mapAnswers (fun input => e input) cache) =ᵈ
      (fun output => ((output.1.1, QueryLog.mapAnswers e output.1.2),
        QueryCache.mapAnswers (fun input => e input) output.2)) <$>
        (((unifFwdImpl R).liftTarget (WriterT (QueryLog R) (StateT R.QueryCache ProbComp)) +
          R.randomOracle.withLogging) input).run.run cache := by
  cases input with
  | inl input =>
    simp [QueryImpl.relabel_apply, worldAnswers,
      unifFwdImpl, StateT.run_map, Functor.map_map]
  | inr input =>
    simp only [QueryImpl.relabel_apply, simulateQ_map, simulateQ_spec_query,
      worldAnswers, QueryImpl.add_apply_inr]
    change (((e input).symm <$> S.randomOracle.withLogging input).run.run
        (QueryCache.mapAnswers (fun input => e input) cache)) =ᵈ
      (fun output : (R input × QueryLog R) × R.QueryCache =>
        ((output.1.1, QueryLog.mapAnswers e output.1.2),
          QueryCache.mapAnswers (fun input => e input) output.2)) <$>
        (R.randomOracle.withLogging input).run.run cache
    simpa only [QueryImpl.relabel_apply, simulateQ_map, simulateQ_spec_query] using
      loggedPublicStep e input cache

/-- With uniform-sampling queries forwarded on both sides and the queries to the lazy random
oracle logged, running the relabelled `program` for `S` from the image of `cache` has the joint
distribution of output, log and final cache of running `program` for `R` from `cache`, with the
log mapped by `OracleSpec.QueryLog.mapAnswers e` and the cache by `e`. -/
theorem evalDist_logged_world_run :
  ∀ {ι : Type} [DecidableEq ι] {R S : OracleSpec ι}
    [∀ input, SampleableType (R input)] [∀ input, SampleableType (S input)]
    (e : ∀ input, R input ≃ S input) {α : Type}
    (program : OracleComp (unifSpec + R) α) (cache : R.QueryCache),
      (simulateQ
        ((unifFwdImpl S).liftTarget (WriterT (QueryLog S) (StateT S.QueryCache ProbComp)) +
          S.randomOracle.withLogging)
        (simulateQ (QueryImpl.relabel (worldAnswers e)) program)).run.run
          (QueryCache.mapAnswers (fun input => e input) cache) =ᵈ
        (fun output => ((output.1.1, QueryLog.mapAnswers e output.1.2),
          QueryCache.mapAnswers (fun input => e input) output.2)) <$>
          (simulateQ
            ((unifFwdImpl R).liftTarget (WriterT (QueryLog R) (StateT R.QueryCache ProbComp)) +
              R.randomOracle.withLogging) program).run.run cache := by
  intro ι _ R S _ _ e α program cache
  have h := OracleComp.evalDistEq_simulateQ_run_writerT_stateT_map
    (QueryImpl.compose
      ((unifFwdImpl S).liftTarget (WriterT (QueryLog S) (StateT S.QueryCache ProbComp)) +
        S.randomOracle.withLogging)
      (QueryImpl.relabel (worldAnswers e)))
    ((unifFwdImpl R).liftTarget (WriterT (QueryLog R) (StateT R.QueryCache ProbComp)) +
      R.randomOracle.withLogging)
    (QueryCache.mapAnswers (fun input => e input)) (QueryLog.mapAnswers e)
    (QueryLog.mapAnswers_empty e) (QueryLog.mapAnswers_append e)
    (fun input current => loggedWorldStep e input current) program cache
  simpa only [QueryImpl.simulateQ_compose] using h

end OracleComp.RandomOracleAnswerRelabel
