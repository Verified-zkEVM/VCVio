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
# Dependent answer representation of a lazy random oracle

Reading the public answers of a lazy random oracle through bijections preserves the actual public
answers, the chronological logs and the complete warm cache jointly. Private uniform queries are
forwarded statelessly. The results without logs are the case of the identity on inputs of
`RandomOracleRouting.evalDistEq_run_relabel`.
-/

public section

open OracleComp OracleSpec

namespace OracleComp.RandomOracleAnswerRelabel

/-- Only public answers change representation; private answers are forwarded unchanged. -/
@[expose] def worldAnswers {ι : Type} {R S : OracleSpec ι}
    (e : ∀ input, R input ≃ S input) :
    ∀ input, (unifSpec + R).Range input ≃ (unifSpec + S).Range input
  | .inl _ => Equiv.refl _
  | .inr input => e input

/-- Running a converted query reads back its response without changing the retained state. -/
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

/-- Adaptive world transport retains private draws and the complete public post-cache. -/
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

/-- One world step forwards private draws and transports only the public cache. -/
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

/-- One cached public step preserves the joint response and mapped post-cache law. -/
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

/-- Complete public-cache transport follows from one cached step and the state-map fold. -/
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

/-- A logged public step transports its response, emitted singleton and post-cache jointly. -/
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

/-- A world step records only its public query, retaining the full log/cache square. -/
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

/-- Full public-log/cache transport with an unchanged stateless uniform summand. -/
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
