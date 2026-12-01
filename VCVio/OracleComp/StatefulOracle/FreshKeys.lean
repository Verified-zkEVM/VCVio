/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.StatefulOracle.Stages
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# Experiments with distinct key queries

A program can use a lazy key oracle as a source of fresh draws when every execution
branch queries each key at most once. The side and its state may affect the
program's choice of queries, but the side handler has no access to the key cache.
-/

public section

namespace StatefulOracle

open OracleComp OracleSpec

variable {ν ι κ α β : Type} {I : OracleSpec ν} {spec : OracleSpec ι} {keyed : OracleSpec κ}

/-- The query is in the import or side slot. -/
@[expose] def IsNonKeyQuery : ν ⊕ (ι ⊕ κ) → Prop
  | .inl _ | .inr (.inl _) => True
  | .inr (.inr _) => False

/-- The program queries only available keys and removes each key from the available
set after querying it. Import and side queries preserve the available set. -/
@[expose] def FreshKeyQueries (available : Set κ)
    (program : OracleComp (I + (spec + keyed)) α) : Prop :=
  program.IsQueryBound available
    (fun q keys => match q with
      | .inl _ | .inr (.inl _) => True
      | .inr (.inr c) => c ∈ keys)
    (fun q keys => match q with
      | .inl _ | .inr (.inl _) => keys
      | .inr (.inr c) => keys \ {c})

namespace FreshKeyQueries

variable {available : Set κ} {program : OracleComp (I + (spec + keyed)) α}
  {k : α → OracleComp (I + (spec + keyed)) β}

/-- A pure result uses no keys. -/
theorem pure (available : Set κ) (x : α) :
    FreshKeyQueries available (pure x : OracleComp (I + (spec + keyed)) α) :=
  trivial

/-- A key query consumes its key before the continuation runs. -/
theorem key_bind {q : κ} {next : keyed q → OracleComp (I + (spec + keyed)) α}
    (hq : q ∈ available) (hk : ∀ x, FreshKeyQueries (available \ {q}) (next x)) :
    FreshKeyQueries available
      (liftM ((I + (spec + keyed)).query (.inr (.inr q))) >>= next) :=
  ⟨hq, hk⟩

/-- A prefix using only import and side queries leaves every key available. -/
theorem bind_left (h : AllQueriesSatisfy program IsNonKeyQuery)
    (hk : ∀ x, FreshKeyQueries available (k x)) :
    FreshKeyQueries available (program >>= k) := by
  induction program using OracleComp.inductionOn with
  | pure x => simpa only [LawfulMonad.pure_bind] using hk x
  | query_bind q next ih =>
    obtain ⟨hq, hn⟩ := (allQueriesSatisfy_query_bind_iff q next _).mp h
    rw [bind_assoc]
    rcases q with q | q | q
    · exact ⟨trivial, fun x => ih x (hn x)⟩
    · exact ⟨trivial, fun x => ih x (hn x)⟩
    · exact hq.elim

/-- A continuation that only queries the import and side interfaces preserves freshness. -/
theorem bind_right (h : FreshKeyQueries available program)
    (hk : ∀ x, AllQueriesSatisfy (k x) IsNonKeyQuery) :
    FreshKeyQueries available (program >>= k) := by
  induction program using OracleComp.inductionOn generalizing available with
  | pure x =>
    simpa using bind_left (available := available) (hk x) (k := Pure.pure)
      (fun y => FreshKeyQueries.pure available y)
  | query_bind q next ih =>
    rw [bind_assoc]
    rcases q with q | q | q
    · exact ⟨trivial, fun x => ih x (h.2 x)⟩
    · exact ⟨trivial, fun x => ih x (h.2 x)⟩
    · exact key_bind h.1 fun x => ih x (h.2 x)

end FreshKeyQueries

/-- A handler that issues only import and side queries produces a simulation with the same
restriction. -/
theorem allQueriesSatisfy_simulateQ_nonKey {τ : Type} {source : OracleSpec τ}
    (impl : QueryImpl source (OracleComp (I + (spec + keyed))))
    (program : OracleComp source α) (h : ∀ q, AllQueriesSatisfy (impl q) IsNonKeyQuery) :
    AllQueriesSatisfy (simulateQ impl program) IsNonKeyQuery :=
  (allQueriesSatisfy_of_forall (fun _ => True.intro) program).simulateQ fun q _ => h q

/-- A stage restricted to coin and side queries preserves the key cache. -/
theorem cache_eq_of_mem_support_runStage_nonKey
    [DecidableEq κ] [∀ q, SampleableType (keyed q)] (side : StatefulOracle unifSpec spec)
    {program : OracleComp (unifSpec + (spec + keyed)) α}
    (h : AllQueriesSatisfy program IsNonKeyQuery)
    (state : side.State × keyed.QueryCache) {result : α × (side.State × keyed.QueryCache)}
    (hr : result ∈ support (((side.prod (.cached keyed)).runStage program).run state)) :
    result.2.2 = state.2 := by
  refine h.holds_of_mem_support_run_simulateQ (fun st => st.2 = state.2) ?_ rfl hr
  intro q hq st hst x hx
  rcases q with q | q | q
  · change side.State × keyed.QueryCache at st
    change unifSpec q × (side.State × keyed.QueryCache) at x
    change x ∈ support
      ((liftM (liftM (unifSpec.query q) : ProbComp _) :
        StateT (side.State × keyed.QueryCache) ProbComp _).run st) at hx
    rw [liftM_run_StateT, mem_support_bind_iff] at hx
    obtain ⟨answer, _, hx⟩ := hx
    simp only [support_pure, Set.mem_singleton_iff] at hx
    exact hx ▸ hst
  · change x ∈ support
      ((fun r : spec q × side.State => (r.1, r.2, st.2)) <$> (side.impl q).run st.1) at hx
    rw [_root_.support_map] at hx
    obtain ⟨response, _, rfl⟩ := hx
    exact hst
  · exact hq.elim

variable [DecidableEq κ] [∀ q, SampleableType (keyed.Range q)]

private theorem runStage_query_bind {τ : Type} {signature : OracleSpec τ}
    (oracle : StatefulOracle unifSpec signature) (q : (unifSpec + signature).Domain)
    (k : (unifSpec + signature).Range q → OracleComp (unifSpec + signature) α)
    (state : oracle.State) :
    (oracle.runStage (liftM ((unifSpec + signature).query q) >>= k)).run' state =
      (((QueryImpl.id' unifSpec).liftTarget (StateT oracle.State ProbComp) + oracle.impl) q).run
        state >>= fun x => (oracle.runStage (k x.1)).run' x.2 := by
  simp only [runStage, StateT.run'_eq, run_simulateQ_query_bind, _root_.map_bind]

/-- Cached and fresh handlers return the same computation when the initial cache is empty on
all the keys available to the program. Each key consumes one available key, and neither
coins nor side queries can read or update the key cache. -/
theorem runStage_cached_eq_fresh (side : StatefulOracle unifSpec spec)
    (program : OracleComp (unifSpec + (spec + keyed)) α) {available : Set κ}
    (h : FreshKeyQueries available program)
    (state : side.State) (cache : keyed.QueryCache) (hc : ∀ q ∈ available, cache q = none) :
    ((side.prod (.cached keyed)).runStage program).run' (state, cache) =
      ((side.prod (.fresh keyed)).runStage program).run' (state, PUnit.unit) := by
  induction program using OracleComp.inductionOn generalizing available state cache with
  | pure x => rfl
  | query_bind q k ih =>
    erw [runStage_query_bind, runStage_query_bind]
    rcases q with q | q | q
    · change
        ((liftM (liftM (unifSpec.query q) : ProbComp _) :
          StateT (side.State × keyed.QueryCache) ProbComp _).run (state, cache) >>=
            fun x => ((side.prod (.cached keyed)).runStage (k x.1)).run' x.2) =
        ((liftM (liftM (unifSpec.query q) : ProbComp _) :
          StateT (side.State × PUnit) ProbComp _).run (state, PUnit.unit) >>=
            fun x => ((side.prod (.fresh keyed)).runStage (k x.1)).run' x.2)
      simp only [liftM_run_StateT, bind_assoc, LawfulMonad.pure_bind]
      exact bind_congr fun x => ih x (h.2 x) state cache hc
    · change
        (((fun x : spec q × side.State => (x.1, x.2, cache)) <$> (side.impl q).run state) >>=
          fun x => ((side.prod (.cached keyed)).runStage (k x.1)).run' x.2) =
        (((fun x : spec q × side.State => (x.1, x.2, PUnit.unit)) <$>
            (side.impl q).run state) >>= fun x =>
              ((side.prod (.fresh keyed)).runStage (k x.1)).run' x.2)
      simp only [bind_map_left]
      exact bind_congr fun x => ih x.1 (h.2 x.1) x.2 cache hc
    · change
        (((fun x : keyed q × keyed.QueryCache => (x.1, state, x.2)) <$>
            (keyed.randomOracle q).run cache) >>= fun x =>
              ((side.prod (.cached keyed)).runStage (k x.1)).run' x.2) =
        (((fun x : keyed q × PUnit => (x.1, state, x.2)) <$>
            (liftM ($ᵗ keyed.Range q : ProbComp _) :
              StateT PUnit ProbComp _).run PUnit.unit) >>= fun x =>
                ((side.prod (.fresh keyed)).runStage (k x.1)).run' x.2)
      simp only [randomOracle.run_eq, hc q h.1, liftM_run_StateT, bind_map_left,
        bind_assoc, LawfulMonad.pure_bind]
      exact bind_congr fun x =>
        ih x (h.2 x) state (cache.cacheQuery q x) fun q' hq' => by
          rw [QueryCache.cacheQuery_of_ne cache x (fun e => hq'.2 (Set.mem_singleton_iff.mpr e))]
          exact hc q' hq'.1

/-- A program that queries each key at most once has the same experiment under
lazy caching and fresh uniform answers. The experiment initializes the cache to empty. -/
theorem experiment_cached_eq_fresh (side : StatefulOracle unifSpec spec)
    (program : OracleComp (unifSpec + (spec + keyed)) α)
    (h : FreshKeyQueries Set.univ program) :
    experiment (side.prod (.cached keyed)) program =
      experiment (side.prod (.fresh keyed)) program := by
  simp only [experiment, runGame, prod, cached, fresh, ofStateless, bind_assoc,
    LawfulMonad.pure_bind]
  exact bind_congr fun state => runStage_cached_eq_fresh side program h state ∅
    (fun q _ => QueryCache.empty_apply q)

private theorem cache_log_step (side : StatefulOracle unifSpec spec)
    (q : (unifSpec + (spec + keyed)).Domain)
    (state : side.State × keyed.QueryCache)
    {z : (unifSpec + (spec + keyed)).Range q × (side.State × keyed.QueryCache)}
    (hz : z ∈ support (((side.prod (.cached keyed)).runStage
      (liftM ((unifSpec + (spec + keyed)).query q))).run state)) :
    state.2 ≤ z.2.2 ∧
      ∀ e ∈ QueryLog.snd (QueryLog.snd
          ([⟨q, z.1⟩] : QueryLog (unifSpec + (spec + keyed)))),
        z.2.2 e.1 = some e.2 := by
  rcases q with q | q | q
  · have h := side.cache_eq_of_mem_support_runStage_nonKey
      ((allQueriesSatisfy_query_iff (spec := unifSpec + (spec + keyed))
        (.inl q) IsNonKeyQuery).2 trivial) state hz
    exact ⟨h.ge, by simp [QueryLog.snd]⟩
  · have h := side.cache_eq_of_mem_support_runStage_nonKey
      ((allQueriesSatisfy_query_iff (spec := unifSpec + (spec + keyed))
        (.inr (.inl q)) IsNonKeyQuery).2 trivial) state hz
    exact ⟨h.ge, by simp [QueryLog.snd]⟩
  · unfold StatefulOracle.runStage at hz
    rw [simulateQ_spec_query] at hz
    change z ∈ support ((fun x : keyed q × keyed.QueryCache => (x.1, state.1, x.2)) <$>
      (keyed.randomOracle q).run state.2) at hz
    rw [_root_.support_map] at hz
    obtain ⟨response, hresponse, rfl⟩ := hz
    refine ⟨QueryImpl.withCaching_cache_le uniformSampleImpl q state.2 response hresponse, ?_⟩
    intro e he
    have heq : e = ⟨q, response.1⟩ := by simpa [QueryLog.snd] using he
    subst e
    exact QueryImpl.withCaching_run_caches uniformSampleImpl q state.2 response hresponse

private theorem cache_log_invariant (side : StatefulOracle unifSpec spec)
    (program : OracleComp (unifSpec + (spec + keyed)) α)
    (state : side.State × keyed.QueryCache)
    {z : (α × QueryLog (unifSpec + (spec + keyed))) × (side.State × keyed.QueryCache)}
    (hz : z ∈ support (((side.prod (.cached keyed)).runStage program.withQueryLog).run state)) :
    state.2 ≤ z.2.2 ∧ ∀ e ∈ z.1.2.snd.snd, z.2.2 e.1 = some e.2 := by
  induction program using OracleComp.inductionOn generalizing state z with
  | pure value =>
    rw [withQueryLog_pure, StatefulOracle.runStage, simulateQ_pure] at hz
    erw [StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    exact ⟨le_rfl, by simp [QueryLog.snd]⟩
  | query_bind q next ih =>
    rw [withQueryLog_bind] at hz
    erw [StatefulOracle.runStage_bind_run, mem_support_bind_iff] at hz
    obtain ⟨step, hstep, hz⟩ := hz
    unfold StatefulOracle.runStage at hz
    erw [simulateQ_map, StateT.run_map, _root_.support_map] at hz
    obtain ⟨tail, htail, rfl⟩ := hz
    have htail' := ih step.1.1 step.2 htail
    have recorded :
        step.1.2 = [⟨q, step.1.1⟩] ∧ (step.1.1, step.2) ∈ support
          (((side.prod (.cached keyed)).runStage
            (liftM ((unifSpec + (spec + keyed)).query q))).run state) := by
      rw [withQueryLog_query] at hstep
      erw [StatefulOracle.runStage_bind_run, mem_support_bind_iff] at hstep
      obtain ⟨response, hresponse, hstep⟩ := hstep
      rw [StatefulOracle.runStage, simulateQ_pure] at hstep
      erw [StateT.run_pure, mem_support_pure_iff] at hstep
      subst step
      exact ⟨rfl, hresponse⟩
    have hstep' := cache_log_step side q state recorded.2
    refine ⟨hstep'.1.trans htail'.1, ?_⟩
    intro e he
    change e ∈ QueryLog.snd (QueryLog.snd (step.1.2 ++ tail.1.2)) at he
    rw [QueryLog.snd_append, QueryLog.snd_append, recorded.1, List.mem_append] at he
    exact he.elim (fun h => htail'.1 (hstep'.2 e h)) (htail'.2 e)

/-- Every keyed entry in the public log of a cached run agrees with the final cache. -/
theorem cache_eq_some_of_mem_keyLog (side : StatefulOracle unifSpec spec)
    (program : OracleComp (unifSpec + (spec + keyed)) α)
    (state : side.State × keyed.QueryCache)
    {z : (α × QueryLog (unifSpec + (spec + keyed))) × (side.State × keyed.QueryCache)}
    (hz : z ∈ support (((side.prod (.cached keyed)).runStage program.withQueryLog).run state))
    {e : (q : κ) × keyed q} (he : e ∈ z.1.2.snd.snd) :
    z.2.2 e.1 = some e.2 :=
  (cache_log_invariant side program state hz).2 e he

end StatefulOracle
