/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.StatefulOracle.Stages
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshKeys
public import VCVio.OracleComp.QueryTracking.CachingLoggingOracle

/-!
# Experiments with distinct key queries

An experiment against `side.prod (.cached keyed)` has three slots: imports, side queries and
keyed queries. `keySlot` reads the key of a keyed query, so `FreshKeyQueries keySlot available`
says that every execution branch queries each available key at most once. Such a program can use
the lazy key oracle as a source of fresh draws (`experiment_cached_eq_fresh`), a corollary of
`OracleComp.run'_simulateQ_parallelStateT_withCaching_eq`. The side and its state may affect the
program's choice of queries, but the side handler has no access to the key cache.

The file also records how the key cache relates to a run: queries without a key leave it unchanged
(`cache_eq_of_mem_support_run_nonKey`), and every logged key query agrees with the final cache
(`cache_eq_some_of_mem_keyLog`).
-/

public section

namespace StatefulOracle

open OracleComp OracleSpec

/-- The key of a query to the import, side and keyed slots of an experiment. Only a keyed query
has one. -/
@[expose, reducible] def keySlot {ν ι κ : Type*} : ν ⊕ (ι ⊕ κ) → Option κ :=
  Sum.elim (fun _ => none) (Sum.elim (fun _ => none) some)

variable {ι κ α : Type} {spec : OracleSpec ι} {keyed : OracleSpec κ}
  [DecidableEq κ] [∀ q, SampleableType (keyed q)]

/-- A run without key queries leaves the key cache unchanged. -/
theorem cache_eq_of_mem_support_run_nonKey (side : StatefulOracle unifSpec spec)
    {program : OracleComp (unifSpec + (spec + keyed)) α}
    (h : AllQueriesSatisfy program (keySlot · = none))
    (state : side.State × keyed.QueryCache) {result : α × (side.State × keyed.QueryCache)}
    (hr : result ∈
      support ((simulateQ (side.prod (.cached keyed)).withImports.impl program).run state)) :
    result.2.2 = state.2 := by
  refine h.holds_of_mem_support_run_simulateQ (fun st => st.2 = state.2) ?_ rfl hr
  rintro (q | q | q) hq st hst x hx
  · simp only [add_apply_inl, QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
      QueryImpl.liftTarget_apply, QueryImpl.id'_apply, StateT.run_monadLift, monadLift_self,
      bind_pure_comp, MonadAttach.support_map, support_liftM, OracleQuery.input_query,
      OracleQuery.cont_query, Set.range_id, Set.image_univ, Set.mem_range] at hx
    obtain ⟨y, rfl⟩ := hx
    exact hst
  · simp only [add_apply_inr, add_apply_inl, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
      QueryImpl.parallelStateT_apply, StateT.run_mk, MonadAttach.support_map, Set.mem_image,
      MonadAttach.mem_support, Prod.exists, Prod.map_apply, id_eq] at hx
    obtain ⟨a, b, -, rfl⟩ := hx
    exact hst
  · exact absurd hq (by simp)

/-- Cached and fresh key handlers give the same computation when the initial cache holds none of
the keys available to the program. -/
theorem run'_simulateQ_cached_eq_fresh (side : StatefulOracle unifSpec spec)
    (program : OracleComp (unifSpec + (spec + keyed)) α) {available : Set κ}
    (h : FreshKeyQueries keySlot available program)
    (state : side.State) (cache : keyed.QueryCache) (hc : ∀ q ∈ available, cache q = none) :
    (simulateQ (side.prod (.cached keyed)).withImports.impl program).run' (state, cache) =
      (simulateQ (side.prod (.fresh keyed)).withImports.impl program).run'
        (state, PUnit.unit) := by
  have regroup (right : StatefulOracle unifSpec keyed) :=
    QueryImpl.simulateQ_parallelStateT_liftComp_assoc (QueryImpl.id' unifSpec) side.impl
      right.impl program
  refine (congrArg (StateT.run' · (state, cache)) (regroup (cached keyed))).symm.trans
    (Eq.trans ?_ (congrArg (StateT.run' · (state, PUnit.unit)) (regroup (fresh keyed))))
  have hkey : (keySlot ∘ Equiv.sumAssoc ℕ ι κ : (ℕ ⊕ ι) ⊕ κ → Option κ) =
      Sum.elim (fun _ => none) some := by
    funext q
    rcases q with (q | q) | q <;> rfl
  refine (run'_simulateQ_parallelStateT_withCaching_eq side.withImports.impl uniformSampleImpl
    _ (hkey ▸ h.liftComp_add_assoc) state cache hc).trans ?_
  exact ((congrArg (Prod.fst <$> ·) (QueryImpl.run_simulateQ_parallelStateT_liftTarget _
    uniformSampleImpl _ state PUnit.unit)).trans (Functor.map_map _ _ _)).symm

/-- A program that queries each key at most once has the same experiment under lazy caching and
fresh uniform answers. The experiment starts from the empty cache. -/
theorem experiment_cached_eq_fresh (side : StatefulOracle unifSpec spec)
    (program : OracleComp (unifSpec + (spec + keyed)) α)
    (h : FreshKeyQueries keySlot Set.univ program) :
    (side.prod (.cached keyed)).experiment program =
      (side.prod (.fresh keyed)).experiment program := by
  simp only [experiment, runGame, prod, cached, fresh, ofStateless, ofHandler, bind_assoc,
    pure_bind]
  exact bind_congr fun state => run'_simulateQ_cached_eq_fresh side program h state ∅
    fun q _ => QueryCache.empty_apply q

/-- Every keyed entry in the log of a cached run agrees with the final cache. -/
theorem cache_eq_some_of_mem_keyLog (side : StatefulOracle unifSpec spec)
    (program : OracleComp (unifSpec + (spec + keyed)) α)
    (state : side.State × keyed.QueryCache)
    {z : (α × QueryLog (unifSpec + (spec + keyed))) × (side.State × keyed.QueryCache)}
    (hz : z ∈ support
      ((simulateQ (side.prod (.cached keyed)).withImports.impl program.withQueryLog).run state))
    {e : (q : κ) × keyed q} (he : e ∈ z.1.2.snd.snd) :
    z.2.2 e.1 = some e.2 := by
  have hlog := (forall_mem_log_of_mem_support_run_simulateQ_withQueryLog _ (fun _ => True)
    (fun (entry : (t : (unifSpec + (spec + keyed)).Domain) × (unifSpec + (spec + keyed)).Range t)
        (st : side.State × keyed.QueryCache) => match entry with
      | ⟨.inr (.inr c), x⟩ => st.2 c = some x
      | ⟨.inl _, _⟩ | ⟨.inr (.inl _), _⟩ => True) ?_ program trivial hz).2.2
  · obtain ⟨⟨_ | c, x⟩, he₁, hsnd⟩ := List.mem_filterMap.mp he
    · cases hsnd
    obtain ⟨⟨_ | _ | c', x'⟩, he₀, hfst⟩ := List.mem_filterMap.mp he₁
    · cases hfst
    · cases hfst
    cases hfst
    cases hsnd
    exact hlog _ he₀
  · rintro (q | q | q) st - y hy
    · replace hy : y ∈ support
        (((side.prod (.cached keyed)).withImports.impl (.inl q)).run st) := hy
      simp only [add_apply_inl, QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
        QueryImpl.liftTarget_apply, QueryImpl.id'_apply, StateT.run_monadLift, monadLift_self,
        bind_pure_comp, MonadAttach.support_map, support_liftM, OracleQuery.input_query,
        OracleQuery.cont_query, Set.range_id, Set.image_univ, Set.mem_range] at hy
      obtain ⟨a, rfl⟩ := hy
      exact ⟨trivial, trivial, fun _ h => h⟩
    · replace hy : y ∈ support
        (((side.prod (.cached keyed)).withImports.impl (.inr (.inl q))).run st) := hy
      simp only [add_apply_inr, add_apply_inl, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
        QueryImpl.parallelStateT_apply, StateT.run_mk, MonadAttach.support_map, Set.mem_image,
        MonadAttach.mem_support, Prod.exists, Prod.map_apply, id_eq] at hy
      obtain ⟨a, b, -, rfl⟩ := hy
      exact ⟨trivial, trivial, fun e h => by rcases e with ⟨_ | _ | c, x⟩ <;> exact h⟩
    · replace hy : y ∈ support
        (((side.prod (.cached keyed)).withImports.impl (.inr (.inr q))).run st) := hy
      simp only [add_apply_inr, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
        QueryImpl.parallelStateT_apply, StateT.run_mk, MonadAttach.support_map, Set.mem_image,
        MonadAttach.mem_support, Prod.exists, Prod.map_apply, id_eq] at hy
      obtain ⟨a, b, hab, rfl⟩ := hy
      refine ⟨trivial, QueryImpl.withCaching_run_caches uniformSampleImpl q st.2 (a, b) hab,
        fun e he' => ?_⟩
      rcases e with ⟨_ | _ | c, x⟩
      · trivial
      · trivial
      · exact QueryImpl.withCaching_cache_le uniformSampleImpl q st.2 (a, b) hab he'

end StatefulOracle
