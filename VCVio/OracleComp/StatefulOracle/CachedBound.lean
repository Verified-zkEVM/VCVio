/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

module
public import VCVio.OracleComp.StatefulOracle.Stages
public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedFreshQueryInfinite
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer
public import VCVio.OracleComp.QueryTracking.RandomOracle.LoggedRun
public import VCVio.OracleComp.QueryTracking.CostModel.Simulation
import VCVio.OracleComp.MapLens

/-!
# Bad answers from a cached oracle

`inlineSide side program st` answers the side queries of a three-slot program with import queries
and threads the side state, which leaves a program over the imports and the keyed oracle. Running
it against `oracle.withImports.impl` is running the original program against
`(side.prod oracle).withImports.impl` (`run_inlineSide`). Inlining keeps a bound on the keyed
queries (`isQueryBoundP_inlineSide`) and a weighted bound in which side queries cost nothing
(`worstCaseCostBound_inlineSide`). So the random-oracle bounds for programs over `unifSpec + keyed`
apply to the key cache of a three-slot experiment:

* `prEvent_cached_le_of_bad_queries` instantiates the weighted bad-query bound
  `OracleComp.prEvent_randomOracle_le_of_worstCaseCostBound`;
* `prEvent_finalCache_hasBadAnswer_le` instantiates the bad-answer bound
  `OracleComp.prEvent_run_hasBadAnswer_le`.

A fixed-table run keeps its cache in agreement with the table (`fixedTable_agrees`).
-/

public section

namespace StatefulOracle

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

variable {ν ι D α : Type} {I : OracleSpec ν} {ambient : OracleSpec ι} {keyed : OracleSpec D}

/-- Handle side queries with import queries and forward the original import and keyed queries. -/
@[expose, simps -isSimp] def inlineSideImpl (side : StatefulOracle I ambient) :
    QueryImpl (I + (ambient + keyed))
      (StateT side.State (OracleComp (I + keyed))) where
  toFun
    | .inl n => liftM (liftM ((I + keyed).query (.inl n)) :
        OracleComp (I + keyed) _)
    | .inr (.inl q) => fun st => liftComp ((side.impl q).run st) (I + keyed)
    | .inr (.inr q) => liftM (liftM ((I + keyed).query (.inr q)) :
        OracleComp (I + keyed) _)

/-- Run side queries as import queries and thread the side state through the program. -/
@[expose] def inlineSide (side : StatefulOracle I ambient)
    (program : OracleComp (I + (ambient + keyed)) α) (st : side.State) :
    OracleComp (I + keyed) (α × side.State) :=
  (simulateQ (inlineSideImpl side) program).run st

/-- Inlining the side preserves a query bound that counts every keyed query. -/
theorem isQueryBoundP_inlineSide (side : StatefulOracle I ambient)
    (program : OracleComp (I + (ambient + keyed)) α) (st : side.State)
    {counts : ν ⊕ (ι ⊕ D) → Prop} [DecidablePred counts]
    (hcounts : ∀ key, counts (.inr (.inr key))) {Q : ℕ}
    (hQ : IsQueryBoundP program counts Q) :
    IsQueryBoundP (inlineSide side program st) (fun t => t.isRight = true) Q := by
  apply hQ.simulateQ_run_StateT_of_step (impl := inlineSideImpl side) _ st
  rintro (n | w | key) state
  · change IsQueryBoundP
      ((fun u : I n => (u, state)) <$> liftM ((I + keyed).query (.inl n)))
      _ _
    simp
  · change IsQueryBoundP (liftComp ((side.impl w).run state) (I + keyed)) _ _
    rw [liftComp_add_left_eq_mapLens, isQueryBoundP_mapLens_iff _ (fun _ => Function.surjective_id)]
    simp
  · change IsQueryBoundP
      ((fun u : keyed key => (u, state)) <$> liftM ((I + keyed).query (.inr key)))
      _ _
    simp [hcounts key]

/-- Inlining the side keeps a weighted bound in which imports and side queries cost nothing. -/
theorem worstCaseCostBound_inlineSide (side : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (error : D → ℝ≥0∞)
    (st : side.State) {B : ℝ≥0∞}
    (hbound : WorstCaseCostBound program
      ⟨Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) error)⟩ B) :
    WorstCaseCostBound (inlineSide side program st) ⟨Sum.elim (fun _ => 0) error⟩ B := by
  refine hbound.simulateQ_run (inlineSideImpl side) (fun t state => ?_) st
  rcases t with n | w | t
  · change WorstCaseCostBound
      ((fun u : Fin (n + 1) => (u, state)) <$> liftM ((unifSpec + keyed).query (.inl n)))
      ⟨Sum.elim (fun _ => 0) error⟩ 0
    exact (worstCaseCostBound_map_iff _ _ _ _).mpr
      (worstCaseCostBound_query (spec := unifSpec + keyed) (.inl n) _)
  · exact worstCaseCostBound_liftComp_add_left _ (fun _ => rfl) ((side.impl w).run state)
  · change WorstCaseCostBound
      ((fun u : keyed t => (u, state)) <$> liftM ((unifSpec + keyed).query (.inr t)))
      ⟨Sum.elim (fun _ => 0) error⟩ (error t)
    exact (worstCaseCostBound_map_iff _ _ _ _).mpr
      (worstCaseCostBound_query (spec := unifSpec + keyed) (.inr t) _)

/-- Running the remaining queries after inlining the side has the same joint law as running the
product oracle. -/
theorem run_inlineSide (side : StatefulOracle I ambient) (oracle : StatefulOracle I keyed)
    (program : OracleComp (I + (ambient + keyed)) α) (st : side.State) (cache : oracle.State) :
    (fun z : (α × side.State) × oracle.State => (z.1.1, z.1.2, z.2)) <$>
      (simulateQ oracle.withImports.impl (inlineSide side program st)).run cache =
      (simulateQ (side.prod oracle).withImports.impl program).run (st, cache) := by
  have linked : QueryImpl.Stateful.link (inlineSideImpl side) oracle.withImports.impl =
      (side.prod oracle).withImports.impl := by
    apply QueryImpl.ext
    intro t
    apply StateT.ext
    rintro ⟨s, c⟩
    rw [QueryImpl.Stateful.link_impl_apply_run]
    rcases t with n | w | q
    · change _ = (fun x : I n => (x, s, c)) <$> (liftM (I.query n) : OracleComp I _)
      simp [inlineSideImpl, StateT.run_map, Functor.map_map,
        QueryImpl.Stateful.Frame.linkReshape, QueryImpl.Stateful.Frame.prod]
    · change _ <$> (simulateQ oracle.withImports.impl
          (liftComp ((side.impl w).run s) (I + keyed))).run c =
        (fun z => (z.1, z.2, c)) <$> (side.impl w).run s
      rw [show oracle.withImports.impl = I.passthrough + oracle.impl from rfl,
        QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget,
        simulateQ_id', liftM_run_StateT]
      simp only [bind_pure_comp, Functor.map_map]
      rfl
    · change _ = (fun z : keyed q × oracle.State => (z.1, s, z.2)) <$> (oracle.impl q).run c
      simp [inlineSideImpl, StateT.run_map, Functor.map_map,
        QueryImpl.Stateful.Frame.linkReshape, QueryImpl.Stateful.Frame.prod]
  have h := QueryImpl.Stateful.simulateQ_link_run (inlineSideImpl side) oracle.withImports.impl
    program st cache
  rw [linked] at h
  exact h.symm

variable [DecidableEq D]

/-- A fixed-table run keeps the key cache in agreement with the table. -/
theorem fixedTable_agrees (side : StatefulOracle I ambient) (g : ∀ t, keyed t)
    (program : OracleComp (I + (ambient + keyed)) α) (state : side.State × keyed.QueryCache)
    (hstate : state.2.AgreesWithFn (QueryImpl.ofFn g)) {z : α × (side.State × keyed.QueryCache)}
    (hz : z ∈ support
      ((simulateQ (side.prod (.fixedTable keyed g)).withImports.impl program).run state)) :
    z.2.2.AgreesWithFn (QueryImpl.ofFn g) := by
  refine simulateQ_run_preservesInv _ (fun s => s.2.AgreesWithFn (QueryImpl.ofFn g)) ?_
    program state hstate z hz
  rintro (n | w | t) st hst y hy
  · simp only [add_apply_inl, QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
      QueryImpl.liftTarget_apply, QueryImpl.id'_apply, StateT.run_monadLift, monadLift_self,
      bind_pure_comp, MonadAttach.support_map, support_liftM, OracleQuery.input_query,
      OracleQuery.cont_query, Set.range_id, Set.image_univ, Set.mem_range] at hy
    obtain ⟨_, rfl⟩ := hy
    exact hst
  · simp only [add_apply_inr, add_apply_inl, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
      QueryImpl.parallelStateT_apply, StateT.run_mk, MonadAttach.support_map, Set.mem_image,
      MonadAttach.mem_support, Prod.exists, Prod.map_apply, id_eq] at hy
    obtain ⟨a, b, -, rfl⟩ := hy
    exact hst
  · simp only [add_apply_inr, QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
      QueryImpl.parallelStateT_apply, StateT.run_mk, MonadAttach.support_map, Set.mem_image,
      Prod.exists, Prod.map_apply, id_eq] at hy
    obtain ⟨a, b, hab, rfl⟩ := hy
    refine QueryImpl.PreservesInv.withCaching_agreesWithFn _ (QueryImpl.ofFn g)
      (fun t u hu => ?_) t st.2 hst (a, b) hab
    change u ∈ support (pure (g t) : OracleComp I _) at hu
    simpa using hu

variable [∀ t, SampleableType (keyed t)]

/-- Bound a cached experiment by the total weight of its keyed queries. For each fixed table,
each execution from a possible initial side state that satisfies the event must exhibit a bad key
in the final cache. The bound is
`OracleComp.prEvent_randomOracle_le_of_worstCaseCostBound` for the program with its side inlined.
Coin and side queries carry no weight. -/
theorem prEvent_cached_le_of_bad_queries (side : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (error : D → ℝ≥0∞)
    (B : ℝ≥0∞)
    (hbound : WorstCaseCostBound program
      ⟨Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) error)⟩ B)
    (event : α → Prop) (bad : D → (∀ q, keyed q) → Prop)
    (hbad : ∀ t g, Pr{let u ← $ᵗ (keyed t)}[bad t (Function.update g t u)] ≤ error t)
    (htrace : ∀ st ∈ support side.init, ∀ g (z : α × side.State × keyed.QueryCache),
      z ∈ support ((simulateQ (side.prod (.fixedTable keyed g)).withImports.impl program).run
        (st, (∅ : keyed.QueryCache))) → event z.1 → ∃ t, z.2.2 t ≠ none ∧ bad t g) :
    Pr{let z ← (side.prod (.cached keyed)).experiment program}[event z] ≤ B := by
  have law (oracle : StatefulOracle unifSpec keyed) (st : side.State) (cache : oracle.State) :
      (fun z : ((α × side.State) × QueryLog keyed) × oracle.State =>
        (z.1.1.1, z.1.1.2, z.2)) <$>
        (((simulateQ (unifSpec.passthrough + oracle.impl.withLogging)
          (inlineSide side program st)).run).run cache) =
        (simulateQ (side.prod oracle).withImports.impl program).run (st, cache) := by
    rw [← run_inlineSide side oracle, ← map_run_simulateQ_passthrough_add_withLogging,
      Functor.map_map]
  change Pr{let z ← ((side.init >>= fun st => pure (st, (∅ : keyed.QueryCache))) >>=
    fun init => (simulateQ (side.prod (.cached keyed)).withImports.impl program).run' init)}[
      event z] ≤ B
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun st hst => ?_
  have hlaw := law (.cached keyed) st (∅ : keyed.QueryCache)
  change _ <$> randomOracleLoggedRun (inlineSide side program st) = _ at hlaw
  rw [StateT.run'_eq, ← hlaw, Functor.map_map, prEvent_map]
  refine prEvent_randomOracle_le_of_worstCaseCostBound (inlineSide side program st)
    (event ∘ Prod.fst) bad error B (worstCaseCostBound_inlineSide side program error st hbound)
    (fun g z hz he => ?_) hbad
  have hfix := law (.fixedTable keyed g) st (∅ : keyed.QueryCache)
  change _ <$> fixedTableLoggedRun (inlineSide side program st) g ∅ = _ at hfix
  have hz' : (z.1.1.1, z.1.1.2, z.2) ∈ support
      ((simulateQ (side.prod (.fixedTable keyed g)).withImports.impl program).run
        (st, (∅ : keyed.QueryCache))) := by
    rw [← hfix, support_map]
    exact Set.mem_image_of_mem _ hz
  obtain ⟨t, ht, hb⟩ := htrace st hst g _ hz' he
  exact ⟨t, (cache_ne_none_or_mem_freshKeysOfLog_of_mem_support_fixedTableLoggedRun g _ ∅ hz t
    ht).resolve_left (by simp), hb⟩

/-- Bound the probability that the final key cache contains a bad answer by `Q * ⨆ t, ε t`. The
program makes at most `Q` keyed queries, and `ε t` bounds the probability of a bad uniform answer
at `t`. The bound is `OracleComp.prEvent_run_hasBadAnswer_le` for the program with its side
inlined. -/
theorem prEvent_finalCache_hasBadAnswer_le (side : StatefulOracle unifSpec ambient)
    (bad : (t : D) → keyed t → Prop) (ε : D → ℝ≥0∞)
    (hbad : ∀ t, Pr{let u ← ($ᵗ keyed t : ProbComp (keyed t))}[bad t u] ≤ ε t)
    {counts : ℕ ⊕ (ι ⊕ D) → Prop} [DecidablePred counts]
    (hcounts : ∀ t, counts (.inr (.inr t)))
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (Q : ℕ)
    (hQ : IsQueryBoundP program counts Q) :
    Pr{let z ← (side.prod (.cached keyed)).experimentWithState program}[
      z.2.2.HasBadAnswer bad] ≤ Q * ⨆ t, ε t := by
  change Pr{let z ← ((side.init >>= fun st => pure (st, (∅ : keyed.QueryCache))) >>=
    fun init => (simulateQ (side.prod (.cached keyed)).withImports.impl program).run init)}[
      z.2.2.HasBadAnswer bad] ≤ _
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun st => ?_
  rw [← run_inlineSide side (.cached keyed) program st (∅ : keyed.QueryCache), prEvent_map]
  exact prEvent_run_hasBadAnswer_le bad ε hbad (inlineSide side program st)
    (isQueryBoundP_inlineSide side program st hcounts hQ)

end StatefulOracle
