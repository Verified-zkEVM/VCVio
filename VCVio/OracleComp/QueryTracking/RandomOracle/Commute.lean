/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic

/-!
# Commuting queries to a cached handler

Queries to a handler `so : QueryImpl spec₀ (OracleComp spec)` cached by `QueryImpl.withCaching`
commute in distribution, under answer measures `OracleSpec.AnswerMeasure spec` with countable answer
types. Running a query to `so.withCaching` before or after another query or a whole computation run
against the same handler, or two whole computations in either order, gives the same joint
distribution of answers, outputs and final cache. A repeated index is answered from the cache, so
the cache must be threaded through both orders. The statements therefore quantify over every
continuation of the answers and the final cache. In any lawful monad, queries at distinct points
none of which is cached are answered by calls of the handler at those points.

The lazy random oracle `OracleSpec.randomOracle = uniformSampleImpl.withCaching` is the uniform
case. Its queries at distinct uncached points are answered with independent uniform values and
change the cache only at those points.

DeepMind's `Computational/Proofs/GameHop/Swap.lean` at commit `808b4b7` is the source of the
statement of `QueryImpl.evalDist_withCaching_run_bind_run_swap`: its evalDist_evalCache_comm states
the swap for an association-list cache, up to equal lookups, with one sampler for every key. The
other general theorems of this file have no counterpart there.

## Main statements

- `QueryImpl.evalDist_withCaching_run_bind_run_swap`: two queries to a cached handler commute.
- `QueryImpl.evalDist_withCaching_run_bind_simulateQ_run_swap`: a query to a cached handler
  commutes with every computation run against the same handler.
- `QueryImpl.evalDist_simulateQ_withCaching_run_bind_simulateQ_run_swap`: two computations run
  against the same cached handler commute.
- `QueryImpl.evalDist_simulateQ_withCaching_queryAll_run_bind_of_perm`: querying a cached handler
  at the indices of a list depends, through the final cache, only on the list up to permutation.
- `QueryImpl.fst_map_withCaching_run_list_mapM_of_fresh`: querying a cached handler at distinct
  uncached points answers with the handler's calls at those points.
- `randomOracle.evalDist_run_bind_run_swap`, `randomOracle.evalDist_run_bind_simulateQ_run_swap`,
  `randomOracle.evalDist_simulateQ_run_bind_simulateQ_run_swap`,
  `randomOracle.evalDist_simulateQ_queryAll_run_bind_of_perm`: the four statements above for the
  lazy random oracle.
- `randomOracle.fst_map_run_list_mapM_of_fresh`: querying the lazy random function oracle at
  distinct uncached points answers with independent uniform values, and
  `randomOracle.run_list_mapM_apply_of_forall_ne`: it changes the cache only at those points.
-/

public section

open OracleComp OracleSpec MeasureTheory

universe u v

namespace QueryImpl

section evalDist

variable {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec.{0, 0} ι₀}
  {ι : Type u} {spec : OracleSpec.{u, 0} ι} [∀ t, Countable (spec.Range t)]
  [OracleSpec.AnswerMeasure spec] (so : QueryImpl spec₀ (OracleComp spec))

/-- Two queries to the cached handler `so.withCaching` commute: their answers and the final cache
have the same joint distribution in either order. The handler `so` answers in `OracleComp spec`,
whose answers are distributed by `OracleSpec.AnswerMeasure spec` and have countable types. -/
theorem evalDist_withCaching_run_bind_run_swap {γ : Type} [MeasurableSpace γ] (t t' : ι₀)
    (cache : spec₀.QueryCache)
    (f : spec₀.Range t → spec₀.Range t' → spec₀.QueryCache → OracleComp spec γ) :
    𝒟[(so.withCaching t).run cache >>= fun z ↦
        (so.withCaching t').run z.2 >>= fun y ↦ f z.1 y.1 y.2] =
      𝒟[(so.withCaching t').run cache >>= fun y ↦
        (so.withCaching t).run y.2 >>= fun z ↦ f z.1 y.1 z.2] := by
  by_cases htt : t = t'
  · subst htt
    calc _ = 𝒟[(so.withCaching t).run cache >>= fun z ↦ f z.1 z.1 z.2] :=
          evalDist_bind_congr_of_support _ _ _ fun z hz ↦ by
            rw [withCaching_run_of_mem_support so hz, pure_bind]
      _ = _ := evalDist_bind_congr_of_support _ _ _ fun z hz ↦ by
            rw [withCaching_run_of_mem_support so hz, pure_bind]
  cases ht : cache t with
  | some v =>
    calc _ = 𝒟[(so.withCaching t').run cache >>= fun y ↦ f v y.1 y.2] := by
          rw [withCaching_run_some _ ht, pure_bind]
      _ = _ := evalDist_bind_congr_of_support _ _ _ fun z hz ↦ by
            rw [withCaching_run_some _ (withCaching_cache_le _ _ _ _ hz ht), pure_bind]
  | none =>
    cases ht' : cache t' with
    | some v' =>
      calc _ = 𝒟[(so.withCaching t).run cache >>= fun z ↦ f z.1 v' z.2] :=
            evalDist_bind_congr_of_support _ _ _ fun z hz ↦ by
              rw [withCaching_run_some _ (withCaching_cache_le _ _ _ _ hz ht'), pure_bind]
        _ = _ := by rw [withCaching_run_some _ ht', pure_bind]
    | none =>
      have h₁ : ∀ u, (cache.cacheQuery t u) t' = none := fun u ↦
        (QueryCache.cacheQuery_of_ne _ _ (Ne.symm htt)).trans ht'
      have h₂ : ∀ u', (cache.cacheQuery t' u') t = none := fun u' ↦
        (QueryCache.cacheQuery_of_ne _ _ htt).trans ht
      simp only [withCaching_run_none _ ht, withCaching_run_none _ ht',
        withCaching_run_none _ (h₁ _), withCaching_run_none _ (h₂ _), bind_map_left]
      rw [OracleComp.evalDist_bind_bind_swap]
      simp only [QueryCache.cacheQuery_comm _ htt]

/-- A query to the cached handler `so.withCaching` commutes with any computation run against the
same handler: the answer, the computation's output and the final cache have the same joint
distribution in either order. The handler `so` answers in `OracleComp spec`, whose answers are
distributed by `OracleSpec.AnswerMeasure spec` and have countable types. -/
theorem evalDist_withCaching_run_bind_simulateQ_run_swap {α γ : Type} [MeasurableSpace γ]
    (t : ι₀) (oa : OracleComp spec₀ α) (cache : spec₀.QueryCache)
    (f : spec₀.Range t → α → spec₀.QueryCache → OracleComp spec γ) :
    𝒟[(so.withCaching t).run cache >>= fun z ↦
        (simulateQ so.withCaching oa).run z.2 >>= fun w ↦ f z.1 w.1 w.2] =
      𝒟[(simulateQ so.withCaching oa).run cache >>= fun w ↦
        (so.withCaching t).run w.2 >>= fun z ↦ f z.1 w.1 z.2] := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t' k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rw [evalDist_withCaching_run_bind_run_swap so t t' cache fun u u' c ↦
      (simulateQ so.withCaching (k u')).run c >>= fun w ↦ f u w.1 w.2]
    exact evalDist_bind_congr _ _ _ fun y ↦ ih y.1 y.2

/-- Two computations run against the same cached handler `so.withCaching` commute: their outputs
and the final cache have the same joint distribution in either order. The handler `so` answers in
`OracleComp spec`, whose answers are distributed by `OracleSpec.AnswerMeasure spec` and have
countable types. -/
theorem evalDist_simulateQ_withCaching_run_bind_simulateQ_run_swap {α β γ : Type}
    [MeasurableSpace γ] (oa : OracleComp spec₀ α) (ob : OracleComp spec₀ β)
    (cache : spec₀.QueryCache) (f : α → β → spec₀.QueryCache → OracleComp spec γ) :
    𝒟[(simulateQ so.withCaching oa).run cache >>= fun w ↦
        (simulateQ so.withCaching ob).run w.2 >>= fun v ↦ f w.1 v.1 v.2] =
      𝒟[(simulateQ so.withCaching ob).run cache >>= fun v ↦
        (simulateQ so.withCaching oa).run v.2 >>= fun w ↦ f w.1 v.1 w.2] := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rw [← evalDist_withCaching_run_bind_simulateQ_run_swap so t ob cache fun u b c ↦
      (simulateQ so.withCaching (k u)).run c >>= fun w ↦ f w.1 b w.2]
    exact evalDist_bind_congr _ _ _ fun z ↦ ih z.1 z.2

/-- Querying the cached handler `so.withCaching` at the indices of a list leaves a final cache
whose distribution is unchanged when the list is permuted. The handler `so` answers in
`OracleComp spec`, whose answers are distributed by `OracleSpec.AnswerMeasure spec` and have
countable types. -/
theorem evalDist_simulateQ_withCaching_queryAll_run_bind_of_perm {γ : Type} [MeasurableSpace γ]
    {ts ts' : List ι₀} (h : ts.Perm ts') (cache : spec₀.QueryCache)
    (f : spec₀.QueryCache → OracleComp spec γ) :
    𝒟[(simulateQ so.withCaching (spec₀.queryAll ts)).run cache >>= fun w ↦ f w.2] =
      𝒟[(simulateQ so.withCaching (spec₀.queryAll ts')).run cache >>= fun w ↦ f w.2] := by
  induction h generalizing cache with
  | nil => rfl
  | cons t _ ih =>
    simp only [queryAll_cons, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    exact evalDist_bind_congr _ _ _ fun z ↦ ih z.2
  | swap t t' ts =>
    simp only [queryAll_cons, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    exact evalDist_withCaching_run_bind_run_swap so t' t cache fun _ _ c ↦
      (simulateQ so.withCaching (spec₀.queryAll ts)).run c >>= fun w ↦ f w.2
  | trans _ _ ih₁ ih₂ => exact (ih₁ cache).trans (ih₂ cache)

end evalDist

section fresh

variable {D R : Type} [DecidableEq D] {m : Type → Type v} [Monad m] [LawfulMonad m]

/-- Querying the cached handler `so.withCaching` at distinct points `f x`, for `x` in a list, none
of them cached, answers with the calls `so (f x)` in the order of the list. The equality holds
between programs in any lawful monad `m`. -/
theorem fst_map_withCaching_run_list_mapM_of_fresh (so : QueryImpl (D →ₒ R) m) {α : Type}
    (f : α → D) (xs : List α) (hnd : (xs.map f).Nodup) (cache : (D →ₒ R).QueryCache)
    (hfresh : ∀ x ∈ xs, cache (f x) = none) :
    Prod.fst <$> (xs.mapM fun x => so.withCaching (f x)).run cache =
      xs.mapM fun x => so (f x) := by
  induction xs generalizing cache with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mapM_cons, StateT.run_bind,
      withCaching_run_none so (hfresh x List.mem_cons_self), bind_map_left, map_bind]
    refine bind_congr fun u => ?_
    have hf : ∀ y ∈ xs, (cache.cacheQuery (f x) u) (f y) = none := fun y hy =>
      (QueryCache.cacheQuery_of_ne _ _ (ne_of_mem_of_not_mem (List.mem_map_of_mem hy) hnd.1)).trans
        (hfresh y (List.mem_cons_of_mem _ hy))
    rw [← ih hnd.2 _ hf]
    simp only [bind_map_left, StateT.run_pure, map_pure]

end fresh

end QueryImpl

namespace randomOracle

variable {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec.{0, 0} ι₀}
  [∀ t : spec₀.Domain, SampleableType (spec₀.Range t)]

/-- Two queries to the lazy random oracle commute: their answers and the final cache have the
same joint distribution in either order. -/
theorem evalDist_run_bind_run_swap {γ : Type} [MeasurableSpace γ] (t t' : ι₀)
    (cache : spec₀.QueryCache)
    (f : spec₀.Range t → spec₀.Range t' → spec₀.QueryCache → ProbComp γ) :
    𝒟[(spec₀.randomOracle t).run cache >>= fun z ↦
        (spec₀.randomOracle t').run z.2 >>= fun y ↦ f z.1 y.1 y.2] =
      𝒟[(spec₀.randomOracle t').run cache >>= fun y ↦
        (spec₀.randomOracle t).run y.2 >>= fun z ↦ f z.1 y.1 z.2] :=
  QueryImpl.evalDist_withCaching_run_bind_run_swap uniformSampleImpl t t' cache f

/-- A query to the lazy random oracle commutes with any computation run against the same
oracle: the answer, the computation's output and the final cache have the same joint
distribution in either order. -/
theorem evalDist_run_bind_simulateQ_run_swap {α γ : Type} [MeasurableSpace γ] (t : ι₀)
    (oa : OracleComp spec₀ α) (cache : spec₀.QueryCache)
    (f : spec₀.Range t → α → spec₀.QueryCache → ProbComp γ) :
    𝒟[(spec₀.randomOracle t).run cache >>= fun z ↦
        (simulateQ spec₀.randomOracle oa).run z.2 >>= fun w ↦ f z.1 w.1 w.2] =
      𝒟[(simulateQ spec₀.randomOracle oa).run cache >>= fun w ↦
        (spec₀.randomOracle t).run w.2 >>= fun z ↦ f z.1 w.1 z.2] :=
  QueryImpl.evalDist_withCaching_run_bind_simulateQ_run_swap uniformSampleImpl t oa cache f

/-- Two computations run against the same lazy random oracle commute: their outputs and the
final cache have the same joint distribution in either order. -/
theorem evalDist_simulateQ_run_bind_simulateQ_run_swap {α β γ : Type} [MeasurableSpace γ]
    (oa : OracleComp spec₀ α) (ob : OracleComp spec₀ β) (cache : spec₀.QueryCache)
    (f : α → β → spec₀.QueryCache → ProbComp γ) :
    𝒟[(simulateQ spec₀.randomOracle oa).run cache >>= fun w ↦
        (simulateQ spec₀.randomOracle ob).run w.2 >>= fun v ↦ f w.1 v.1 v.2] =
      𝒟[(simulateQ spec₀.randomOracle ob).run cache >>= fun v ↦
        (simulateQ spec₀.randomOracle oa).run v.2 >>= fun w ↦ f w.1 v.1 w.2] :=
  QueryImpl.evalDist_simulateQ_withCaching_run_bind_simulateQ_run_swap uniformSampleImpl oa ob
    cache f

/-- Querying the lazy random oracle at the indices of a list leaves a final cache whose
distribution is unchanged when the list is permuted. -/
theorem evalDist_simulateQ_queryAll_run_bind_of_perm {γ : Type} [MeasurableSpace γ]
    {ts ts' : List ι₀} (h : ts.Perm ts') (cache : spec₀.QueryCache)
    (f : spec₀.QueryCache → ProbComp γ) :
    𝒟[(simulateQ spec₀.randomOracle (spec₀.queryAll ts)).run cache >>= fun w ↦ f w.2] =
      𝒟[(simulateQ spec₀.randomOracle (spec₀.queryAll ts')).run cache >>= fun w ↦ f w.2] :=
  QueryImpl.evalDist_simulateQ_withCaching_queryAll_run_bind_of_perm uniformSampleImpl h cache f

/-- A query to the lazy random oracle at `s` leaves the cache unchanged at every other index. -/
theorem run_apply_of_ne {s t : ι₀} (hst : s ≠ t) (cache : spec₀.QueryCache)
    {z : spec₀.Range s × spec₀.QueryCache} (hz : z ∈ support ((spec₀.randomOracle s).run cache)) :
    z.2 t = cache t := by
  rw [QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl hz]
  exact QueryCache.cacheQuery_of_ne _ _ hst.symm

end randomOracle

namespace randomOracle

variable {D R : Type} [DecidableEq D] [SampleableType R]

/-- Querying the lazy random function oracle at the points `f x`, for `x` in a list, leaves the
cache unchanged at every point that is none of them. -/
theorem run_list_mapM_apply_of_forall_ne {α : Type} (f : α → D) (xs : List α) {t : D}
    (ht : ∀ x ∈ xs, f x ≠ t) (cache : (D →ₒ R).QueryCache) {z : List R × (D →ₒ R).QueryCache}
    (hz : z ∈ support ((xs.mapM fun x => (D →ₒ R).randomOracle (f x)).run cache)) :
    z.2 t = cache t := by
  induction xs generalizing cache z with
  | nil => simp_all
  | cons x xs ih =>
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    rw [ih (fun y hy => ht y (List.mem_cons_of_mem _ hy)) a.2 hb]
    exact run_apply_of_ne (ht x List.mem_cons_self) cache ha

/-- **Fresh distinct points of the lazy random function oracle are independent and uniform.**
Querying it at distinct points `f x`, for `x` in a list, none of them cached, answers with
independent uniform values. -/
theorem fst_map_run_list_mapM_of_fresh {α : Type} (f : α → D) (xs : List α)
    (hnd : (xs.map f).Nodup) (cache : (D →ₒ R).QueryCache)
    (hfresh : ∀ x ∈ xs, cache (f x) = none) :
    Prod.fst <$> (xs.mapM fun x => (D →ₒ R).randomOracle (f x)).run cache =
      xs.mapM fun _ => ($ᵗ R : ProbComp R) :=
  QueryImpl.fst_map_withCaching_run_list_mapM_of_fresh uniformSampleImpl f xs hnd cache hfresh

end randomOracle
