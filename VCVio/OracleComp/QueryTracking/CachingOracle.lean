/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.QueryTracking.Structures
public import VCVio.OracleComp.SimSemantics.QueryImpl.Constructions.Core
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Caching Oracle Queries

This file defines the handler transformer `QueryImpl.withCaching` and the caching oracle
`OracleSpec.cachingOracle`. Given a handler `so : QueryImpl spec m`, the handler `so.withCaching`
keeps a cache of type `spec.QueryCache` in a `StateT` layer over `m`. On a query `t` it looks `t`
up in the cache. On a hit it returns the cached answer without calling `so`. On a miss it calls
`so t`, caches the answer, and returns it. Within one run, every query at the same input gets the
same answer.

Applying the transformer to the forwarding handler `QueryImpl.id' spec`, which answers each
query by making it, gives `OracleSpec.cachingOracle`: it runs a computation against its own
oracles and answers repeated queries from the cache. Run it as
`(simulateQ spec.cachingOracle oa).run ∅`. Applying the transformer to `uniformSampleImpl` gives
the lazily sampled random oracle `OracleSpec.randomOracle = uniformSampleImpl.withCaching`
(in `RandomOracle/Basic.lean`).

`QueryImpl.withCachingAux` caches like `withCaching` and also threads an auxiliary state that the
caller updates on hits and misses. `QueryImpl.withCachingTraceAppend` (in
`CachingLoggingOracle.lean`) is built from it.

## Main definitions

* `QueryImpl.withCaching`: the handler transformer that answers repeated queries from a
  `spec.QueryCache` and forwards new queries to the base handler.
* `QueryImpl.withCachingAux`: `withCaching` with an extra state component of type `Q`, updated
  by caller-supplied functions `hit` and `miss`.
* `OracleSpec.cachingOracle`: `(QueryImpl.id' spec).withCaching`, which caches the answers of a
  computation's own oracles.
* `OracleSpec.withCacheOverlay`: runs a computation against `cachingOracle` from a given cache
  and discards the final cache.

## Main statements

* `QueryImpl.withCaching_run_some`, `QueryImpl.withCaching_run_none`: one step of
  `so.withCaching` on a cache hit and on a cache miss.
* `QueryImpl.withCaching_run_of_mem_support`: after a step on `t`, a second step on `t` is
  answered from the cache and returns the same answer and cache.
* `QueryImpl.withCaching_run_eq_cacheQuery`: every possible outcome of one step records its
  answer at the queried input and leaves every other cache entry unchanged.
* `cachingOracle.simulateQ_run_simulateQ`: answering the misses of `cachingOracle` with a handler
  `so` is running `so.withCaching`.
* `OracleComp.simulateQ_cachingOracle_cache_le`: a run of `cachingOracle` only extends the cache.
* `QueryImpl.withCachingAux_run_proj_eq`: if `miss` returns the same answers as `base`, dropping
  the auxiliary state from a `withCachingAux` run gives the `base.withCaching` run.
* `QueryImpl.fst_map_run_simulateQ_withCaching_eq_of_allQueriesSatisfy`: if every query of `oa`
  satisfies `P`, a cached run of `oa` has the same output from any two caches that agree at every
  input satisfying `P`. The run does not read the cache outside `P`.
* `OracleComp.IsTotalQueryBound.simulateQ_run_withCaching`, with the variants for
  `IsQueryBoundP` and `IsPerIndexQueryBound`: a query bound on `oa` also bounds
  `(simulateQ so.withCaching oa).run cache` when each `so t` makes at most one query.
* `cachingOracle.isTotalQueryBound_run_simulateQ`, with the variants
  `cachingOracle.isQueryBoundP_run_simulateQ` and
  `cachingOracle.isPerIndexQueryBound_run_simulateQ`: a query bound on `oa` also bounds
  `(simulateQ spec.cachingOracle oa).run cache`.
-/

@[expose] public section

open OracleComp OracleSpec

universe u v w

open scoped OracleSpec.PrimitiveQuery

variable {ι : Type u} [DecidableEq ι] {spec : OracleSpec ι}

namespace QueryImpl

variable {m : Type u → Type v} [Monad m]

/-- Add a query cache to the handler `so`. The handler `so.withCaching` keeps a cache of type
`spec.QueryCache` in a `StateT` layer over `m`. On a query `t` whose answer is cached, it returns
that answer without calling `so`. On a new query, it calls `so t`, caches the answer, and returns
it. Run it as `(simulateQ so.withCaching oa).run cache`.

Its main use is the lazily sampled random oracle
`OracleSpec.randomOracle = uniformSampleImpl.withCaching`. -/
def withCaching (so : QueryImpl spec m) : QueryImpl spec (StateT spec.QueryCache m) where
  toFun t := do match (← get) t with
    | Option.some u => return u
    | Option.none =>
        let u ← so t
        modifyGet fun cache => (u, cache.cacheQuery t u)

@[simp] lemma withCaching_apply (so : QueryImpl spec m) (t : spec.Domain) :
    so.withCaching t = (do match (← get) t with
    | Option.some u => return u
    | Option.none =>
        let u ← so t
        modifyGet fun cache => (u, cache.cacheQuery t u)) := rfl

/-- Cache hit: when `cache t = some u`, one step of `so.withCaching` returns `u` and leaves the
cache unchanged, without calling `so`. -/
lemma withCaching_run_some [LawfulMonad m] (so : QueryImpl spec m) {t : spec.Domain}
    {cache : spec.QueryCache} {u : spec.Range t} (hcache : cache t = some u) :
    (so.withCaching t).run cache = pure (u, cache) := by
  simp [hcache]

/-- Cache miss: when `cache t = none`, one step of `so.withCaching` calls `so t` once and caches
its answer at `t`. -/
lemma withCaching_run_none [LawfulMonad m] (so : QueryImpl spec m) {t : spec.Domain}
    {cache : spec.QueryCache} (hcache : cache t = none) :
    (so.withCaching t).run cache =
      (fun u => (u, cache.cacheQuery t u)) <$> so t := by
  simp [hcache]

/-! ## Caching with auxiliary state -/

section CachingAux

variable {Q : Type w} {m' : Type (max u w) → Type v} [Monad m']

/-- Cache answers like `withCaching` while threading an auxiliary state of type `Q`. The state is
`spec.QueryCache × Q`. On a query `t` whose answer `u` is cached, the handler returns `u` and
replaces the auxiliary state `q` by `hit t u cache q`. On a miss, `miss t cache q` computes the
answer and the next auxiliary state, and the handler caches the answer.

`QueryImpl.withCachingTraceAppend` uses the auxiliary state for a trace of the queries. -/
def withCachingAux
    (hit : (t : spec.Domain) → spec.Range t → spec.QueryCache → Q → Q)
    (miss : (t : spec.Domain) → spec.QueryCache → Q → m' (spec.Range t × Q)) :
    QueryImpl spec (StateT (spec.QueryCache × Q) m') where
  toFun t := StateT.mk fun s =>
    match s with
    | (cache, q) =>
        match cache t with
        | some u => pure (u, (cache, hit t u cache q))
        | none => (fun p : spec.Range t × Q => (p.1, (cache.cacheQuery t p.1, p.2))) <$>
            miss t cache q

@[simp, grind =]
lemma withCachingAux_apply
    (hit : (t : spec.Domain) → spec.Range t → spec.QueryCache → Q → Q)
    (miss : (t : spec.Domain) → spec.QueryCache → Q → m' (spec.Range t × Q))
    (t : spec.Domain) (s : spec.QueryCache × Q) :
    (withCachingAux (spec := spec) hit miss t).run s =
      (match s.1 t with
      | some u => pure (u, (s.1, hit t u s.1 s.2))
      | none =>
          (fun p : spec.Range t × Q => (p.1, (s.1.cacheQuery t p.1, p.2))) <$>
            miss t s.1 s.2) := rfl

end CachingAux

section CacheAuxProjection

variable {Q : Type u}
variable [LawfulMonad m]

/-- If `Prod.fst <$> miss t cache q = base t` for every query, cache, and auxiliary state,
discarding the final auxiliary state gives the same computation of the result and final cache
as `base.withCaching`. For example, a miss handler can record the answer in a log and still
satisfy this equality. -/
theorem withCachingAux_run_proj_eq
    (base : QueryImpl spec m)
    (hit : (t : spec.Domain) → spec.Range t → spec.QueryCache → Q → Q)
    (miss : (t : spec.Domain) → spec.QueryCache → Q → m (spec.Range t × Q))
    (hmiss : ∀ t cache q, Prod.fst <$> miss t cache q = base t)
    {α : Type u} (oa : OracleComp spec α) (cache : spec.QueryCache) (q : Q) :
    Prod.map id Prod.fst <$> (simulateQ (withCachingAux hit miss) oa).run (cache, q) =
      (simulateQ base.withCaching oa).run cache := by
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (impl₁ := withCachingAux hit miss) (impl₂ := base.withCaching)
    (proj := Prod.fst) ?_ oa (cache, q)
  intro t ⟨cache', q'⟩
  cases hcache : cache' t <;> simp [withCachingAux_apply, hcache, ← hmiss t cache' q']

/-- Output-only corollary of `withCachingAux_run_proj_eq`. -/
theorem withCachingAux_run'_eq
    (base : QueryImpl spec m)
    (hit : (t : spec.Domain) → spec.Range t → spec.QueryCache → Q → Q)
    (miss : (t : spec.Domain) → spec.QueryCache → Q → m (spec.Range t × Q))
    (hmiss : ∀ t cache q, Prod.fst <$> miss t cache q = base t)
    {α : Type u} (oa : OracleComp spec α) (cache : spec.QueryCache) (q : Q) :
    (simulateQ (withCachingAux hit miss) oa).run' (cache, q) =
      (simulateQ base.withCaching oa).run' cache := by
  have hmap := congrArg (Prod.fst <$> ·)
    (withCachingAux_run_proj_eq base hit miss hmiss oa cache q)
  simpa only [StateT.run'_eq, Functor.map_map, Function.comp_def, Prod.map, id_eq] using hmap

end CacheAuxProjection

section CachingAuxInvariant

variable {Q : Type w} {m' : Type (max u w) → Type v} [Monad m'] [LawfulMonad m']
  [MonadAttach m'] [ExactMonadAttach m']

/-- One-step invariant preservation for the auxiliary component of `withCachingAux`. -/
theorem withCachingAux_aux_inv_of_mem
    (hit : (t : spec.Domain) → spec.Range t → spec.QueryCache → Q → Q)
    (miss : (t : spec.Domain) → spec.QueryCache → Q → m' (spec.Range t × Q))
    (inv : Q → Prop)
    (hhit : ∀ t u cache q, inv q → inv (hit t u cache q))
    (hmiss : ∀ t cache q, inv q → ∀ p ∈ support (miss t cache q), inv p.2)
    {t : spec.Domain} {cache : spec.QueryCache} {q : Q}
    {z : spec.Range t × spec.QueryCache × Q}
    (hq : inv q) (hz : z ∈ support ((withCachingAux hit miss t).run (cache, q))) :
    inv z.2.2 := by
  rw [withCachingAux_apply] at hz
  cases hcache : cache t with
  | some u =>
      simp only [hcache, support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ hhit t u cache q hq
  | none =>
      simp only [hcache, support_map] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      exact hmiss t cache q hq p hp

end CachingAuxInvariant

/-- A `withCachingAux` handler preserves an invariant on its auxiliary component when both hit and
miss auxiliary updates preserve it. -/
theorem PreservesInv.withCachingAux_aux
    {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec.{0, 0} ι₀} {Q₀ : Type}
    (hit : (t : spec₀.Domain) → spec₀.Range t → spec₀.QueryCache → Q₀ → Q₀)
    (miss : (t : spec₀.Domain) → spec₀.QueryCache → Q₀ → ProbComp (spec₀.Range t × Q₀))
    (inv : Q₀ → Prop)
    (hhit : ∀ t u cache q, inv q → inv (hit t u cache q))
    (hmiss : ∀ t cache q, inv q → ∀ p ∈ support (miss t cache q), inv p.2) :
    QueryImpl.PreservesInv (withCachingAux hit miss)
      (fun s : spec₀.QueryCache × Q₀ => inv s.2) :=
  fun _ _ hq _ hz => withCachingAux_aux_inv_of_mem hit miss inv hhit hmiss hq hz

section CacheMonotonicity

/-- Every outcome in the support of a `withCaching` step preserves all entries of the initial
cache. A hit returns that cache. On a miss, each answer returned by the handler adds the entry
at the queried index. -/
lemma withCaching_cache_le [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    (so : QueryImpl spec m) (t : spec.Domain) (cache₀ : QueryCache spec)
    (z) (hz : z ∈ support ((so.withCaching t).run cache₀)) :
    cache₀ ≤ z.2 := by
  cases ht : cache₀ t with
  | some u =>
    rw [withCaching_run_some so ht, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | none =>
    rw [withCaching_run_none so ht, support_map] at hz
    obtain ⟨v, _, rfl⟩ := hz
    exact QueryCache.le_cacheQuery cache₀ ht

/-- Let `t` be a query, and consider any possible outcome of a `withCaching` step
on `t`. Then the final cache maps `t` to the returned answer. -/
lemma withCaching_run_caches [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    (so : QueryImpl spec m) (t : spec.Domain) (cache₀ : QueryCache spec)
    (z) (hz : z ∈ support ((so.withCaching t).run cache₀)) :
    z.2 t = some z.1 := by
  cases ht : cache₀ t with
  | some u =>
    rw [withCaching_run_some so ht, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ht
  | none =>
    rw [withCaching_run_none so ht, support_map] at hz
    obtain ⟨v, _, rfl⟩ := hz
    exact QueryCache.cacheQuery_self cache₀ t v

/-- A second `withCaching` step on `t` is answered from the cache: from the final cache of any
possible outcome `z` of a step on `t`, a step on `t` returns `z` without calling `so`. -/
lemma withCaching_run_of_mem_support [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    (so : QueryImpl spec m) {t : spec.Domain} {cache₀ : QueryCache spec}
    {z : spec.Range t × QueryCache spec} (hz : z ∈ support ((so.withCaching t).run cache₀)) :
    (so.withCaching t).run z.2 = pure z :=
  withCaching_run_some so (withCaching_run_caches so t cache₀ z hz)

/-- Every possible outcome of a `withCaching` step on `t` records its answer at `t` and leaves
every other entry of the cache unchanged. -/
lemma withCaching_run_eq_cacheQuery [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    (so : QueryImpl spec m) {t : spec.Domain} {cache₀ : QueryCache spec}
    {z : spec.Range t × QueryCache spec} (hz : z ∈ support ((so.withCaching t).run cache₀)) :
    z.2 = cache₀.cacheQuery t z.1 := by
  cases ht : cache₀ t with
  | some u =>
    rw [withCaching_run_some so ht, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine QueryCache.ext fun t' ↦ ?_
    by_cases h : t' = t
    · subst h
      simp [ht]
    · simp [QueryCache.cacheQuery_of_ne _ _ h]
  | none =>
    rw [withCaching_run_none so ht, support_map] at hz
    obtain ⟨v, -, rfl⟩ := hz
    rfl

/-- After a `withCaching` step on `t`, a point is cached exactly when it was cached before the
step or is `t`. -/
lemma withCaching_run_isSome_apply_iff [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    (so : QueryImpl spec m) {t : spec.Domain} {cache₀ : QueryCache spec}
    {z : spec.Range t × QueryCache spec} (hz : z ∈ support ((so.withCaching t).run cache₀))
    (t' : spec.Domain) : (z.2 t').isSome ↔ (cache₀ t').isSome ∨ t' = t := by
  cases ht : cache₀ t with
  | some u =>
    rw [withCaching_run_some so ht, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨Or.inl, ?_⟩
    rintro (h | rfl)
    · exact h
    · rw [ht, Option.isSome_some]
  | none =>
    rw [withCaching_run_none so ht, support_map] at hz
    obtain ⟨v, -, rfl⟩ := hz
    by_cases h : t' = t
    · subst h
      simp only [QueryCache.cacheQuery_self, Option.isSome_some, or_true]
    · simp only [QueryCache.cacheQuery_of_ne _ _ h, h, or_false]

/-- After a `withCaching` step on `t`, the indices of `ts` left uncached are those uncached before
the step, other than `t`. -/
lemma withCaching_run_uncached [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    (so : QueryImpl spec m) {t : spec.Domain} {cache₀ : QueryCache spec}
    {z : spec.Range t × QueryCache spec} (hz : z ∈ support ((so.withCaching t).run cache₀))
    (ts : List spec.Domain) : z.2.uncached ts = (cache₀.uncached ts).erase t := by
  ext t'
  rw [Finset.mem_erase, QueryCache.mem_uncached, QueryCache.mem_uncached,
    ← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none,
    withCaching_run_isSome_apply_iff so hz]
  tauto

section queryAll

variable {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec.{0, 0} ι₀} {m₀ : Type → Type v}
  [Monad m₀] [LawfulMonad m₀] [MonadAttach m₀] [ExactMonadAttach m₀] (so : QueryImpl spec₀ m₀)

/-- Querying `so.withCaching` at each index of `ts` only extends the cache, and caches exactly
the indices cached before or listed in `ts`. -/
lemma withCaching_queryAll_le_and_isSome_iff {ts : List ι₀} {cache₀ : QueryCache spec₀}
    {w : Unit × QueryCache spec₀}
    (hw : w ∈ support ((simulateQ so.withCaching (spec₀.queryAll ts)).run cache₀)) :
    cache₀ ≤ w.2 ∧ ∀ t, (w.2 t).isSome ↔ (cache₀ t).isSome ∨ t ∈ ts := by
  induction ts generalizing cache₀ with
  | nil =>
    simp only [OracleSpec.queryAll_nil, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hw
    subst hw
    simp only [le_rfl, List.not_mem_nil, or_false, implies_true, and_self]
  | cons t ts ih =>
    simp only [OracleSpec.queryAll_cons, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hw
    obtain ⟨y, hy, hw⟩ := hw
    obtain ⟨hle, hiff⟩ := ih hw
    refine ⟨(withCaching_cache_le so _ _ _ hy).trans hle, fun t' ↦ ?_⟩
    rw [hiff, withCaching_run_isSome_apply_iff so hy, List.mem_cons]
    tauto

/-- Querying `so.withCaching` at each index of `ts` leaves the entry of every other index
unchanged. -/
lemma withCaching_queryAll_apply_of_not_mem {ts : List ι₀} {cache₀ : QueryCache spec₀}
    {w : Unit × QueryCache spec₀}
    (hw : w ∈ support ((simulateQ so.withCaching (spec₀.queryAll ts)).run cache₀)) {t : ι₀}
    (ht : t ∉ ts) : w.2 t = cache₀ t := by
  obtain ⟨hle, hiff⟩ := withCaching_queryAll_le_and_isSome_iff so hw
  cases hc : cache₀ t with
  | some v => exact hle hc
  | none => simpa using (hiff t).not.2 (by simp [hc, ht])

/-- After querying `so.withCaching` at each index of `ts`, the indices of `ts ++ [t]` uncached
before are those of `ts`, together with `t` when it is still uncached. -/
lemma withCaching_queryAll_uncached_append_singleton {ts : List ι₀}
    {cache₀ : QueryCache spec₀} {w : Unit × QueryCache spec₀}
    (hw : w ∈ support ((simulateQ so.withCaching (spec₀.queryAll ts)).run cache₀)) (t : ι₀) :
    cache₀.uncached (ts ++ [t]) =
      if (w.2 t).isNone then insert t (cache₀.uncached ts) else cache₀.uncached ts := by
  have ht := (withCaching_queryAll_le_and_isSome_iff so hw).2 t
  ext t'
  rcases eq_or_ne t' t with rfl | h'
  · cases hc : cache₀ t' <;> cases hw' : w.2 t' <;> simp_all [QueryCache.mem_uncached]
  · cases hw' : w.2 t <;> simp [QueryCache.mem_uncached, h']

end queryAll

/-- `withCaching` preserves the invariant `(cache₀ ≤ ·)` (the cache only grows). -/
lemma PreservesInv.withCaching_le {ι₀ : Type} {spec₀ : OracleSpec.{0, 0} ι₀}
    [DecidableEq ι₀]
    (so : QueryImpl spec₀ ProbComp) (cache₀ : QueryCache spec₀) :
    QueryImpl.PreservesInv (so.withCaching) (cache₀ ≤ ·) :=
  fun t cache hle z hz => hle.trans (withCaching_cache_le so t cache z hz)

/-- `so.withCaching` keeps the cache in agreement with `f` when every answer of `so` is the answer
of `f`. -/
lemma PreservesInv.withCaching_agreesWithFn {ι₀ : Type} [DecidableEq ι₀]
    {spec₀ : OracleSpec.{0, 0} ι₀} {n : Type → Type v} [Monad n] [LawfulMonad n] [MonadAttach n]
    [ExactMonadAttach n] (so : QueryImpl spec₀ n) (f : QueryImpl spec₀ Id)
    (hso : ∀ t, ∀ u ∈ support (so t), u = f t) :
    QueryImpl.PreservesInv so.withCaching (·.AgreesWithFn f) := by
  intro t cache hagree z hz
  cases hc : cache t with
  | none =>
    rw [withCaching_run_none so hc, support_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact (QueryCache.agreesWithFn_cacheQuery_iff _ _ _ _ hc).mpr ⟨hagree, (hso t u hu).symm⟩
  | some u =>
    rw [withCaching_run_some so hc, support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ hagree

end CacheMonotonicity

/-! ## Forward query bounds for `withCaching`

A cache hit returns the stored answer without issuing a target query. A miss runs the entire
handler `so t` once and stores its answer. Any total, predicate, or per-index query bound
on `so t` therefore also bounds the cached step. -/

section QueryBound

variable {ι' : Type u} {spec' : OracleSpec ι'}

lemma isQueryBoundP_run_withCaching
    (so : QueryImpl spec (OracleComp spec')) (t : spec.Domain)
    {p : ι' → Prop} [DecidablePred p] {n : ℕ}
    (h : OracleComp.IsQueryBoundP (so t) p n) (cache : spec.QueryCache) :
    OracleComp.IsQueryBoundP ((so.withCaching t).run cache) p n := by
  cases hcache : cache t with
  | none =>
      rw [withCaching_run_none _ hcache]
      exact (OracleComp.isQueryBoundP_map_iff (p := p) _ _ _).mpr h
  | some u =>
      rw [withCaching_run_some _ hcache]
      exact OracleComp.isQueryBoundP_pure _ _ _

lemma isTotalQueryBound_run_withCaching
    (so : QueryImpl spec (OracleComp spec')) (t : spec.Domain) {n : ℕ}
    (h : OracleComp.IsTotalQueryBound (so t) n) (cache : spec.QueryCache) :
    OracleComp.IsTotalQueryBound ((so.withCaching t).run cache) n := by
  cases hcache : cache t with
  | none =>
      rw [withCaching_run_none _ hcache]
      exact (OracleComp.isTotalQueryBound_map_iff _ _ _).mpr h
  | some u =>
      rw [withCaching_run_some _ hcache]
      exact OracleComp.isTotalQueryBound_pure _ _

lemma isPerIndexQueryBound_run_withCaching
    (so : QueryImpl spec (OracleComp spec)) (t : spec.Domain) {qb : ι → ℕ}
    (h : OracleComp.IsPerIndexQueryBound (so t) qb) (cache : spec.QueryCache) :
    OracleComp.IsPerIndexQueryBound ((so.withCaching t).run cache) qb := by
  cases hcache : cache t with
  | none =>
      rw [withCaching_run_none _ hcache]
      exact (OracleComp.isPerIndexQueryBound_map_iff _ _ _).mpr h
  | some u =>
      rw [withCaching_run_some _ hcache]
      exact OracleComp.isPerIndexQueryBound_pure _ _

end QueryBound

end QueryImpl

/-! ### Query bounds for a computation simulated with `withCaching`

A total bound on the source computation carries over when each `so t` makes at most one target
query. For a predicate bound, each source query satisfying `p` may issue at most one target
query satisfying `q`, and other source queries must issue none satisfying `q`. For a per-index
bound, `so t` may query only `t`, at most once. -/

namespace OracleComp

variable {ι : Type u} [DecidableEq ι] {spec : OracleSpec ι}
  {ι' : Type u} {spec' : OracleSpec ι'} {α : Type u}

/-- If `oa` makes at most `n` queries satisfying `p`, each `so t` with `p t` makes at most one
query satisfying `q`, and each `so t` with `¬ p t` makes none, then
`(simulateQ so.withCaching oa).run cache` makes at most `n` queries satisfying `q`. -/
theorem IsQueryBoundP.simulateQ_run_withCaching
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q]
    (so : QueryImpl spec (OracleComp spec'))
    {oa : OracleComp spec α} {n : ℕ}
    (h : IsQueryBoundP oa p n)
    (hstep_p : ∀ t, p t → IsQueryBoundP (so t) q 1)
    (hstep_np : ∀ t, ¬ p t → IsQueryBoundP (so t) q 0)
    (cache : spec.QueryCache) :
    IsQueryBoundP ((simulateQ so.withCaching oa).run cache) q n :=
  IsQueryBoundP.simulateQ_run_of_step h
    (fun t hp => QueryImpl.isQueryBoundP_run_withCaching so t (hstep_p t hp))
    (fun t hnp => QueryImpl.isQueryBoundP_run_withCaching so t (hstep_np t hnp))
    cache

/-- If `oa` makes at most `n` queries and each `so t` makes at most one, then
`(simulateQ so.withCaching oa).run cache` makes at most `n` queries. -/
theorem IsTotalQueryBound.simulateQ_run_withCaching
    (so : QueryImpl spec (OracleComp spec'))
    {oa : OracleComp spec α} {n : ℕ}
    (h : IsTotalQueryBound oa n)
    (hstep : ∀ t, IsTotalQueryBound (so t) 1)
    (cache : spec.QueryCache) :
    IsTotalQueryBound ((simulateQ so.withCaching oa).run cache) n :=
  IsTotalQueryBound.simulateQ_run_of_step h
    (fun t => QueryImpl.isTotalQueryBound_run_withCaching so t (hstep t))
    cache

/-- If `oa` satisfies the per-index query bound `qb` and each `so t` queries only `t`, at most
once, then `(simulateQ so.withCaching oa).run cache` also satisfies `qb`. -/
theorem IsPerIndexQueryBound.simulateQ_run_withCaching
    (so : QueryImpl spec (OracleComp spec))
    {oa : OracleComp spec α} {qb : ι → ℕ}
    (h : IsPerIndexQueryBound oa qb)
    (hstep : ∀ t, IsPerIndexQueryBound (so t) (Function.update 0 t 1))
    (cache : spec.QueryCache) :
    IsPerIndexQueryBound ((simulateQ so.withCaching oa).run cache) qb :=
  IsPerIndexQueryBound.simulateQ_run_of_uniform_step h
    (fun t => QueryImpl.isPerIndexQueryBound_run_withCaching so t (hstep t))
    cache

end OracleComp

/-- The caching oracle for `spec`: `(QueryImpl.id' spec).withCaching`. It keeps a cache of type
`spec.QueryCache`. On a query `t` it returns the cached answer when `t` is cached, and otherwise
makes the query `t` to `spec` and caches the answer. Running
`(simulateQ spec.cachingOracle oa).run ∅` runs `oa` against its own oracles, answers each repeated
query with its first answer, and returns the output with the final cache. -/
@[inline, reducible] def OracleSpec.cachingOracle :
    QueryImpl spec (StateT spec.QueryCache (OracleComp spec)) :=
  (QueryImpl.id' spec).withCaching

namespace cachingOracle

/-- Definitional unfold of `cachingOracle` as caching wrapped around the lifting handler. -/
lemma eq_withCaching :
    (spec.cachingOracle : QueryImpl spec (StateT spec.QueryCache (OracleComp spec))) =
      (QueryImpl.id' spec).withCaching := rfl

lemma apply_eq (t : spec.Domain) : cachingOracle t =
    (do match (← get) t with
      | Option.some u => return u
      | Option.none =>
          let u ← query t
          modifyGet fun cache => (u, cache.cacheQuery t u)) := rfl

/-- Cache hit: `cachingOracle t` returns the stored value without an underlying query. -/
lemma run_some {t : spec.Domain} {cache : spec.QueryCache} {u : spec.Range t}
    (h : cache t = some u) : (cachingOracle t).run cache = pure (u, cache) :=
  QueryImpl.withCaching_run_some _ h

/-- Cache miss: `cachingOracle t` issues a single underlying `query t` and stores it. -/
lemma run_none {t : spec.Domain} {cache : spec.QueryCache} (h : cache t = none) :
    (cachingOracle t).run cache =
      (fun u => (u, cache.cacheQuery t u)) <$> (liftM (query t) : OracleComp spec _) := by
  rw [eq_withCaching, QueryImpl.withCaching_run_none _ h, QueryImpl.id'_apply]

lemma simulateQ_query (t : spec.Domain) :
    simulateQ cachingOracle (liftM (query t)) = cachingOracle t := by
  simp [_root_.simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query]

/-- Answering the misses of the self-caching oracle with `so` is running `so.withCaching`. This is
an equality of programs, from every cache and in every lawful monad. -/
theorem simulateQ_run_simulateQ {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {ι₀ : Type u} [DecidableEq ι₀] {spec₀ : OracleSpec.{u, u} ι₀} {α : Type u}
    (so : QueryImpl spec₀ m) (oa : OracleComp spec₀ α) (cache : spec₀.QueryCache) :
    simulateQ so ((simulateQ spec₀.cachingOracle oa).run cache) =
      (simulateQ so.withCaching oa).run cache :=
  simulateQ_StateT_compose _ so _ (fun t c => by cases h : c t <;> simp [h]) oa cache

/-! ### Forward query bounds for `cachingOracle`

On a miss, `cachingOracle` forwards exactly one query at the same index. Hence each source
bound also bounds the simulated computation. A single query whose answer is already cached
illustrates why the converse fails. Its simulation issues zero queries. -/

/-- If `oa` makes at most `n` queries, then `(simulateQ spec₀.cachingOracle oa).run cache` makes
at most `n` queries. -/
theorem isTotalQueryBound_run_simulateQ {ι₀ : Type} [DecidableEq ι₀]
    {spec₀ : OracleSpec.{0, 0} ι₀} {α : Type}
    {oa : OracleComp spec₀ α} {n : ℕ}
    (h : OracleComp.IsTotalQueryBound oa n) (cache : spec₀.QueryCache) :
    OracleComp.IsTotalQueryBound ((simulateQ spec₀.cachingOracle oa).run cache) n :=
  OracleComp.IsTotalQueryBound.simulateQ_run_withCaching (QueryImpl.id' spec₀) h
    (fun t => (OracleComp.isTotalQueryBound_query_iff t 1).mpr Nat.one_pos) cache

/-- If `oa` makes at most `n` queries satisfying `p`, then
`(simulateQ spec₀.cachingOracle oa).run cache` makes at most `n` queries satisfying `p`. -/
theorem isQueryBoundP_run_simulateQ {ι₀ : Type} [DecidableEq ι₀]
    {spec₀ : OracleSpec.{0, 0} ι₀} {α : Type}
    {oa : OracleComp spec₀ α} {p : ι₀ → Prop} [DecidablePred p] {n : ℕ}
    (h : OracleComp.IsQueryBoundP oa p n) (cache : spec₀.QueryCache) :
    OracleComp.IsQueryBoundP ((simulateQ spec₀.cachingOracle oa).run cache) p n :=
  OracleComp.IsQueryBoundP.simulateQ_run_withCaching _ h
    (fun t _ => (OracleComp.isQueryBoundP_query_iff p t 1).mpr (fun _ => Nat.one_pos))
    (fun t hnp => (OracleComp.isQueryBoundP_query_iff p t 0).mpr (fun hpt => absurd hpt hnp))
    cache

/-- If `oa` satisfies the per-index query bound `qb`, then
`(simulateQ spec₀.cachingOracle oa).run cache` also satisfies `qb`. -/
theorem isPerIndexQueryBound_run_simulateQ {ι₀ : Type} [DecidableEq ι₀]
    {spec₀ : OracleSpec.{0, 0} ι₀} {α : Type}
    {oa : OracleComp spec₀ α} {qb : ι₀ → ℕ}
    (h : OracleComp.IsPerIndexQueryBound oa qb) (cache : spec₀.QueryCache) :
    OracleComp.IsPerIndexQueryBound ((simulateQ spec₀.cachingOracle oa).run cache) qb :=
  OracleComp.IsPerIndexQueryBound.simulateQ_run_withCaching _ h
    (fun t => (OracleComp.isPerIndexQueryBound_query_iff t (Function.update 0 t 1)).mpr (by
      simp [Function.update_self])) cache

end cachingOracle

section withCacheOverlay

/-- Run `oa` with the given cache and return its result, discarding the final cache.
A hit supplies the stored answer. A miss forwards the query and stores the answer for the rest
of the run. Even with an empty initial cache, two queries at the same index share one answer.

Preloading the cache lets a caller supply answers at selected indices. For example,
`SignatureAlg.managedRoNmaExperiment` verifies a forgery using the adversary's programmed
entries and forwards fresh queries to the external oracle. -/
def OracleSpec.withCacheOverlay {α : Type u} (cache : spec.QueryCache) (oa : OracleComp spec α) :
    OracleComp spec α :=
  StateT.run' (simulateQ spec.cachingOracle oa) cache

@[simp]
lemma withCacheOverlay_pure {α : Type u} (cache : spec.QueryCache) (a : α) :
    withCacheOverlay cache (pure a : OracleComp spec α) = pure a := by
  simp [withCacheOverlay]

lemma withCacheOverlay_bind {α β : Type u} (cache : spec.QueryCache)
    (oa : OracleComp spec α) (ob : α → OracleComp spec β) :
    withCacheOverlay cache (oa >>= ob) =
      ((simulateQ cachingOracle oa).run cache >>= fun p =>
        withCacheOverlay p.2 (ob p.1)) := by
  simp only [withCacheOverlay, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]

lemma withCacheOverlay_map {α β : Type u} (cache : spec.QueryCache)
    (f : α → β) (oa : OracleComp spec α) :
    withCacheOverlay cache (f <$> oa) = f <$> withCacheOverlay cache oa := by
  rw [map_eq_bind_pure_comp, withCacheOverlay_bind]
  simp [withCacheOverlay]

lemma withCacheOverlay_bind_pure {α β : Type u} (cache : spec.QueryCache)
    (oa : OracleComp spec α) (f : α → β) :
    withCacheOverlay cache (oa >>= fun x => pure (f x)) =
      f <$> withCacheOverlay cache oa := by
  calc
    withCacheOverlay cache (oa >>= fun x => pure (f x)) =
        withCacheOverlay cache (f <$> oa) := by
      rw [map_eq_bind_pure_comp]
      rfl
    _ = _ := withCacheOverlay_map cache f oa

private lemma fst_map_cachingOracle_run_some (cache : spec.QueryCache) (t : spec.Domain)
    (v : spec.Range t) (hv : cache t = some v) :
    Prod.fst <$> (cachingOracle t).run cache = pure v := by
  rw [cachingOracle.run_some hv, map_pure]

private lemma fst_map_cachingOracle_run_none (cache : spec.QueryCache) (t : spec.Domain)
    (hv : cache t = none) :
    Prod.fst <$> (cachingOracle t).run cache =
      (query t : OracleComp spec (spec.Range t)) := by
  rw [cachingOracle.run_none hv]
  simp

lemma withCacheOverlay_query_hit (cache : spec.QueryCache) (t : spec.Domain)
    (v : spec.Range t) (hv : cache t = some v) :
    withCacheOverlay cache (query t : OracleComp spec (spec.Range t)) = pure v := by
  rw [withCacheOverlay, StateT.run'_eq]
  rw [cachingOracle.simulateQ_query, fst_map_cachingOracle_run_some cache t v hv]

lemma withCacheOverlay_query_miss (cache : spec.QueryCache) (t : spec.Domain)
    (hv : cache t = none) :
    withCacheOverlay cache (query t : OracleComp spec (spec.Range t)) = query t := by
  rw [withCacheOverlay, StateT.run'_eq]
  rw [cachingOracle.simulateQ_query, fst_map_cachingOracle_run_none cache t hv]

end withCacheOverlay

namespace OracleComp

/-- `simulateQ cachingOracle` only grows the cache: for any `oa`, if
`z ∈ support ((simulateQ cachingOracle oa).run cache₀)` then `cache₀ ≤ z.2`. -/
theorem simulateQ_cachingOracle_cache_le {α : Type u}
    (oa : OracleComp spec α) (cache₀ : QueryCache spec)
    (z : α × QueryCache spec)
    (hmem : z ∈ support ((simulateQ cachingOracle oa).run cache₀)) :
    cache₀ ≤ z.2 := by
  induction oa using OracleComp.inductionOn generalizing cache₀ z with
  | pure a =>
      simp only [StateT.run, simulateQ_pure] at hmem
      obtain rfl := (mem_support_pure_iff _ _).mp hmem
      exact le_rfl
  | query_bind t mx ih =>
      simp only [simulateQ_query_bind, StateT.run_bind] at hmem
      rw [mem_support_bind_iff] at hmem
      obtain ⟨⟨u, cache_mid⟩, hmid, hrest⟩ := hmem
      have hle_mid : cache₀ ≤ cache_mid := QueryImpl.withCaching_cache_le _ _ cache₀ _ hmid
      exact hle_mid.trans (ih _ cache_mid z hrest)

/-- After running `cachingOracle` on a single query at `t`, the resulting cache
maps `t` to the returned value. -/
theorem cachingOracle_query_caches (t : spec.Domain)
    (cache₀ : QueryCache spec)
    (v : spec.Range t) (cache₁ : QueryCache spec)
    (hmem : (v, cache₁) ∈ support ((cachingOracle t).run cache₀)) :
    cache₁ t = some v :=
  QueryImpl.withCaching_run_caches _ t cache₀ _ hmem

end OracleComp

namespace QueryImpl

variable {m : Type u → Type v} [Monad m] [LawfulMonad m]

/-- A map `g` of caches that leaves the entry at `t` of `cache` unchanged and commutes with caching
an answer at `t` commutes with a `withCaching` step on `t` from `cache`: running the step and
mapping the final cache through `g` is running the step from `g cache`. -/
lemma map_withCaching_run_of_commute (so : QueryImpl spec m)
    (g : spec.QueryCache → spec.QueryCache) {t : spec.Domain} {cache : spec.QueryCache}
    (h₁ : g cache t = cache t) (h₂ : ∀ u, g (cache.cacheQuery t u) = (g cache).cacheQuery t u) :
    Prod.map id g <$> (so.withCaching t).run cache = (so.withCaching t).run (g cache) := by
  cases hc : cache t with
  | some u =>
    rw [withCaching_run_some so hc, withCaching_run_some so (h₁.trans hc), map_pure]
    rfl
  | none =>
    rw [withCaching_run_none so hc, withCaching_run_none so (h₁.trans hc), Functor.map_map]
    simp only [Prod.map_apply, id_eq, h₂]

/-- At a query satisfying `P`, a `withCaching` step commutes with replacing every entry of the
cache outside `P` by the entry of `cache'`. -/
lemma map_withCaching_run_ofFn_ite (so : QueryImpl spec m) {P : ι → Prop} [DecidablePred P]
    (cache' : spec.QueryCache) {t : spec.Domain} (ht : P t) (cache : spec.QueryCache) :
    Prod.map id (fun c : spec.QueryCache => QueryCache.ofFn fun t' => if P t' then c t' else
        cache' t') <$> (so.withCaching t).run cache =
      (so.withCaching t).run (QueryCache.ofFn fun t' => if P t' then cache t' else cache' t') := by
  refine map_withCaching_run_of_commute so _ (by simp [ht]) fun u => QueryCache.ext fun t' => ?_
  by_cases ht' : P t'
  · by_cases htt : t' = t
    · subst htt
      simp [ht']
    · simp [ht', QueryCache.cacheQuery_of_ne _ _ htt]
  · simp [ht', QueryCache.cacheQuery_of_ne _ _ fun h : t' = t => ht' (h ▸ ht)]

/-- **Unqueried cache entries do not matter.** A cached run of a program whose queries all satisfy
`P` returns the same results from two caches that agree at every query satisfying `P`. -/
theorem fst_map_run_simulateQ_withCaching_eq_of_allQueriesSatisfy (so : QueryImpl spec m)
    {P : ι → Prop} {α : Type u} {oa : OracleComp spec α} (h : oa.AllQueriesSatisfy P)
    {cache cache' : spec.QueryCache} (hcache : ∀ t, P t → cache t = cache' t) :
    Prod.fst <$> (simulateQ so.withCaching oa).run cache =
      Prod.fst <$> (simulateQ so.withCaching oa).run cache' := by
  classical
  have hg : (QueryCache.ofFn fun t => if P t then cache t else cache' t) = cache' :=
    QueryCache.ext fun t => by by_cases ht : P t <;> simp [ht, hcache]
  rw [← hg, ← h.map_run_simulateQ_eq_of_query_map_eq _
    (fun t ht c => map_withCaching_run_ofFn_ite so cache' ht c), Functor.map_map]
  rfl

end QueryImpl
