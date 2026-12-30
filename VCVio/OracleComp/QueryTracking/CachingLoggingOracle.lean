/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.QueryTracking.CachingOracle
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-!
# Caching and Logging Handlers

This file defines handlers that cache answers like `QueryImpl.withCaching` and also log every
query. Given a handler `so : QueryImpl spec m` and a trace function `traceFn`, the handler
`so.withCachingTraceAppend traceFn` keeps a state of type `QueryCache spec × ω` in a `StateT`
layer over `m`. On a query `t` it returns the cached answer `u` when there is one, and otherwise
calls `so t` and caches its answer `u`. In both cases it appends `traceFn t u` to the trace.
Cache hits are therefore logged too, although they do not call `so`.

`QueryImpl.withCachingLogging` takes the trace to be the query log `QueryLog spec`, and
`OracleSpec.cachingLoggingOracle` applies it to the forwarding handler `QueryImpl.id' spec`,
which answers each query by making it. Run it as
`(simulateQ spec.cachingLoggingOracle oa).run (∅, [])`. Dropping the log from the result gives the
run of `OracleSpec.cachingOracle`.

## Main definitions

* `QueryImpl.withCachingTraceAppend`: the handler transformer that caches answers and appends a
  trace entry `traceFn t u` for every query, hit or miss.
* `QueryImpl.withCachingLogging`: `withCachingTraceAppend` with the trace `QueryLog spec`, which
  records each query with its answer.
* `OracleSpec.cachingLoggingOracle`: `(QueryImpl.id' spec).withCachingLogging`, which caches and
  logs the queries of a computation to its own oracles.

## Main statements

* `cachingLoggingOracle.run_some`, `cachingLoggingOracle.run_none`: one step on a cache hit and
  on a cache miss. Both append the query and its answer to the log.
* `cachingLoggingOracle.run_simulateQ_eq_map_run_simulateQ_withQueryLog`: running `oa` against
  `cachingLoggingOracle` is running `oa.withQueryLog` against `cachingOracle`, with the state
  rearranged and the new log appended to the initial one.
* `cachingLoggingOracle.fst_map_run_simulateQ`: dropping the log from a run of
  `cachingLoggingOracle` gives the run of `cachingOracle`.
* `QueryImpl.isTotalQueryBound_run_simulateQ_withCachingTraceAppend` and
  `QueryImpl.isQueryBoundP_run_simulateQ_withCachingTraceAppend`: the query bounds for
  `withCaching` carry over to `withCachingTraceAppend`.
* `cachingLoggingOracle.isTotalQueryBound_run_simulateQ`, with the variants
  `cachingLoggingOracle.isQueryBoundP_run_simulateQ` and
  `cachingLoggingOracle.isPerIndexQueryBound_run_simulateQ`: a query bound on `oa` also bounds
  its run against `cachingLoggingOracle`.
* `OracleSpec.QueryCache.log_consistent_append`,
  `OracleSpec.QueryCache.log_consistent_cacheQuery_append`,
  `OracleSpec.QueryCache.cache_covered_append`,
  `OracleSpec.QueryCache.cache_covered_cacheQuery_append`: for a spec `ι →ₒ Y`, a cache hit
  step and a cache miss step each preserve the invariants "every log entry is in the cache" and
  "every cache entry is in the log".
-/

@[expose] public section

open OracleComp OracleSpec

universe u v

variable {ι : Type u} {spec : OracleSpec.{u, u} ι}

namespace QueryImpl

variable {m : Type u → Type v} [DecidableEq ι] {ω : Type u} [Append ω]

/-- A run logging just the cached queries gains a cache entry at `t` exactly when the
log mentions `t` or the cache already held an answer. Private draws leave both unchanged. -/
theorem isCached_of_mem_support_run_withCaching_withLogging
    {κ α : Type} {S : OracleSpec κ} [DecidableEq κ] (so : QueryImpl S ProbComp)
    (oa : OracleComp (unifSpec + S) α) (cache : S.QueryCache)
    {z : (α × QueryLog S) × S.QueryCache}
    (hz : z ∈ support (((simulateQ (unifSpec.passthrough + so.withCaching.withLogging)
      oa).run).run cache)) (t : κ) :
    z.2.isCached t = (cache.isCached t || z.1.2.wasQueried t) := by
  let inv := fun (log : QueryLog S) (c : S.QueryCache) =>
    c.isCached t = (cache.isCached t || log.wasQueried t)
  refine holds_of_mem_support_run_add_stateful_withLogging
    ((QueryImpl.id' unifSpec).liftTarget (StateT S.QueryCache ProbComp))
    so.withCaching (fun _ => True) inv ?_ ?_ oa
    (allQueriesSatisfy_of_forall (by rintro (_ | _) <;> trivial) oa) [] cache
    (by simp [inv]) z hz
  · intro n _ log c h y hy
    rw [liftTarget_apply, StateT.run_liftM, bind_pure_comp, support_map] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact h
  · intro q log c h y hy
    unfold inv at h ⊢
    rw [QueryLog.wasQueried_append, ← Bool.or_assoc, ← h]
    apply Bool.eq_iff_iff.mpr
    simp [QueryCache.isCached, withCaching_run_isSome_apply_iff so hy,
      QueryLog.wasQueried_eq_decide_mem_map_fst]

section handlers

variable [Monad m]

/-- Cache answers like `withCaching` and append `traceFn t u` to a trace for every query `t` and
answer `u`. The state is `QueryCache spec × ω`. On a cache hit, the handler returns the cached
answer without calling `so` and still appends to the trace. On a cache miss, it calls `so t`,
caches the answer, and appends to the trace.

It is `withCachingAux` with the trace as the auxiliary state. -/
def withCachingTraceAppend (so : QueryImpl spec m)
    (traceFn : (t : spec.Domain) → spec.Range t → ω) :
    QueryImpl spec (StateT (QueryCache spec × ω) m) :=
  withCachingAux
    (fun t u _ trace => trace ++ traceFn t u)
    (fun t _ trace => (fun u => (u, trace ++ traceFn t u)) <$> so t)

@[simp, grind =]
lemma withCachingTraceAppend_apply (so : QueryImpl spec m)
    (traceFn : (t : spec.Domain) → spec.Range t → ω) (t : spec.Domain) :
    so.withCachingTraceAppend traceFn t =
      StateT.mk fun s => match s.1 t with
      | some u => pure (u, (s.1, s.2 ++ traceFn t u))
      | none => (fun p : spec.Range t × ω => (p.1, (s.1.cacheQuery t p.1, p.2))) <$>
          ((fun u => (u, s.2 ++ traceFn t u)) <$> so t) := rfl

/-- Cache answers like `withCaching` and log every query with its answer in a `QueryLog spec`.
The state is `QueryCache spec × QueryLog spec`. On a query `t` with answer `u`, from the cache or
from `so t`, the handler appends `⟨t, u⟩` to the log. Cache hits are logged too.
It is `so.withCachingTraceAppend (fun t u => [⟨t, u⟩])`. -/
def withCachingLogging (so : QueryImpl spec m) :
    QueryImpl spec (StateT (QueryCache spec × QueryLog spec) m) :=
  so.withCachingTraceAppend (fun t u => [⟨t, u⟩])

@[simp, grind =]
lemma withCachingLogging_apply (so : QueryImpl spec m) (t : spec.Domain) :
    so.withCachingLogging t =
      StateT.mk fun s => match s.1 t with
      | some u => pure (u, (s.1, s.2 ++ [⟨t, u⟩]))
      | none => (fun p : spec.Range t × QueryLog spec =>
          (p.1, (s.1.cacheQuery t p.1, p.2))) <$>
          ((fun u => (u, s.2 ++ [⟨t, u⟩])) <$> so t) := rfl

end handlers

/-! ### Forward-direction query bounds for `withCachingTraceAppend`

The trace overlay does not change the underlying query count, so the `withCaching` bounds
transfer through `withCachingAux_run_proj_eq` via `isTotalQueryBound_iff_of_map_eq`. -/

variable {α : Type u} {ι' : Type u} {spec' : OracleSpec ι'}

private lemma _root_.QueryImpl.withCachingTraceAppend_run_proj_eq
    {ι₂ : Type u} {spec₂ : OracleSpec ι₂}
    (so : QueryImpl spec (OracleComp spec₂))
    (traceFn : (t : spec.Domain) → spec.Range t → ω)
    {α : Type u} (oa : OracleComp spec α) (s : QueryCache spec × ω) :
    Prod.map id Prod.fst <$> (simulateQ (so.withCachingTraceAppend traceFn) oa).run s =
      (simulateQ so.withCaching oa).run s.1 :=
  QueryImpl.withCachingAux_run_proj_eq so _ _
    (fun _ _ _ => by simp [Functor.map_map]) oa s.1 s.2

/-- If `oa` makes at most `n` queries and each `so t` makes at most one, then
`(simulateQ (so.withCachingTraceAppend traceFn) oa).run s` makes at most `n` queries. -/
theorem isTotalQueryBound_run_simulateQ_withCachingTraceAppend
    (so : QueryImpl spec (OracleComp spec))
    (traceFn : (t : spec.Domain) → spec.Range t → ω)
    {oa : OracleComp spec α} {n : ℕ}
    (h : OracleComp.IsTotalQueryBound oa n)
    (hstep : ∀ t, OracleComp.IsTotalQueryBound (so t) 1)
    (s : QueryCache spec × ω) :
    OracleComp.IsTotalQueryBound
      ((simulateQ (so.withCachingTraceAppend traceFn) oa).run s) n :=
  (OracleComp.isTotalQueryBound_iff_of_map_eq
      (QueryImpl.withCachingTraceAppend_run_proj_eq so traceFn oa s)).mpr
    (OracleComp.IsTotalQueryBound.simulateQ_run_withCaching so h hstep s.1)

/-- If `oa` makes at most `n` queries satisfying `p`, each `so t` with `p t` makes at most one
query satisfying `q`, and each `so t` with `¬ p t` makes none, then
`(simulateQ (so.withCachingTraceAppend traceFn) oa).run s` makes at most `n` queries
satisfying `q`. -/
theorem isQueryBoundP_run_simulateQ_withCachingTraceAppend
    (so : QueryImpl spec (OracleComp spec'))
    (traceFn : (t : spec.Domain) → spec.Range t → ω)
    {oa : OracleComp spec α}
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q] {n : ℕ}
    (h : OracleComp.IsQueryBoundP oa p n)
    (hstep_p : ∀ t, p t → OracleComp.IsQueryBoundP (so t) q 1)
    (hstep_np : ∀ t, ¬ p t → OracleComp.IsQueryBoundP (so t) q 0)
    (s : QueryCache spec × ω) :
    OracleComp.IsQueryBoundP
      ((simulateQ (so.withCachingTraceAppend traceFn) oa).run s) q n :=
  (OracleComp.isQueryBoundP_iff_of_map_eq
      (QueryImpl.withCachingTraceAppend_run_proj_eq so traceFn oa s)).mpr
    (OracleComp.IsQueryBoundP.simulateQ_run_withCaching so h hstep_p hstep_np s.1)

end QueryImpl

/-- The caching and logging oracle for `spec`: `(QueryImpl.id' spec).withCachingLogging`. It
keeps a cache and a query log. On a query `t` it returns the cached answer when `t` is cached,
and otherwise makes the query `t` to `spec` and caches the answer. In both cases it appends the
query and its answer to the log. Run it as `(simulateQ spec.cachingLoggingOracle oa).run (∅, [])`.
-/
def OracleSpec.cachingLoggingOracle [DecidableEq ι] :
    QueryImpl spec (StateT (QueryCache spec × QueryLog spec) (OracleComp spec)) :=
  (QueryImpl.id' spec).withCachingLogging

namespace cachingLoggingOracle

variable [DecidableEq ι]

@[simp]
lemma apply_eq (t : spec.Domain) :
    cachingLoggingOracle t = (do
      let (cache, trace) ← get
      match cache t with
      | some u =>
          modifyGet fun _ => (u, (cache, trace ++ [⟨t, u⟩]))
      | none =>
          let u ← (HasQuery.query t : OracleComp spec _)
          modifyGet fun _ => (u, (cache.cacheQuery t u, trace ++ [⟨t, u⟩]))) := by
  ext s
  rw [cachingLoggingOracle, QueryImpl.withCachingLogging, QueryImpl.withCachingTraceAppend,
    QueryImpl.withCachingAux_apply]
  cases hcache : s.1 t <;> simp [hcache]

/-- Cache hit: return the stored response and append it to the query log. -/
lemma run_some {t : spec.Domain} {cache : QueryCache spec} {trace : QueryLog spec}
    {u : spec.Range t} (h : cache t = some u) :
    (cachingLoggingOracle t).run (cache, trace) =
      pure (u, (cache, trace ++ [⟨t, u⟩])) := by
  rw [apply_eq]
  simp [h]

/-- Cache miss: issue the underlying query, cache its response, and append it to the query log. -/
lemma run_none {t : spec.Domain} {cache : QueryCache spec} {trace : QueryLog spec}
    (h : cache t = none) :
    (cachingLoggingOracle t).run (cache, trace) =
      (fun u => (u, (cache.cacheQuery t u, trace ++ [⟨t, u⟩]))) <$>
        (query t : OracleComp spec _) := by
  rw [apply_eq]
  simp [h, monad_norm]

/-- Running the combined caching-and-logging handler is equivalent to first adding the
writer-style query log and then interpreting the resulting computation through the caching
handler. The explicit state rearrangement also appends the newly produced log to an arbitrary
initial trace, so the statement composes across phases. -/
theorem run_simulateQ_eq_map_run_simulateQ_withQueryLog {α : Type u}
    (oa : OracleComp spec α) (cache₀ : QueryCache spec) (trace₀ : QueryLog spec) :
    (simulateQ cachingLoggingOracle oa).run (cache₀, trace₀) =
      (fun z : (α × QueryLog spec) × QueryCache spec =>
        (z.1.1, (z.2, trace₀ ++ z.1.2))) <$>
        (simulateQ cachingOracle oa.withQueryLog).run cache₀ := by
  change (simulateQ cachingLoggingOracle oa).run (cache₀, trace₀) =
    (fun z : (α × QueryLog spec) × QueryCache spec =>
      (z.1.1, (z.2, trace₀ ++ z.1.2))) <$>
      (simulateQ cachingOracle (simulateQ loggingOracle oa).run).run cache₀
  induction oa using OracleComp.inductionOn generalizing cache₀ trace₀ with
  | pure x => simp
  | query_bind t mx ih =>
      rw [OracleComp.run_simulateQ_query_bind]
      rw [OracleComp.run_simulateQ_loggingOracle_query_bind]
      rw [OracleComp.run_simulateQ_query_bind]
      cases hcache : cache₀ t with
      | none =>
          rw [run_none hcache, cachingOracle.run_none hcache]
          simp [ih, List.append_assoc, monad_norm]
      | some u =>
          rw [run_some hcache, cachingOracle.run_some hcache]
          simp [ih, List.append_assoc, monad_norm]

/-- Projecting away the log component recovers the ordinary caching semantics. -/
theorem fst_map_run_simulateQ {α : Type u}
    (oa : OracleComp spec α) (s : QueryCache spec × QueryLog spec) :
    Prod.map id Prod.fst <$> (simulateQ cachingLoggingOracle oa).run s =
      (simulateQ cachingOracle oa).run s.1 := by
  exact QueryImpl.withCachingTraceAppend_run_proj_eq
    (QueryImpl.id' spec) (fun t u => [⟨t, u⟩]) oa s

/-- Output-only projection corollary of `fst_map_run_simulateQ`. -/
theorem run'_simulateQ_eq {α : Type u}
    (oa : OracleComp spec α) (s : QueryCache spec × QueryLog spec) :
    (simulateQ cachingLoggingOracle oa).run' s =
      (simulateQ cachingOracle oa).run' s.1 := by
  have hmap := congrArg (fun p => Prod.fst <$> p) (fst_map_run_simulateQ oa s)
  rw [StateT.run', StateT.run']
  change (fun a => id a.1) <$> (simulateQ cachingLoggingOracle oa).run s =
    Prod.fst <$> (simulateQ cachingOracle oa).run s.1
  simpa only [Functor.map_map, Function.comp_def, Prod.map] using hmap

/-! ### Forward-direction query bounds

The log overlay does not change the underlying query count, so the `cachingOracle` bounds
transfer through `fst_map_run_simulateQ` via `isTotalQueryBound_iff_of_map_eq`. -/

/-- If `oa` makes at most `n` queries, then `(simulateQ spec₀.cachingLoggingOracle oa).run s`
makes at most `n` queries. -/
theorem isTotalQueryBound_run_simulateQ {ι₀ : Type} [DecidableEq ι₀]
    {spec₀ : OracleSpec.{0, 0} ι₀}
    {α : Type} {oa : OracleComp spec₀ α} {n : ℕ}
    (h : OracleComp.IsTotalQueryBound oa n)
    (s : QueryCache spec₀ × QueryLog spec₀) :
    OracleComp.IsTotalQueryBound ((simulateQ spec₀.cachingLoggingOracle oa).run s) n :=
  (OracleComp.isTotalQueryBound_iff_of_map_eq (fst_map_run_simulateQ oa s)).mpr
    (cachingOracle.isTotalQueryBound_run_simulateQ h s.1)

/-- If `oa` makes at most `n` queries satisfying `p`, then
`(simulateQ spec₀.cachingLoggingOracle oa).run s` makes at most `n` queries satisfying `p`. -/
theorem isQueryBoundP_run_simulateQ {ι₀ : Type} [DecidableEq ι₀]
    {spec₀ : OracleSpec.{0, 0} ι₀}
    {α : Type} {oa : OracleComp spec₀ α} {p : ι₀ → Prop} [DecidablePred p] {n : ℕ}
    (h : OracleComp.IsQueryBoundP oa p n)
    (s : QueryCache spec₀ × QueryLog spec₀) :
    OracleComp.IsQueryBoundP ((simulateQ spec₀.cachingLoggingOracle oa).run s) p n :=
  (OracleComp.isQueryBoundP_iff_of_map_eq (fst_map_run_simulateQ oa s)).mpr
    (cachingOracle.isQueryBoundP_run_simulateQ h s.1)

/-- If `oa` satisfies the per-index query bound `qb`, then
`(simulateQ spec₀.cachingLoggingOracle oa).run s` also satisfies `qb`. -/
theorem isPerIndexQueryBound_run_simulateQ {ι₀ : Type} [DecidableEq ι₀]
    {spec₀ : OracleSpec.{0, 0} ι₀}
    {α : Type} {oa : OracleComp spec₀ α} {qb : ι₀ → ℕ}
    (h : OracleComp.IsPerIndexQueryBound oa qb)
    (s : QueryCache spec₀ × QueryLog spec₀) :
    OracleComp.IsPerIndexQueryBound ((simulateQ spec₀.cachingLoggingOracle oa).run s) qb :=
  (OracleComp.isPerIndexQueryBound_iff_of_map_eq (fst_map_run_simulateQ oa s)).mpr
    (cachingOracle.isPerIndexQueryBound_run_simulateQ h s.1)

end cachingLoggingOracle

/-! ## Cache and log coherence -/

namespace OracleSpec.QueryCache
variable {ι Y : Type}
/-- Appending a response already present in the cache preserves log consistency. -/
theorem log_consistent_append (cache : (ι →ₒ Y).QueryCache) (log : (ι →ₒ Y).QueryLog)
    (t : ι) (value : Y) (hlookup : cache t = some value)
    (hlog : ∀ entry ∈ log, cache entry.1 = some entry.2) :
    ∀ entry ∈ log ++ [⟨t, value⟩], cache entry.1 = some entry.2 := by
  intro entry hentry
  rcases List.mem_append.mp hentry with hentry | hentry
  · exact hlog entry hentry
  · obtain rfl := List.mem_singleton.mp hentry
    exact hlookup

/-- Caching a fresh response and appending it preserves log consistency. -/
theorem log_consistent_cacheQuery_append [DecidableEq ι] (cache : (ι →ₒ Y).QueryCache)
    (log : (ι →ₒ Y).QueryLog) (t : ι) (value : Y) (hnone : cache t = none)
    (hlog : ∀ entry ∈ log, cache entry.1 = some entry.2) :
    ∀ entry ∈ log ++ [⟨t, value⟩], (cache.cacheQuery t value) entry.1 = some entry.2 := by
  apply log_consistent_append _ _ t value (cacheQuery_self ..)
  intro entry hentry
  exact le_cacheQuery cache hnone (hlog entry hentry)

/-- Appending entries preserves coverage of every cached response by the log. -/
theorem cache_covered_append (cache : (ι →ₒ Y).QueryCache)
    (log extra : (ι →ₒ Y).QueryLog)
    (hlog : ∀ input output, cache input = some output →
      ∃ entry ∈ log, entry.1 = input ∧ entry.2 = output) :
    ∀ input output, cache input = some output →
      ∃ entry ∈ log ++ extra, entry.1 = input ∧ entry.2 = output := by
  intro input output hcached
  obtain ⟨entry, hentry, hi, ho⟩ := hlog input output hcached
  exact ⟨entry, List.mem_append_left _ hentry, hi, ho⟩

/-- The extended log covers every response in an updated cache. -/
theorem cache_covered_cacheQuery_append [DecidableEq ι] (cache : (ι →ₒ Y).QueryCache)
    (log : (ι →ₒ Y).QueryLog) (t : ι) (value : Y)
    (hlog : ∀ input output, cache input = some output →
      ∃ entry ∈ log, entry.1 = input ∧ entry.2 = output) :
    ∀ input output, (cache.cacheQuery t value) input = some output →
      ∃ entry ∈ log ++ [⟨t, value⟩], entry.1 = input ∧ entry.2 = output := by
  intro input output hcached
  by_cases hi : input = t
  · subst input
    rw [cacheQuery_self] at hcached
    obtain rfl := Option.some.inj hcached
    exact ⟨⟨t, value⟩, by simp, rfl, rfl⟩
  · rw [cacheQuery_of_ne cache value hi] at hcached
    exact cache_covered_append cache log _ hlog input output hcached

/-- Inserting one response increases a finite cache-domain bound by at most one. -/
theorem domain_bound_cacheQuery [DecidableEq ι] (cache : (ι →ₒ Y).QueryCache) (t : ι) (value : Y)
    (bound : ℕ) (hbound : ∃ keys : Finset ι, keys.card ≤ bound ∧
      ∀ input, cache input ≠ none → input ∈ keys) :
    ∃ keys : Finset ι, keys.card ≤ bound + 1 ∧
      ∀ input, (cache.cacheQuery t value) input ≠ none → input ∈ keys := by
  obtain ⟨keys, hcard, hmem⟩ := hbound
  refine ⟨insert t keys, (Finset.card_insert_le t keys).trans (by omega), ?_⟩
  intro input hinput
  by_cases hi : input = t
  · exact hi ▸ Finset.mem_insert_self _ _
  · rw [cacheQuery_of_ne cache value hi] at hinput
    exact Finset.mem_insert_of_mem (hmem input hinput)
end OracleSpec.QueryCache

/-! ### Records of a logged run -/

namespace OracleComp

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
  {σ α : Type u}

/-- **Every logged query is recorded in the final state.** Suppose each step of `impl` from a
state satisfying `Inv` ends in a state that satisfies `Inv`, records the step's query and answer
(`Rec`), and keeps every record of the start state. Then a logged run from a state satisfying
`Inv` ends in a state that satisfies `Inv`, keeps every record of the start state and records
every entry of the log. -/
theorem forall_mem_log_of_mem_support_run_simulateQ_withQueryLog
    (impl : QueryImpl spec (StateT σ m)) (Inv : σ → Prop)
    (Rec : ((t : spec.Domain) × spec.Range t) → σ → Prop)
    (hstep : ∀ t s, Inv s → ∀ z ∈ support ((impl t).run s),
      Inv z.2 ∧ Rec ⟨t, z.1⟩ z.2 ∧ ∀ e, Rec e s → Rec e z.2)
    (program : OracleComp spec α) {s : σ} (hs : Inv s) {z : (α × QueryLog spec) × σ}
    (hz : z ∈ support ((simulateQ impl program.withQueryLog).run s)) :
    Inv z.2 ∧ (∀ e, Rec e s → Rec e z.2) ∧ ∀ e ∈ z.1.2, Rec e z.2 := by
  induction program using OracleComp.inductionOn generalizing s z with
  | pure x =>
    rw [withQueryLog_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, fun _ h => h, by simp⟩
  | query_bind t next ih =>
    rw [withQueryLog_bind, withQueryLog_query, bind_assoc] at hz
    simp only [pure_bind, simulateQ_bind, simulateQ_map, simulateQ_spec_query, StateT.run_bind,
      StateT.run_map, mem_support_bind_iff, support_map, Set.mem_image] at hz
    obtain ⟨step, hstep', tail, htail, rfl⟩ := hz
    obtain ⟨hinv, hrec, hkeep⟩ := hstep t s hs step hstep'
    obtain ⟨hinv', hkeep', hrec'⟩ := ih step.1 hinv htail
    refine ⟨hinv', fun e he => hkeep' e (hkeep e he), fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · rw [List.mem_singleton.mp he]
      exact hkeep' _ hrec
    · exact hrec' e he

/-- A cached run with a query log keeps every entry of the initial cache, and the final cache
holds every logged answer. -/
theorem le_and_cache_eq_some_of_mem_support_run_simulateQ_withCaching_withQueryLog
    [DecidableEq ι] (so : QueryImpl spec m) (program : OracleComp spec α) (cache : spec.QueryCache)
    {z : (α × QueryLog spec) × spec.QueryCache}
    (hz : z ∈ support ((simulateQ so.withCaching program.withQueryLog).run cache)) :
    cache ≤ z.2 ∧ ∀ e ∈ z.1.2, z.2 e.1 = some e.2 := by
  obtain ⟨-, hkeep, hlog⟩ := forall_mem_log_of_mem_support_run_simulateQ_withQueryLog
    so.withCaching (fun _ => True) (fun e c => c e.1 = some e.2)
    (fun t c _ y hy => ⟨trivial, QueryImpl.withCaching_run_caches so t c y hy,
      fun _ he => QueryImpl.withCaching_cache_le so t c y hy he⟩) program trivial hz
  exact ⟨fun _ _ he => hkeep ⟨_, _⟩ he, hlog⟩

end OracleComp
