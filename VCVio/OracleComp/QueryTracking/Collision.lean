/-
Copyright (c) 2026 James Waters. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James Waters
-/

module
public import VCVio.OracleComp.ReachableWhen
public import VCVio.OracleComp.Support
public import PolyFun.PFunctor.Free.WP
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import ToMathlib.Data.Set.Functor
public import VCVio.OracleComp.QueryTracking.CachingOracle
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# Collisions in query logs and caches

This file defines what it means for a query log or a query cache to contain a collision: two
distinct oracle inputs with equal answers. Answers at different inputs may have different types,
and the definitions compare them by heterogeneous equality (`HEq`). A repeated query at the same
input is never a collision. The birthday bounds on the probability of a collision are in
`VCVio/OracleComp/QueryTracking/Birthday.lean`.

The file also relates the log and the cache of a computation run with `OracleSpec.loggingOracle`
inside `OracleSpec.cachingOracle`: every logged query ends up in the final cache, and every cache
entry that was not in the initial cache was logged. These facts let a proof move a collision
between the log and the cache.

## Main definitions

* `OracleComp.LogHasCollision log`: two entries of `log` at distinct positions have distinct
  inputs and equal answers.
* `OracleComp.CacheHasCollision cache`: two distinct inputs have equal cached answers.

## Main statements

* `OracleComp.LogHasCollision.of_mem`: two distinct members of a log with equal answers form a
  collision.
* `OracleComp.cache_lookup_eq_of_noCollision`: in a cache without collisions, an answer is
  cached at no more than one input.
* `OracleComp.log_entry_in_cache_and_mono`: when `loggingOracle` runs inside `cachingOracle`, every
  log entry is in the final cache, and the final cache extends the initial one.
* `OracleComp.cache_entry_in_log_or_initial`: in the same run, every final cache entry is in the
  initial cache or in the log.
-/
@[expose] public section

open OracleSpec OracleComp ENNReal Finset

open scoped OracleSpec.PrimitiveQuery

universe u

namespace OracleComp

variable {ι : Type u} {spec : OracleSpec.{u, u} ι}

/-! ## Collision Predicates -/

/-- A query log has a collision when two entries at distinct positions have distinct inputs and
equal answers (compared with `HEq`, since the answer types may differ). Two entries for the same
input are not a collision, even when their answers are equal. -/
def LogHasCollision (log : QueryLog spec) : Prop :=
  ∃ (i j : Fin log.length), i ≠ j ∧ log[i].1 ≠ log[j].1 ∧ HEq log[i].2 log[j].2

/-- Two distinct members of a log with equal answers (compared with `HEq`) form a collision. The
inputs need not be assumed distinct: two entries with equal inputs and equal answers are equal. -/
lemma LogHasCollision.of_mem {log : QueryLog spec}
    {q1 q2 : (i : ι) × spec.Range i}
    (hne : q1 ≠ q2) (hm1 : q1 ∈ log) (hm2 : q2 ∈ log) (hresp : HEq q1.2 q2.2) :
    LogHasCollision log := by
  rcases List.mem_iff_getElem.mp hm1 with ⟨i, hi, hgi⟩
  rcases List.mem_iff_getElem.mp hm2 with ⟨j, hj, hgj⟩
  have hgi' : log[(⟨i, hi⟩ : Fin log.length)] = q1 := hgi
  have hgj' : log[(⟨j, hj⟩ : Fin log.length)] = q2 := hgj
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩, fun heq => hne (hgi' ▸ hgj' ▸ congrArg (log[·]) heq),
    fun h => hne (Sigma.ext (hgi' ▸ hgj' ▸ h) hresp), hgi' ▸ hgj' ▸ hresp⟩

/-- `LogHasCollision` is monotone under log inclusion (member-wise). -/
lemma LogHasCollision.mono {log₁ log₂ : QueryLog spec}
    (h_sub : ∀ q, q ∈ log₁ → q ∈ log₂) :
    LogHasCollision log₁ → LogHasCollision log₂ := by
  rintro ⟨i, j, hij, h_inp, h_out⟩
  exact .of_mem (fun h => h_inp (congrArg Sigma.fst h))
    (h_sub _ (List.getElem_mem _)) (h_sub _ (List.getElem_mem _)) h_out

/-- A cache has a collision when two distinct inputs have cached answers that are equal (compared
with `HEq`, since the answer types may differ). -/
def CacheHasCollision (cache : QueryCache spec) : Prop :=
  ∃ (t₁ t₂ : spec.Domain) (u₁ : spec.Range t₁) (u₂ : spec.Range t₂),
    t₁ ≠ t₂ ∧ cache t₁ = some u₁ ∧ cache t₂ = some u₂ ∧ HEq u₁ u₂

/-- In a cache without collisions, an answer is cached at no more than one input: if `v` is cached
at `t₀` and an answer equal to `v` is cached at `t₁`, then `t₀ = t₁`. -/
lemma cache_lookup_eq_of_noCollision
    {cache : QueryCache spec}
    {t₀ t₁ : spec.Domain} {v : spec.Range t₀}
    (hno : ¬ CacheHasCollision cache)
    (h₀ : cache t₀ = some v)
    (h₁ : ∃ v' : spec.Range t₁, cache t₁ = some v' ∧ HEq v' v) :
    t₀ = t₁ := by
  grind [CacheHasCollision]

variable [DecidableEq ι]

/-! ## Log entries are cached after logging inside caching -/

/-- Structural decomposition of the `query t >>= mx` step when running `loggingOracle` inside
`cachingOracle`: a result `z` of the whole computation arises by first caching the query value
`u` at `t` (yielding `cache_mid` with `cache_mid t = some u`, `cache₀ ≤ cache_mid`, and
`cache_mid` agreeing with `cache₀` away from `t`), then running the continuation `mx u` from
`cache_mid` to a state `zc`, with `z` obtained from `zc` by prepending the log entry `⟨t, u⟩`.
Shared `query_bind` skeleton for the induction in `log_entry_in_cache_and_mono` and
`cache_entry_in_log_or_initial`. -/
private lemma exists_cont_of_run_simulateQ_query_bind {α : Type u}
    (t : spec.Domain) (mx : spec.Range t → OracleComp spec α)
    (cache₀ : QueryCache spec) (z : (α × QueryLog spec) × QueryCache spec)
    (hmem : z ∈ support ((simulateQ cachingOracle
        ((simulateQ loggingOracle (liftM (query t) >>= mx)).run)).run cache₀)) :
    ∃ (u : spec.Range t) (cache_mid : QueryCache spec)
        (zc : (α × QueryLog spec) × QueryCache spec),
      cache₀ ≤ cache_mid ∧ cache_mid t = some u ∧
        (∀ t₀ : spec.Domain, t₀ ≠ t → cache_mid t₀ = cache₀ t₀) ∧
        zc ∈ support ((simulateQ cachingOracle
            ((simulateQ loggingOracle (mx u)).run)).run cache_mid) ∧
        z = ((zc.1.1, (⟨t, u⟩ : (i : spec.Domain) × spec.Range i) :: zc.1.2), zc.2) := by
  rw [run_simulateQ_loggingOracle_query_bind] at hmem
  rw [show simulateQ cachingOracle
        ((query t : OracleComp spec _) >>= fun u =>
          (fun p : α × QueryLog spec =>
              (p.1, (⟨t, u⟩ : (i : spec.Domain) × spec.Range i) ::
                p.2))
            <$> (simulateQ loggingOracle (mx u)).run) =
        ((cachingOracle t >>= fun u =>
          simulateQ cachingOracle
            ((fun p : α × QueryLog spec =>
                (p.1, (⟨t, u⟩ : (i : spec.Domain) × spec.Range i) ::
                  p.2))
              <$> (simulateQ loggingOracle (mx u)).run)) :
          StateT (QueryCache spec) (OracleComp spec) _)
      from by simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, QueryImpl.withCaching_apply, QueryImpl.id'_apply, map_bind,
        id_map, simulateQ_map, bind_assoc]] at hmem
  rw [show (cachingOracle t >>= fun u =>
          simulateQ cachingOracle
            ((fun p : α × QueryLog spec =>
                (p.1, (⟨t, u⟩ : (i : spec.Domain) × spec.Range i) ::
                  p.2))
              <$> (simulateQ loggingOracle (mx u)).run) :
          StateT (QueryCache spec) (OracleComp spec) _) =
        (cachingOracle t >>= fun u =>
          StateT.map
            (fun p : α × QueryLog spec =>
              (p.1, (⟨t, u⟩ : (i : spec.Domain) × spec.Range i) ::
                p.2))
            (simulateQ cachingOracle ((simulateQ loggingOracle (mx u)).run)))
      from by
        congr 1; ext u s
        simp only [StateT.map, StateT.run, map_eq_bind_pure_comp, simulateQ_bind,
          simulateQ_pure, Function.comp_def]
        rfl] at hmem
  rw [StateT.run_bind, support_bind] at hmem; simp only [Set.mem_iUnion] at hmem
  obtain ⟨⟨u, cache_mid⟩, hu_mem, hmem⟩ := hmem
  change z ∈ support ((StateT.map
    (fun p : α × QueryLog spec => (p.1, (⟨t, u⟩ : (i : spec.Domain) × spec.Range i) :: p.2))
    (simulateQ cachingOracle ((simulateQ loggingOracle (mx u)).run))).run cache_mid) at hmem
  rw [show (StateT.map
    (fun p : α × QueryLog spec => (p.1, (⟨t, u⟩ : (i : spec.Domain) × spec.Range i) :: p.2))
    (simulateQ cachingOracle ((simulateQ loggingOracle (mx u)).run))).run cache_mid =
    (fun zz : (α × QueryLog spec) × QueryCache spec =>
      ((zz.1.1, (⟨t, u⟩ : (i : spec.Domain) × spec.Range i) :: zz.1.2), zz.2)) <$>
    ((simulateQ cachingOracle ((simulateQ loggingOracle (mx u)).run)).run cache_mid)
    from by simp only [StateT.map, StateT.run, monad_norm,
      Function.comp_def]] at hmem
  rw [support_map] at hmem
  obtain ⟨zc, hmem_cont, heq⟩ := hmem
  have hne_eq : ∀ t₀ : spec.Domain, t₀ ≠ t → cache_mid t₀ = cache₀ t₀ := by
    intro t₀ hne
    cases hc : cache₀ t with
    | some w =>
      rw [cachingOracle.run_some hc, support_pure, Set.mem_singleton_iff] at hu_mem
      rw [(Prod.mk.inj hu_mem).2]
    | none =>
      rw [cachingOracle.run_none hc, support_map] at hu_mem
      obtain ⟨w, _, hw⟩ := hu_mem
      rw [← (Prod.mk.inj hw).2, QueryCache.cacheQuery_of_ne _ _ hne]
  exact ⟨u, cache_mid, zc,
    QueryImpl.withCaching_cache_le
      (QueryImpl.id' spec) t cache₀ (u, cache_mid) hu_mem,
    cachingOracle_query_caches t cache₀ u cache_mid hu_mem, hne_eq, hmem_cont, heq.symm⟩

/-- Run `oa` with `loggingOracle` inside `cachingOracle` from the cache `cache₀`. For every
reachable result, each log entry `⟨t, u⟩` is in the final cache (the final cache maps `t` to `u`),
and the final cache extends `cache₀`. -/
theorem log_entry_in_cache_and_mono {α : Type u}
    (oa : OracleComp spec α)
    (cache₀ : QueryCache spec)
    (z : (α × QueryLog spec) × QueryCache spec)
    (hmem : z ∈ support ((simulateQ cachingOracle
        ((simulateQ loggingOracle oa).run)).run cache₀)) :
    (∀ entry ∈ z.1.2, z.2 entry.1 = some entry.2) ∧ cache₀ ≤ z.2 := by
  induction oa using OracleComp.inductionOn generalizing cache₀ z with
  | pure a =>
    simp only [simulateQ_pure] at hmem
    change z ∈ support (pure ((a, ([] : QueryLog spec)), cache₀)) at hmem
    rw [support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨by simp, le_refl _⟩
  | query_bind t mx ih =>
    obtain ⟨u, cache_mid, ⟨⟨x', log'⟩, cache_final⟩,
      hcache₀_le_mid, hcache_mid_entry, _, hmem_cont, rfl⟩ :=
      exists_cont_of_run_simulateQ_query_bind t mx cache₀ z hmem
    obtain ⟨ih_entries, ih_mono⟩ := ih u cache_mid ((x', log'), cache_final) hmem_cont
    exact ⟨fun entry hentry => by
      cases hentry with
      | head => exact ih_mono hcache_mid_entry
      | tail _ hentry' => exact ih_entries entry hentry',
      le_trans hcache₀_le_mid ih_mono⟩

/-- Converse of `log_entry_in_cache_and_mono`: run `oa` with `loggingOracle` inside `cachingOracle`
from the cache `cache₀`. For every reachable result, each entry of the final cache is in
`cache₀` or is the input and answer of some log entry. Starting from the empty cache, the two
theorems together say that the cache and the log contain the same input-answer pairs. -/
theorem cache_entry_in_log_or_initial {α : Type u}
    (oa : OracleComp spec α)
    (cache₀ : QueryCache spec)
    (z : (α × QueryLog spec) × QueryCache spec)
    (hmem : z ∈ support ((simulateQ cachingOracle
        ((simulateQ loggingOracle oa).run)).run cache₀)) :
    ∀ (t₀ : spec.Domain) (v : spec.Range t₀),
      z.2 t₀ = some v → cache₀ t₀ = some v ∨
        ∃ entry ∈ z.1.2, entry.1 = t₀ ∧ HEq entry.2 v := by
  induction oa using OracleComp.inductionOn generalizing cache₀ z with
  | pure a =>
    simp only [simulateQ_pure] at hmem
    change z ∈ support (pure ((a, ([] : QueryLog spec)), cache₀)) at hmem
    rw [support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    intro t₀ v hcache
    exact Or.inl hcache
  | query_bind t mx ih =>
    obtain ⟨u, cache_mid, ⟨⟨x', log'⟩, cache_final⟩,
      _, hcache_mid_entry, hcache_mid_eq, hmem_cont, rfl⟩ :=
      exists_cont_of_run_simulateQ_query_bind t mx cache₀ z hmem
    intro t₀ v hcache_final
    rcases ih u cache_mid ((x', log'), cache_final) hmem_cont t₀ v hcache_final with
      h_in_mid | ⟨entry, hentry, hentry_eq, hentry_heq⟩
    · by_cases ht₀ : t₀ = t
      · subst ht₀
        rw [hcache_mid_entry] at h_in_mid; cases h_in_mid
        exact Or.inr ⟨⟨t₀, _⟩, List.Mem.head _, rfl, HEq.rfl⟩
      · exact Or.inl (hcache_mid_eq t₀ ht₀ ▸ h_in_mid)
    · exact Or.inr ⟨entry, List.Mem.tail _ hentry, hentry_eq, hentry_heq⟩

end OracleComp
