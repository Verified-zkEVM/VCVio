/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.Potential
import VCVio.OracleComp.QueryTracking.Collision
import VCVio.OracleComp.QueryTracking.Birthday

/-!
# Predictable Online-Target Bound

This module proves the single-phase stopping-time estimate needed by stateful Merkle extraction.
During an adaptive phase, the caller supplies a finite target set computed from the phase's fixed
control state and the log *before* the next fresh random-oracle response is sampled. The fixed
control state is captured by the target closure; a phase-ending terminal theorem may record a new
checkpoint and recursively start the next phase. A miss is pessimistically declared bad when it
either creates a cache collision or lands in that predictable set. Cached queries consume syntax
budget but create no new random sample and therefore incur no local bad-event charge.

The caller also supplies a good-state invariant. It is propagated only through cache hits and
fresh noncollision/non-target misses, and is handed to the terminal theorem. This is what permits
an outer induction over sequential checkpoint phases without forgetting that no earlier online
hit occurred. The organization is deliberately stronger than proving only a final-log target
bound: future targets may depend on the response currently being sampled, so using them at the
current step would be circular.
-/

@[expose] public section

open OracleSpec OracleComp MeasureTheory

namespace MerkleTreeMultiExtractability

variable {Query Y X R C : Type}

/-- Run a prefix with an explicit phase-local query log, then choose a proof-only accounting
continuation from its output and the resulting cumulative log.  This computation is used only for
query accounting; the executable stopping theorem continues to run `adaptivePrefixRunFrom`. -/
def loggedAccountingBind
    (prefixComp : OracleComp (Query →ₒ Y) X)
    (initialLog : (Query →ₒ Y).QueryLog)
    (continuation : X → (Query →ₒ Y).QueryLog → OracleComp (Query →ₒ Y) C) :
    OracleComp (Query →ₒ Y) C :=
  prefixComp.withQueryLog >>= fun result =>
    continuation result.1 (initialLog ++ result.2)

@[simp]
theorem loggedAccountingBind_pure (x : X) (log : (Query →ₒ Y).QueryLog)
    (continuation : X → (Query →ₒ Y).QueryLog → OracleComp (Query →ₒ Y) C) :
    loggedAccountingBind (pure x) log continuation = continuation x log := by
  simp [loggedAccountingBind]

theorem loggedAccountingBind_query_bind
    (query : Query) (next : Y → OracleComp (Query →ₒ Y) X)
    (log : (Query →ₒ Y).QueryLog)
    (continuation : X → (Query →ₒ Y).QueryLog → OracleComp (Query →ₒ Y) C) :
    loggedAccountingBind
        ((liftM ((Query →ₒ Y).query query) : OracleComp (Query →ₒ Y) Y) >>= next)
        log continuation =
      (liftM ((Query →ₒ Y).query query) : OracleComp (Query →ₒ Y) Y) >>= fun response =>
        loggedAccountingBind (next response) (log ++ [⟨query, response⟩]) continuation := by
  simp only [loggedAccountingBind, OracleComp.withQueryLog_bind, withQueryLog_query,
    bind_assoc, pure_bind, map_eq_pure_bind, Prod.map, id_eq, List.append_assoc]

/-- Ignoring the recorded log in the accounting continuation recovers ordinary bind accounting. -/
theorem isTotalQueryBound_loggedAccountingBind_const_iff
    (prefixComp : OracleComp (Query →ₒ Y) X)
    (log : (Query →ₒ Y).QueryLog)
    (continuation : X → OracleComp (Query →ₒ Y) C) (budget : ℕ) :
    IsTotalQueryBound
      (loggedAccountingBind prefixComp log (fun x _ => continuation x)) budget ↔
        IsTotalQueryBound (prefixComp >>= continuation) budget := by
  induction prefixComp using OracleComp.inductionOn generalizing budget log with
  | pure x => simp
  | query_bind query next ih =>
      rw [loggedAccountingBind_query_bind, bind_assoc,
        isTotalQueryBound_query_bind_iff, isTotalQueryBound_query_bind_iff]
      exact and_congr_right fun _ => forall_congr' fun response => ih response _ _

/-- On a cache hit, the adaptive run logs the query with its cached answer and continues from the
same cache. -/
private theorem adaptivePrefixRunFrom_query_bind_of_some [DecidableEq Query]
    (suffix : X → (Query →ₒ Y).QueryLog → OracleComp (Query →ₒ Y) R)
    (query : Query) (next : Y → OracleComp (Query →ₒ Y) X)
    {cache : (Query →ₒ Y).QueryCache} (log : (Query →ₒ Y).QueryLog) {response : Y}
    (hresponse : cache query = some response) :
    adaptivePrefixRunFrom suffix
        ((liftM ((Query →ₒ Y).query query) : OracleComp (Query →ₒ Y) Y) >>= next) cache log =
      adaptivePrefixRunFrom suffix (next response) cache (log ++ [⟨query, response⟩]) := by
  simp only [adaptivePrefixRunFrom, OracleComp.run_simulateQ_query_bind,
    cachingLoggingOracle.run_some hresponse, pure_bind]

/-- On a cache miss, the adaptive run samples a response, caches and logs it, and continues. -/
private theorem adaptivePrefixRunFrom_query_bind_of_none [DecidableEq Query]
    (suffix : X → (Query →ₒ Y).QueryLog → OracleComp (Query →ₒ Y) R)
    (query : Query) (next : Y → OracleComp (Query →ₒ Y) X)
    {cache : (Query →ₒ Y).QueryCache} (log : (Query →ₒ Y).QueryLog)
    (hnone : cache query = none) :
    adaptivePrefixRunFrom suffix
        ((liftM ((Query →ₒ Y).query query) : OracleComp (Query →ₒ Y) Y) >>= next) cache log =
      (liftM ((Query →ₒ Y).query query) : OracleComp (Query →ₒ Y) Y) >>= fun response =>
        adaptivePrefixRunFrom suffix (next response) (cache.cacheQuery query response)
          (log ++ [⟨query, response⟩]) := by
  simp only [adaptivePrefixRunFrom, OracleComp.run_simulateQ_query_bind,
    cachingLoggingOracle.run_none hnone]
  rfl

/-- If `cache` has no collision and at most `cached` populated inputs, then caching a uniform
response to `query` creates a collision, or the response lands in the finite set `target`, with
probability at most `(cached + target.card) / |Y|`. -/
private theorem evalDist_query_cacheHasCollision_or_mem_le
    [DecidableEq Query] [Finite Y]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [EvalDistSemantics (OracleComp (Query →ₒ Y))]
    {query : Query}
    (hquery : 𝒟[(liftM ((Query →ₒ Y).query query) : OracleComp (Query →ₒ Y) Y)] =
      ProbabilityTheory.uniformOn Set.univ)
    {cache : (Query →ₒ Y).QueryCache} (hno : ¬ CacheHasCollision cache) {cached : ℕ}
    (hcacheBound : ∃ keys : Finset Query, keys.card ≤ cached ∧
      ∀ input, cache input ≠ none → input ∈ keys)
    (target : Finset Y) :
    𝒟[(liftM ((Query →ₒ Y).query query) : OracleComp (Query →ₒ Y) Y)]
        {response | CacheHasCollision (cache.cacheQuery query response) ∨ response ∈ target} ≤
      ((cached + target.card : ℕ) : ENNReal) * (Nat.card Y : ENNReal)⁻¹ := by
  classical
  let : Fintype Y := Fintype.ofFinite Y
  obtain ⟨keys, hkeysCard, hkeysMem⟩ := hcacheBound
  rw [hquery, ProbabilityTheory.uniformOn_univ_apply_setOf]
  have hcollision := (OracleComp.card_responses_creating_cacheCollision_le
    (t := query) hno hkeysMem).trans hkeysCard
  have horCard :
      (Finset.univ.filter fun response : Y =>
        CacheHasCollision (cache.cacheQuery query response) ∨ response ∈ target).card ≤
        cached + target.card := by
    calc
      _ ≤ (Finset.univ.filter fun response : Y =>
              CacheHasCollision (cache.cacheQuery query response)).card +
            (Finset.univ.filter fun response : Y => response ∈ target).card := by
          refine (Finset.card_mono (b :=
              (Finset.univ.filter fun response : Y =>
                CacheHasCollision (cache.cacheQuery query response)) ∪
              (Finset.univ.filter fun response : Y => response ∈ target)) ?_).trans
            (Finset.card_union_le _ _)
          intro response hresponse
          simpa using hresponse
      _ ≤ cached + target.card := by
          exact Nat.add_le_add hcollision (by
            have heq : (Finset.univ.filter fun response : Y =>
                response ∈ target) = target := by ext; simp
            exact le_of_eq (congrArg Finset.card heq))
  calc
    _ ≤ ((cached + target.card : ℕ) : ENNReal) / Fintype.card Y :=
      ENNReal.div_le_div_right (by exact_mod_cast horCard) _
    _ = _ := by
      rw [← Nat.card_eq_fintype_card, ENNReal.div_eq_inv_mul, mul_comm]

/-- **Online predictable-target adaptive-prefix bound.**

The target set may change with the accumulated log, but its cardinality must be bounded from the
pre-query cache/log invariants. The proof treats a target hit as an unrestricted bad branch; hence
the conclusion applies to any terminal event whose good branches satisfy the recursive/terminal
hypotheses, without requiring the execution to expose an explicit monitoring flag. -/
theorem measure_onlineAdaptivePrefixRunFrom_logged_le
    [DecidableEq Query] [Finite Y]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace (R × (Query →ₒ Y).QueryCache)]
    [EvalDistSemantics (OracleComp (Query →ₒ Y))]
    [LawfulEvalDistSemantics (OracleComp (Query →ₒ Y))]
    (hquery : ∀ t : Query, 𝒟[(liftM ((Query →ₒ Y).query t) : OracleComp (Query →ₒ Y) Y)] =
      ProbabilityTheory.uniformOn Set.univ)
    (suffix : X → (Query →ₒ Y).QueryLog → OracleComp (Query →ₒ Y) R)
    (continuation : X → (Query →ₒ Y).QueryLog → OracleComp (Query →ₒ Y) C)
    (win : R → Prop)
    (hwin : MeasurableSet {z : R × (Query →ₒ Y).QueryCache | win z.1})
    (targets : (Query →ₒ Y).QueryLog → Finset Y)
    (Good : (Query →ₒ Y).QueryCache → (Query →ₒ Y).QueryLog → Prop)
    (nodeBudget checkpointCount overhead : ℕ)
    (prefixComp : OracleComp (Query →ₒ Y) X)
    (remaining cached : ℕ)
    (log : (Query →ₒ Y).QueryLog)
    (hbound : IsTotalQueryBound
      (loggedAccountingBind prefixComp log continuation) remaining)
    (cache : (Query →ₒ Y).QueryCache)
    (hno : ¬ CacheHasCollision cache)
    (hcacheBound : ∃ keys : Finset Query, keys.card ≤ cached ∧
      ∀ input, cache input ≠ none → input ∈ keys)
    (hlogCache : ∀ entry ∈ log, cache entry.1 = some entry.2)
    (hcacheLog : ∀ input value, cache input = some value →
      ∃ entry ∈ log, entry.1 = input ∧ entry.2 = value)
    (hgood : Good cache log)
    (hgoodHit : ∀ (currentCache : (Query →ₒ Y).QueryCache)
        (currentLog : (Query →ₒ Y).QueryLog) query response,
      Good currentCache currentLog → currentCache query = some response →
      (∀ input value, currentCache input = some value →
        ∃ entry ∈ currentLog, entry.1 = input ∧ entry.2 = value) →
      Good currentCache (currentLog ++ [⟨query, response⟩]))
    (hgoodMiss : ∀ (currentCache : (Query →ₒ Y).QueryCache)
        (currentLog : (Query →ₒ Y).QueryLog) query response,
      Good currentCache currentLog → currentCache query = none →
      ¬ CacheHasCollision (currentCache.cacheQuery query response) →
      response ∉ targets currentLog →
      Good (currentCache.cacheQuery query response)
        (currentLog ++ [⟨query, response⟩]))
    (htargetBound : ∀ (currentCached : ℕ)
        (currentCache : (Query →ₒ Y).QueryCache)
        (currentLog : (Query →ₒ Y).QueryLog),
      (∃ keys : Finset Query, keys.card ≤ currentCached ∧
        ∀ input, currentCache input ≠ none → input ∈ keys) →
      (∀ entry ∈ currentLog, currentCache entry.1 = some entry.2) →
      (∀ input value, currentCache input = some value →
        ∃ entry ∈ currentLog, entry.1 = input ∧ entry.2 = value) →
      Good currentCache currentLog →
      (targets currentLog).card ≤
        sharedExtractedLabelCountBound nodeBudget checkpointCount currentCached)
    (hterminal : ∀ (x : X) (terminalRemaining terminalCached : ℕ)
        (terminalCache : (Query →ₒ Y).QueryCache)
        (terminalLog : (Query →ₒ Y).QueryLog),
      IsTotalQueryBound (continuation x terminalLog) terminalRemaining →
      ¬ CacheHasCollision terminalCache →
      (∃ keys : Finset Query, keys.card ≤ terminalCached ∧
        ∀ input, terminalCache input ≠ none → input ∈ keys) →
      (∀ entry ∈ terminalLog, terminalCache entry.1 = some entry.2) →
      (∀ input value, terminalCache input = some value →
        ∃ entry ∈ terminalLog, entry.1 = input ∧ entry.2 = value) →
      Good terminalCache terminalLog →
      𝒟[(simulateQ (Query →ₒ Y).cachingOracle
          (suffix x terminalLog)).run terminalCache] {z | win z.1} ≤
        (multiCheckpointErrorNumerator nodeBudget checkpointCount overhead
          terminalRemaining terminalCached : ENNReal) *
            (Nat.card Y : ENNReal)⁻¹) :
    𝒟[adaptivePrefixRunFrom (ι := Query) (Y := Y) (X := X) (R := R)
        suffix prefixComp cache log] {z | win z.1} ≤
      (multiCheckpointErrorNumerator nodeBudget checkpointCount overhead
        remaining cached : ENNReal) * (Nat.card Y : ENNReal)⁻¹ := by
  let cardY := (Nat.card Y : ENNReal)
  induction prefixComp using OracleComp.inductionOn generalizing remaining cached cache log with
  | pure x =>
      simpa only [adaptivePrefixRunFrom, simulateQ_pure, StateT.run_pure, pure_bind] using
        hterminal x remaining cached cache log (by simpa using hbound)
        hno hcacheBound hlogCache hcacheLog hgood
  | query_bind query next ih =>
      have hqueryBound : IsTotalQueryBound
          ((liftM ((Query →ₒ Y).query query) : OracleComp (Query →ₒ Y) _) >>=
            fun response =>
            loggedAccountingBind (next response) (log ++ [⟨query, response⟩])
              continuation) remaining := by
        rw [← loggedAccountingBind_query_bind]
        exact hbound
      rw [isTotalQueryBound_query_bind_iff] at hqueryBound
      obtain ⟨hremaining, hnext⟩ := hqueryBound
      by_cases hhit : ∃ response, cache query = some response
      · obtain ⟨response, hresponse⟩ := hhit
        rw [adaptivePrefixRunFrom_query_bind_of_some suffix query next log hresponse]
        have hlogCache' : ∀ entry ∈ log ++ [⟨query, response⟩],
            cache entry.1 = some entry.2 := by
          exact QueryCache.log_consistent_append cache log query response hresponse hlogCache
        have hcacheLog' : ∀ input output, cache input = some output →
            ∃ entry ∈ log ++ [⟨query, response⟩],
              entry.1 = input ∧ entry.2 = output := by
          exact QueryCache.cache_covered_append cache log _ hcacheLog
        have hrec := ih response (remaining := remaining - 1) (cached := cached)
          (hnext response) (cache := cache) (log := log ++ [⟨query, response⟩])
          hno hcacheBound hlogCache' hcacheLog'
          (hgoodHit cache log query response hgood hresponse hcacheLog)
        refine hrec.trans ?_
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast multiCheckpointErrorNumerator_hit_le
            nodeBudget checkpointCount overhead remaining cached
        · exact zero_le
      · push Not at hhit
        have hnone : cache query = none := Option.eq_none_iff_forall_ne_some.mpr hhit
        rw [adaptivePrefixRunFrom_query_bind_of_none suffix query next log hnone]
        have hbad : 𝒟[(liftM ((Query →ₒ Y).query query) : OracleComp (Query →ₒ Y) _)]
            {response | CacheHasCollision (cache.cacheQuery query response) ∨
              response ∈ targets log} ≤
              ((cached + sharedExtractedLabelCountBound nodeBudget checkpointCount cached : ℕ) :
                ENNReal) * cardY⁻¹ := by
          refine (evalDist_query_cacheHasCollision_or_mem_le (hquery query) hno hcacheBound
            (targets log)).trans ?_
          gcongr
          exact htargetBound cached cache log hcacheBound hlogCache hcacheLog hgood
        have hcontinuation : ∀ response,
            ¬ (CacheHasCollision (cache.cacheQuery query response) ∨
              response ∈ targets log) →
            𝒟[adaptivePrefixRunFrom (ι := Query) (Y := Y) (X := X) (R := R)
                suffix (next response) (cache.cacheQuery query response)
                (log ++ [⟨query, response⟩])] {z | win z.1} ≤
              (multiCheckpointErrorNumerator nodeBudget checkpointCount overhead
                (remaining - 1) (cached + 1) : ENNReal) * cardY⁻¹ := by
          intro response hsafe
          have hcacheBound' : ∃ keys : Finset Query, keys.card ≤ cached + 1 ∧
              ∀ input, (cache.cacheQuery query response) input ≠ none →
                input ∈ keys := by
            exact QueryCache.domain_bound_cacheQuery cache query response cached hcacheBound
          have hlogCache' : ∀ entry ∈ log ++ [⟨query, response⟩],
              (cache.cacheQuery query response) entry.1 = some entry.2 := by
            exact QueryCache.log_consistent_cacheQuery_append
              cache log query response hnone hlogCache
          have hcacheLog' : ∀ input output,
              (cache.cacheQuery query response) input = some output →
              ∃ entry ∈ log ++ [⟨query, response⟩],
                entry.1 = input ∧ entry.2 = output := by
            exact QueryCache.cache_covered_cacheQuery_append cache log query response hcacheLog
          have hrec := ih response (remaining := remaining - 1) (cached := cached + 1)
            (hnext response) (cache := cache.cacheQuery query response)
            (log := log ++ [⟨query, response⟩]) (not_or.mp hsafe).1
              hcacheBound' hlogCache' hcacheLog'
              (hgoodMiss cache log query response hgood hnone
                (not_or.mp hsafe).1 (not_or.mp hsafe).2)
          exact hrec
        have hcombined := evalDist_bind_apply_le_add_of_bad
          (mx := (liftM ((Query →ₒ Y).query query) : OracleComp (Query →ₒ Y) Y))
          (f := fun response : Y => adaptivePrefixRunFrom
            (ι := Query) (Y := Y) (X := X) (R := R) suffix (next response)
            (cache.cacheQuery query response) (log ++ [⟨query, response⟩]))
          Measurable.of_discrete
          (bad := {response | CacheHasCollision (cache.cacheQuery query response) ∨
            response ∈ targets log})
          MeasurableSet.of_discrete hwin hbad (fun response hsafe => hcontinuation response hsafe)
        refine hcombined.trans ?_
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast multiCheckpointErrorNumerator_miss_le
            nodeBudget checkpointCount overhead remaining cached hremaining
        · exact zero_le

/-- The predictable-target bound for events under uniform oracle semantics. -/
theorem prEvent_onlineAdaptivePrefixRunFrom_logged_le
    [DecidableEq Query] [Finite Y]
    [UniformAnswerMeasure (Query →ₒ Y)]
    (suffix : X → (Query →ₒ Y).QueryLog → OracleComp (Query →ₒ Y) R)
    (continuation : X → (Query →ₒ Y).QueryLog → OracleComp (Query →ₒ Y) C)
    (win : R → Prop)
    (targets : (Query →ₒ Y).QueryLog → Finset Y)
    (Good : (Query →ₒ Y).QueryCache → (Query →ₒ Y).QueryLog → Prop)
    (nodeBudget checkpointCount overhead : ℕ)
    (prefixComp : OracleComp (Query →ₒ Y) X)
    (remaining cached : ℕ)
    (log : (Query →ₒ Y).QueryLog)
    (hbound : IsTotalQueryBound
      (loggedAccountingBind prefixComp log continuation) remaining)
    (cache : (Query →ₒ Y).QueryCache)
    (hno : ¬ CacheHasCollision cache)
    (hcacheBound : ∃ keys : Finset Query, keys.card ≤ cached ∧
      ∀ input, cache input ≠ none → input ∈ keys)
    (hlogCache : ∀ entry ∈ log, cache entry.1 = some entry.2)
    (hcacheLog : ∀ input value, cache input = some value →
      ∃ entry ∈ log, entry.1 = input ∧ entry.2 = value)
    (hgood : Good cache log)
    (hgoodHit : ∀ (currentCache : (Query →ₒ Y).QueryCache)
        (currentLog : (Query →ₒ Y).QueryLog) query response,
      Good currentCache currentLog → currentCache query = some response →
      (∀ input value, currentCache input = some value →
        ∃ entry ∈ currentLog, entry.1 = input ∧ entry.2 = value) →
      Good currentCache (currentLog ++ [⟨query, response⟩]))
    (hgoodMiss : ∀ (currentCache : (Query →ₒ Y).QueryCache)
        (currentLog : (Query →ₒ Y).QueryLog) query response,
      Good currentCache currentLog → currentCache query = none →
      ¬ CacheHasCollision (currentCache.cacheQuery query response) →
      response ∉ targets currentLog →
      Good (currentCache.cacheQuery query response)
        (currentLog ++ [⟨query, response⟩]))
    (htargetBound : ∀ (currentCached : ℕ)
        (currentCache : (Query →ₒ Y).QueryCache)
        (currentLog : (Query →ₒ Y).QueryLog),
      (∃ keys : Finset Query, keys.card ≤ currentCached ∧
        ∀ input, currentCache input ≠ none → input ∈ keys) →
      (∀ entry ∈ currentLog, currentCache entry.1 = some entry.2) →
      (∀ input value, currentCache input = some value →
        ∃ entry ∈ currentLog, entry.1 = input ∧ entry.2 = value) →
      Good currentCache currentLog →
      (targets currentLog).card ≤
        sharedExtractedLabelCountBound nodeBudget checkpointCount currentCached)
    (hterminal : ∀ (x : X) (terminalRemaining terminalCached : ℕ)
        (terminalCache : (Query →ₒ Y).QueryCache)
        (terminalLog : (Query →ₒ Y).QueryLog),
      IsTotalQueryBound (continuation x terminalLog) terminalRemaining →
      ¬ CacheHasCollision terminalCache →
      (∃ keys : Finset Query, keys.card ≤ terminalCached ∧
        ∀ input, terminalCache input ≠ none → input ∈ keys) →
      (∀ entry ∈ terminalLog, terminalCache entry.1 = some entry.2) →
      (∀ input value, terminalCache input = some value →
        ∃ entry ∈ terminalLog, entry.1 = input ∧ entry.2 = value) →
      Good terminalCache terminalLog →
      Pr{let z ← (simulateQ (Query →ₒ Y).cachingOracle (suffix x terminalLog)).run
             terminalCache}[win z.1] ≤
        (multiCheckpointErrorNumerator nodeBudget checkpointCount overhead
          terminalRemaining terminalCached : ENNReal) *
            (Nat.card Y : ENNReal)⁻¹) :
    Pr{let z ← adaptivePrefixRunFrom (ι := Query) (Y := Y) (X := X) (R := R) suffix prefixComp
           cache log}[win z.1] ≤
      (multiCheckpointErrorNumerator nodeBudget checkpointCount overhead
        remaining cached : ENNReal) * (Nat.card Y : ENNReal)⁻¹ := by
  classical
  let : MeasurableSpace Y := ⊤
  let : MeasurableSpace (R × (Query →ₒ Y).QueryCache) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  refine measure_onlineAdaptivePrefixRunFrom_logged_le
    (hquery := fun t => evalDist_liftM_query_uniform (spec := Query →ₒ Y) t)
    suffix continuation win MeasurableSet.of_discrete targets Good nodeBudget checkpointCount
    overhead prefixComp remaining cached log hbound cache hno hcacheBound hlogCache hcacheLog
    hgood hgoodHit hgoodMiss htargetBound ?_
  intro x terminalRemaining terminalCached terminalCache terminalLog hq hn hb hl hc hg
  rw [← prEvent_eq_evalDist_of_discrete]
  exact hterminal x terminalRemaining terminalCached terminalCache terminalLog hq hn hb hl hc hg

/-- Specialization where structural accounting does not depend on the accumulated log. -/
theorem prEvent_onlineAdaptivePrefixRunFrom_le
    [DecidableEq Query] [Finite Y]
    [UniformAnswerMeasure (Query →ₒ Y)]
    (suffix : X → (Query →ₒ Y).QueryLog → OracleComp (Query →ₒ Y) R)
    (continuation : X → OracleComp (Query →ₒ Y) C)
    (win : R → Prop)
    (targets : (Query →ₒ Y).QueryLog → Finset Y)
    (Good : (Query →ₒ Y).QueryCache → (Query →ₒ Y).QueryLog → Prop)
    (nodeBudget checkpointCount overhead : ℕ)
    (prefixComp : OracleComp (Query →ₒ Y) X)
    (remaining cached : ℕ)
    (hbound : IsTotalQueryBound (prefixComp >>= continuation) remaining)
    (cache : (Query →ₒ Y).QueryCache)
    (log : (Query →ₒ Y).QueryLog)
    (hno : ¬ CacheHasCollision cache)
    (hcacheBound : ∃ keys : Finset Query, keys.card ≤ cached ∧
      ∀ input, cache input ≠ none → input ∈ keys)
    (hlogCache : ∀ entry ∈ log, cache entry.1 = some entry.2)
    (hcacheLog : ∀ input value, cache input = some value →
      ∃ entry ∈ log, entry.1 = input ∧ entry.2 = value)
    (hgood : Good cache log)
    (hgoodHit : ∀ (currentCache : (Query →ₒ Y).QueryCache)
        (currentLog : (Query →ₒ Y).QueryLog) query response,
      Good currentCache currentLog → currentCache query = some response →
      (∀ input value, currentCache input = some value →
        ∃ entry ∈ currentLog, entry.1 = input ∧ entry.2 = value) →
      Good currentCache (currentLog ++ [⟨query, response⟩]))
    (hgoodMiss : ∀ (currentCache : (Query →ₒ Y).QueryCache)
        (currentLog : (Query →ₒ Y).QueryLog) query response,
      Good currentCache currentLog → currentCache query = none →
      ¬ CacheHasCollision (currentCache.cacheQuery query response) →
      response ∉ targets currentLog →
      Good (currentCache.cacheQuery query response)
        (currentLog ++ [⟨query, response⟩]))
    (htargetBound : ∀ (currentCached : ℕ)
        (currentCache : (Query →ₒ Y).QueryCache)
        (currentLog : (Query →ₒ Y).QueryLog),
      (∃ keys : Finset Query, keys.card ≤ currentCached ∧
        ∀ input, currentCache input ≠ none → input ∈ keys) →
      (∀ entry ∈ currentLog, currentCache entry.1 = some entry.2) →
      (∀ input value, currentCache input = some value →
        ∃ entry ∈ currentLog, entry.1 = input ∧ entry.2 = value) →
      Good currentCache currentLog →
      (targets currentLog).card ≤
        sharedExtractedLabelCountBound nodeBudget checkpointCount currentCached)
    (hterminal : ∀ (x : X) (terminalRemaining terminalCached : ℕ)
        (terminalCache : (Query →ₒ Y).QueryCache)
        (terminalLog : (Query →ₒ Y).QueryLog),
      IsTotalQueryBound (continuation x) terminalRemaining →
      ¬ CacheHasCollision terminalCache →
      (∃ keys : Finset Query, keys.card ≤ terminalCached ∧
        ∀ input, terminalCache input ≠ none → input ∈ keys) →
      (∀ entry ∈ terminalLog, terminalCache entry.1 = some entry.2) →
      (∀ input value, terminalCache input = some value →
        ∃ entry ∈ terminalLog, entry.1 = input ∧ entry.2 = value) →
      Good terminalCache terminalLog →
      Pr{let z ← (simulateQ (Query →ₒ Y).cachingOracle (suffix x terminalLog)).run
             terminalCache}[win z.1] ≤
        (multiCheckpointErrorNumerator nodeBudget checkpointCount overhead
          terminalRemaining terminalCached : ENNReal) *
            (Nat.card Y : ENNReal)⁻¹) :
    Pr{let z ← adaptivePrefixRunFrom (ι := Query) (Y := Y) (X := X) (R := R) suffix prefixComp
           cache log}[win z.1] ≤
      (multiCheckpointErrorNumerator nodeBudget checkpointCount overhead
        remaining cached : ENNReal) * (Nat.card Y : ENNReal)⁻¹ := by
  apply prEvent_onlineAdaptivePrefixRunFrom_logged_le suffix
    (fun x _ => continuation x) win targets Good nodeBudget checkpointCount overhead
    prefixComp remaining cached log
  · exact (isTotalQueryBound_loggedAccountingBind_const_iff
      prefixComp log continuation remaining).2 hbound
  · exact hno
  · exact hcacheBound
  · exact hlogCache
  · exact hcacheLog
  · exact hgood
  · exact hgoodHit
  · exact hgoodMiss
  · exact htargetBound
  · exact hterminal

end MerkleTreeMultiExtractability
