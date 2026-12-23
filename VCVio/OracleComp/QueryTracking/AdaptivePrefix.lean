/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.OracleComp.QueryTracking.CachingLoggingOracle
public import VCVio.OracleComp.QueryTracking.Collision
public import VCVio.EvalDist.Monad.Measure
import VCVio.OracleComp.QueryTracking.Birthday
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Adaptive-prefix bounds for a shared random oracle

This file bounds the success probability of a two-phase computation that queries one lazily
sampled random oracle `ι →ₒ Y`. The *prefix* `prefixComp` runs first and may decide adaptively
when to stop. The *suffix* is chosen from the prefix's output and from the log of the prefix's
queries, and runs against the same cache. `OracleComp.adaptivePrefixRunFrom` runs the prefix
with `OracleSpec.cachingLoggingOracle`, which caches answers and logs every query (cache hits
included), and then runs the suffix with `OracleSpec.cachingOracle` from the resulting cache.

The bound has two parts. The first part bounds the probability that a cache miss of the prefix
creates a collision in the cache (two distinct inputs with equal answers,
`OracleComp.CacheHasCollision`). In a cache without collisions and with at most `k` populated
inputs, a fresh uniform answer creates a collision with probability at most `k / |Y|`, where
`|Y|` is `Nat.card Y`. The second part is a hypothesis `hterminal`, which
bounds the probability that the suffix wins once the prefix has stopped. It has the form
`targetCount k' * (m' + overhead) / |Y|`, where `k'` bounds the populated inputs of the cache and
`m'` bounds the remaining queries. It is typically a fresh-hit bound for a finite set of target
values, such as `OracleComp.prEvent_cache_hits_targets_le_of_noCollision_homogeneous`, and
`targetCount k'` can be the number of distinct values that an extractor can expose from a cache
with `k'` populated inputs.

The numerator of the final bound is a *potential*, the maximum of an *energy* over the number of
further cache misses. With `m` queries left (prefix and continuation together), `k` populated
inputs, and `c` further cache misses of the prefix, the energy is

`c * k + choose c 2 + targetCount (k + c) * (m - c + overhead)`.

The first two terms add up the collision bounds `k, k + 1, …, k + c - 1` of the `c` misses, and
the last term is the terminal bound after them. The potential is the maximum of the energy over
`c ≤ m`. The main theorem says that the suffix wins with probability at most the potential
divided by `|Y|`, however the prefix decides when to stop.

Probabilities are taken with each query answered by an independent uniform sample from `Y`: an
`EvalDistSemantics` with uniform queries for `OracleComp.measure_adaptivePrefixRunFrom_le`, and
the answer distribution `OracleSpec.UniformAnswerMeasure` for
`OracleComp.prEvent_adaptivePrefixRunFrom_le`. Both handlers answer a repeated query from the
cache.

## Main definitions

* `OracleComp.adaptivePrefixEnergy`: the energy `c * k + choose c 2 + targetCount (k + c) *
  (m - c + overhead)` after `c` further cache misses.
* `OracleComp.adaptivePrefixPotential`: the maximum of the energy over `c ≤ m`.
* `OracleComp.adaptivePrefixRunFrom`: run the prefix with caching and logging, then the suffix
  with caching, from a given cache and log.

## Main statements

* `OracleComp.measure_adaptivePrefixRunFrom_le`: under any distribution semantics with uniform
  queries, the suffix wins with probability at most `potential / |Y|`.
* `OracleComp.prEvent_adaptivePrefixRunFrom_le`: the same bound with uniform answers.

## Implementation notes

The proof inducts on the prefix while it runs. It does not condition on the number of queries
the prefix makes, which depends on the answers.

The theorems never run `continuation`. It enters only through query bounds: `remaining` bounds
the queries of `prefixComp >>= continuation`, and `hterminal` receives a query bound for
`continuation x`. The target count is a parameter, which keeps facts about a particular
extractor, such as a Merkle tree extractor, out of this file.

The statements take `ι`, `Y` and the other types in `Type` because
`OracleComp.card_responses_creating_cacheCollision_le`, which the proof uses, is stated for
`OracleSpec.{0, 0}`. The restriction comes from that lemma, not from the mathematics.
-/

@[expose] public section

open OracleSpec OracleComp MeasureTheory

namespace OracleComp

variable {ι Y X R C : Type}

/-- Split the new unordered pairs at a cache handoff. Each phase pays for pairs
within its misses and pairs with entries already present when it starts. -/
theorem cachePairs_add (cached first second : ℕ) :
    (first + second) * cached + (first + second).choose 2 =
      first * cached + first.choose 2 + (second * (cached + first) + second.choose 2) := by
  rw [Nat.add_choose_eq]
  simp [Finset.Nat.sum_antidiagonal_succ]
  ring

/-- A first miss pairs with every old cell. Its entry stays cached for the suffix. -/
theorem cachePairs_succ (cached n : ℕ) :
    (n + 1) * cached + (n + 1).choose 2 = cached + (n * (cached + 1) + n.choose 2) := by
  rw [Nat.add_comm n 1, cachePairs_add]
  simp

/-- The energy after `prefixMisses` further cache misses of the prefix, with `remaining` queries
left and `cached` populated inputs. The term `prefixMisses * cached + choose prefixMisses 2` is the
sum over those misses of `cached + j`, the bound on the number of answers that make the `j`-th
miss create a collision. The term
`targetCount (cached + prefixMisses) * (remaining - prefixMisses + overhead)` is the terminal bound
after them. -/
def adaptivePrefixEnergy (targetCount : ℕ → ℕ) (overhead remaining cached prefixMisses : ℕ) : ℕ :=
  prefixMisses * cached + prefixMisses.choose 2 +
    targetCount (cached + prefixMisses) * (remaining - prefixMisses + overhead)

/-- The potential: the maximum of `adaptivePrefixEnergy` over every number
`prefixMisses ≤ remaining` of further cache misses of the prefix. Divided by `|Y|`, it bounds the
probability that the suffix wins in `OracleComp.measure_adaptivePrefixRunFrom_le`. -/
def adaptivePrefixPotential (targetCount : ℕ → ℕ) (overhead remaining cached : ℕ) : ℕ :=
  (Finset.range (remaining + 1)).sup fun prefixMisses =>
    adaptivePrefixEnergy targetCount overhead remaining cached prefixMisses

private lemma adaptivePrefixEnergy_zero
    (targetCount : ℕ → ℕ) (overhead remaining cached : ℕ) :
    adaptivePrefixEnergy targetCount overhead remaining cached 0 =
      targetCount cached * (remaining + overhead) := by
  simp [adaptivePrefixEnergy]

private lemma adaptivePrefixEnergy_hit_le
    (targetCount : ℕ → ℕ) (overhead remaining cached prefixMisses : ℕ) :
    adaptivePrefixEnergy targetCount overhead (remaining - 1) cached prefixMisses ≤
      adaptivePrefixEnergy targetCount overhead remaining cached prefixMisses := by
  unfold adaptivePrefixEnergy
  gcongr
  omega

private lemma adaptivePrefixEnergy_miss_eq
    (targetCount : ℕ → ℕ) (overhead remaining cached prefixMisses : ℕ) :
    cached + adaptivePrefixEnergy targetCount overhead (remaining - 1) (cached + 1)
        prefixMisses =
      adaptivePrefixEnergy targetCount overhead remaining cached (prefixMisses + 1) := by
  unfold adaptivePrefixEnergy
  simp only [cachePairs_succ, Nat.add_assoc, Nat.sub_sub, Nat.add_comm 1 prefixMisses]

private lemma adaptivePrefixPotential_terminal_le
    (targetCount : ℕ → ℕ) (overhead remaining cached : ℕ) :
    targetCount cached * (remaining + overhead) ≤
      adaptivePrefixPotential targetCount overhead remaining cached := by
  rw [← adaptivePrefixEnergy_zero]
  exact Finset.le_sup (by simp)

private lemma adaptivePrefixPotential_hit_le
    (targetCount : ℕ → ℕ) (overhead remaining cached : ℕ) :
    adaptivePrefixPotential targetCount overhead (remaining - 1) cached ≤
      adaptivePrefixPotential targetCount overhead remaining cached := by
  unfold adaptivePrefixPotential
  apply Finset.sup_le
  intro prefixMisses hprefix
  apply (adaptivePrefixEnergy_hit_le targetCount overhead remaining cached prefixMisses).trans
  apply Finset.le_sup
  simp only [Finset.mem_range] at hprefix ⊢
  omega

private lemma adaptivePrefixPotential_miss_le
    (targetCount : ℕ → ℕ) (overhead remaining cached : ℕ) (hremaining : 0 < remaining) :
    cached + adaptivePrefixPotential targetCount overhead (remaining - 1) (cached + 1) ≤
      adaptivePrefixPotential targetCount overhead remaining cached := by
  unfold adaptivePrefixPotential
  rw [Finset.add_sup (by simp)]
  apply Finset.sup_le
  intro prefixMisses hprefix
  rw [adaptivePrefixEnergy_miss_eq]
  apply Finset.le_sup
  simp only [Finset.mem_range] at hprefix ⊢
  omega

/-- Run `prefixComp` with `cachingLoggingOracle` from the cache `cache` and the log `log`, which
caches answers and appends every query to the log. Then run `suffix x finalLog`, where `x` is the
prefix's output and `finalLog` its final log, with `cachingOracle` from the prefix's final cache.
Returns the suffix's output and the final cache. -/
def adaptivePrefixRunFrom
    [DecidableEq ι]
    (suffix : X → (ι →ₒ Y).QueryLog → OracleComp (ι →ₒ Y) R)
    (prefixComp : OracleComp (ι →ₒ Y) X)
    (cache : (ι →ₒ Y).QueryCache)
    (log : (ι →ₒ Y).QueryLog) :
    OracleComp (ι →ₒ Y) (R × (ι →ₒ Y).QueryCache) :=
  (simulateQ (ι →ₒ Y).cachingLoggingOracle prefixComp).run (cache, log) >>= fun z =>
    (simulateQ (ι →ₒ Y).cachingOracle (suffix z.1 z.2.2)).run z.2.1

/-- **Adaptive-prefix bound.** Let each query be answered by an independent uniform sample from
`Y` (hypothesis `hquery`). Let `prefixComp >>= continuation` make at most `remaining` queries in
total. Start from a cache without collisions whose populated inputs lie in a set of at most
`cached` elements, and a log with the same input-answer pairs as the cache. Suppose `hterminal`:
for every prefix output `x` and every cache and log that satisfy the same conditions with
`terminalCached` in place of `cached`, if `continuation x` makes at most `terminalRemaining`
queries, then the suffix wins with probability at most
`targetCount terminalCached * (terminalRemaining + overhead) / |Y|`. Then the run
`adaptivePrefixRunFrom suffix prefixComp cache log` wins with probability at most
`adaptivePrefixPotential targetCount overhead remaining cached / |Y|`.

The bound holds although the prefix decides adaptively when to stop and may repeat cached
queries. -/
theorem measure_adaptivePrefixRunFrom_le
    [DecidableEq ι] [Finite Y]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace (R × (ι →ₒ Y).QueryCache)]
    [EvalDistSemantics (OracleComp (ι →ₒ Y))]
    [LawfulEvalDistSemantics (OracleComp (ι →ₒ Y))]
    (hquery : ∀ t : ι, 𝒟[(liftM ((ι →ₒ Y).query t) : OracleComp (ι →ₒ Y) Y)] =
      ProbabilityTheory.uniformOn Set.univ)
    (suffix : X → (ι →ₒ Y).QueryLog → OracleComp (ι →ₒ Y) R)
    (continuation : X → OracleComp (ι →ₒ Y) C)
    (win : R → Prop)
    (hwin : MeasurableSet {z : R × (ι →ₒ Y).QueryCache | win z.1})
    (targetCount : ℕ → ℕ) (overhead : ℕ)
    (prefixComp : OracleComp (ι →ₒ Y) X)
    (remaining cached : ℕ)
    (hbound : IsTotalQueryBound (prefixComp >>= continuation) remaining)
    (cache : (ι →ₒ Y).QueryCache)
    (log : (ι →ₒ Y).QueryLog)
    (hno : ¬ CacheHasCollision cache)
    (hcacheBound : ∃ keys : Finset ι, keys.card ≤ cached ∧
      ∀ input, cache input ≠ none → input ∈ keys)
    (hlogCache : ∀ entry ∈ log, cache entry.1 = some entry.2)
    (hcacheLog : ∀ input value, cache input = some value →
      ∃ entry ∈ log, entry.1 = input ∧ entry.2 = value)
    (hterminal : ∀ (x : X) (terminalRemaining terminalCached : ℕ)
        (terminalCache : (ι →ₒ Y).QueryCache)
        (terminalLog : (ι →ₒ Y).QueryLog),
      IsTotalQueryBound (continuation x) terminalRemaining →
      ¬ CacheHasCollision terminalCache →
      (∃ keys : Finset ι, keys.card ≤ terminalCached ∧
        ∀ input, terminalCache input ≠ none → input ∈ keys) →
      (∀ entry ∈ terminalLog, terminalCache entry.1 = some entry.2) →
      (∀ input value, terminalCache input = some value →
        ∃ entry ∈ terminalLog, entry.1 = input ∧ entry.2 = value) →
      𝒟[(simulateQ (ι →ₒ Y).cachingOracle
          (suffix x terminalLog)).run terminalCache] {z | win z.1} ≤
        ((targetCount terminalCached * (terminalRemaining + overhead) : ℕ) : ENNReal) *
          (Nat.card Y : ENNReal)⁻¹) :
    𝒟[adaptivePrefixRunFrom (ι := ι) (Y := Y) (X := X) (R := R)
        suffix prefixComp cache log] {z | win z.1} ≤
      (adaptivePrefixPotential targetCount overhead remaining cached : ENNReal) *
        (Nat.card Y : ENNReal)⁻¹ := by
  let C := (Nat.card Y : ENNReal)
  induction prefixComp using OracleComp.inductionOn generalizing remaining cached cache log with
  | pure x =>
      have hsuffix := hterminal x remaining cached cache log (by simpa using hbound)
        hno hcacheBound hlogCache hcacheLog
      simp only [adaptivePrefixRunFrom, simulateQ_pure, StateT.run_pure, pure_bind]
      refine hsuffix.trans ?_
      change ((targetCount cached * (remaining + overhead) : ℕ) : ENNReal) * C⁻¹ ≤
        (adaptivePrefixPotential targetCount overhead remaining cached : ENNReal) * C⁻¹
      gcongr
      exact adaptivePrefixPotential_terminal_le targetCount overhead remaining cached
  | query_bind t next ih =>
      have hqueryBound : IsTotalQueryBound
          ((liftM ((ι →ₒ Y).query t) : OracleComp (ι →ₒ Y) _) >>= fun u =>
            next u >>= continuation) remaining := by
        simpa only [bind_assoc] using hbound
      rw [isTotalQueryBound_query_bind_iff] at hqueryBound
      obtain ⟨hremaining, hnext⟩ := hqueryBound
      by_cases hhit : ∃ value, cache t = some value
      · obtain ⟨value, hvalue⟩ := hhit
        have hrun : adaptivePrefixRunFrom (ι := ι) (Y := Y) (X := X) (R := R) suffix
            ((liftM ((ι →ₒ Y).query t) :
              OracleComp (ι →ₒ Y) _) >>= next) cache log =
            adaptivePrefixRunFrom (ι := ι) (Y := Y) (X := X) (R := R)
              suffix (next value) cache (log ++ [⟨t, value⟩]) := by
          simp only [adaptivePrefixRunFrom, OracleComp.run_simulateQ_query_bind,
            cachingLoggingOracle.run_some hvalue, pure_bind]
        rw [hrun]
        have hlogCache' : ∀ entry ∈ log ++ [⟨t, value⟩],
            cache entry.1 = some entry.2 := by
          exact QueryCache.log_consistent_append cache log t value hvalue hlogCache
        have hcacheLog' : ∀ input output, cache input = some output →
            ∃ entry ∈ log ++ [⟨t, value⟩], entry.1 = input ∧ entry.2 = output := by
          exact QueryCache.cache_covered_append cache log _ hcacheLog
        have hrec := ih value (remaining := remaining - 1) (cached := cached)
          (hnext value) (cache := cache) (log := log ++ [⟨t, value⟩])
          hno hcacheBound hlogCache' hcacheLog'
        refine hrec.trans ?_
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast adaptivePrefixPotential_hit_le
            targetCount overhead remaining cached
        · exact zero_le
      · push Not at hhit
        have hnone : cache t = none := Option.eq_none_iff_forall_ne_some.mpr hhit
        have hrun : adaptivePrefixRunFrom (ι := ι) (Y := Y) (X := X) (R := R) suffix
            ((liftM ((ι →ₒ Y).query t) :
              OracleComp (ι →ₒ Y) _) >>= next) cache log =
            (liftM ((ι →ₒ Y).query t) :
              OracleComp (ι →ₒ Y) _) >>= fun value =>
              adaptivePrefixRunFrom (ι := ι) (Y := Y) (X := X) (R := R)
                suffix (next value) (cache.cacheQuery t value)
                (log ++ [⟨t, value⟩]) := by
          simp only [adaptivePrefixRunFrom, OracleComp.run_simulateQ_query_bind,
            cachingLoggingOracle.run_none hnone]
          rfl
        rw [hrun]
        have hcollision : 𝒟[(liftM ((ι →ₒ Y).query t) :
              OracleComp (ι →ₒ Y) _)] {value | CacheHasCollision (cache.cacheQuery t value)} ≤
              (cached : ENNReal) * C⁻¹ := by
          classical
          let : Fintype Y := Fintype.ofFinite Y
          obtain ⟨keys, hkeysCard, hkeysMem⟩ := hcacheBound
          rw [hquery, ProbabilityTheory.uniformOn_univ_apply_setOf]
          have hbad := (OracleComp.card_responses_creating_cacheCollision_le
            (t := t) hno hkeysMem).trans hkeysCard
          calc
            _ ≤ (cached : ENNReal) / Fintype.card Y :=
              ENNReal.div_le_div_right (by exact_mod_cast hbad) _
            _ = (cached : ENNReal) * C⁻¹ := by
              rw [← Nat.card_eq_fintype_card, ENNReal.div_eq_inv_mul, mul_comm]
        have hcontinuation : ∀ value,
            ¬ CacheHasCollision (cache.cacheQuery t value) →
            𝒟[adaptivePrefixRunFrom (ι := ι) (Y := Y) (X := X) (R := R)
                suffix (next value) (cache.cacheQuery t value)
                (log ++ [⟨t, value⟩])] {z | win z.1} ≤
              (adaptivePrefixPotential targetCount overhead
                (remaining - 1) (cached + 1) : ENNReal) * C⁻¹ := by
          intro value hno'
          have hcacheBound' : ∃ keys : Finset ι, keys.card ≤ cached + 1 ∧
              ∀ input, (cache.cacheQuery t value) input ≠ none → input ∈ keys := by
            exact QueryCache.domain_bound_cacheQuery cache t value cached hcacheBound
          have hlogCache' : ∀ entry ∈ log ++ [⟨t, value⟩],
              (cache.cacheQuery t value) entry.1 = some entry.2 := by
            exact QueryCache.log_consistent_cacheQuery_append cache log t value hnone hlogCache
          have hcacheLog' : ∀ input output,
              (cache.cacheQuery t value) input = some output →
              ∃ entry ∈ log ++ [⟨t, value⟩], entry.1 = input ∧ entry.2 = output := by
            exact QueryCache.cache_covered_cacheQuery_append cache log t value hcacheLog
          have hrec := ih value (remaining := remaining - 1) (cached := cached + 1)
            (hnext value) (cache := cache.cacheQuery t value)
            (log := log ++ [⟨t, value⟩]) hno' hcacheBound' hlogCache' hcacheLog'
          exact hrec
        have hcombined := evalDist_bind_apply_le_add_of_bad
          (mx := (liftM ((ι →ₒ Y).query t) : OracleComp (ι →ₒ Y) Y))
          (f := fun value : Y => adaptivePrefixRunFrom
            (ι := ι) (Y := Y) (X := X) (R := R) suffix (next value)
            (cache.cacheQuery t value) (log ++ [⟨t, value⟩]))
          Measurable.of_discrete (bad := {value | CacheHasCollision (cache.cacheQuery t value)})
          MeasurableSet.of_discrete hwin hcollision (fun value hsafe => hcontinuation value hsafe)
        refine hcombined.trans ?_
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast adaptivePrefixPotential_miss_le
            targetCount overhead remaining cached hremaining
        · exact zero_le

/-- The bound of `measure_adaptivePrefixRunFrom_le` for probabilities under the answer distribution
`OracleSpec.UniformAnswerMeasure (ι →ₒ Y)`, which answers each query uniformly: the run wins with
probability at most `adaptivePrefixPotential targetCount overhead remaining cached / Nat.card Y`. -/
theorem prEvent_adaptivePrefixRunFrom_le
    [DecidableEq ι] [Finite Y] [UniformAnswerMeasure (ι →ₒ Y)]
    (suffix : X → (ι →ₒ Y).QueryLog → OracleComp (ι →ₒ Y) R)
    (continuation : X → OracleComp (ι →ₒ Y) C)
    (win : R → Prop) (targetCount : ℕ → ℕ) (overhead : ℕ)
    (prefixComp : OracleComp (ι →ₒ Y) X)
    (remaining cached : ℕ)
    (hbound : IsTotalQueryBound (prefixComp >>= continuation) remaining)
    (cache : (ι →ₒ Y).QueryCache)
    (log : (ι →ₒ Y).QueryLog)
    (hno : ¬ CacheHasCollision cache)
    (hcacheBound : ∃ keys : Finset ι, keys.card ≤ cached ∧
      ∀ input, cache input ≠ none → input ∈ keys)
    (hlogCache : ∀ entry ∈ log, cache entry.1 = some entry.2)
    (hcacheLog : ∀ input value, cache input = some value →
      ∃ entry ∈ log, entry.1 = input ∧ entry.2 = value)
    (hterminal : ∀ (x : X) (terminalRemaining terminalCached : ℕ)
        (terminalCache : (ι →ₒ Y).QueryCache)
        (terminalLog : (ι →ₒ Y).QueryLog),
      IsTotalQueryBound (continuation x) terminalRemaining →
      ¬ CacheHasCollision terminalCache →
      (∃ keys : Finset ι, keys.card ≤ terminalCached ∧
        ∀ input, terminalCache input ≠ none → input ∈ keys) →
      (∀ entry ∈ terminalLog, terminalCache entry.1 = some entry.2) →
      (∀ input value, terminalCache input = some value →
        ∃ entry ∈ terminalLog, entry.1 = input ∧ entry.2 = value) →
      Pr{let z ← (simulateQ (ι →ₒ Y).cachingOracle
          (suffix x terminalLog)).run terminalCache}[win z.1] ≤
        ((targetCount terminalCached * (terminalRemaining + overhead) : ℕ) : ENNReal) *
          (Nat.card Y : ENNReal)⁻¹) :
    Pr{let z ← adaptivePrefixRunFrom (ι := ι) (Y := Y) (X := X) (R := R)
        suffix prefixComp cache log}[win z.1] ≤
      (adaptivePrefixPotential targetCount overhead remaining cached : ENNReal) *
        (Nat.card Y : ENNReal)⁻¹ := by
  classical
  let : MeasurableSpace Y := ⊤
  let : MeasurableSpace (R × (ι →ₒ Y).QueryCache) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  refine measure_adaptivePrefixRunFrom_le
    (hquery := fun t => evalDist_liftM_query_uniform (spec := ι →ₒ Y) t) suffix continuation win
    MeasurableSet.of_discrete targetCount overhead prefixComp remaining cached hbound
    cache log hno hcacheBound hlogCache hcacheLog ?_
  intro x terminalRemaining terminalCached terminalCache terminalLog hq hn hb hl hc
  rw [← prEvent_eq_evalDist_of_discrete]
  exact hterminal x terminalRemaining terminalCached terminalCache terminalLog hq hn hb hl hc

end OracleComp
