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

The cache-sensitive fold `adaptivePrefixCost` follows a known reply on a cache hit and
maximizes over the possible replies on a miss. `adaptivePrefixCost_le` bounds this fold by
a potential independent of the program via `PFunctor.FreeM.wpFold_const_le`.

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

lemma adaptivePrefixPotential_terminal_le
    (targetCount : ℕ → ℕ) (overhead remaining cached : ℕ) :
    targetCount cached * (remaining + overhead) ≤
      adaptivePrefixPotential targetCount overhead remaining cached := by
  rw [← adaptivePrefixEnergy_zero]
  exact Finset.le_sup (by simp)

lemma adaptivePrefixPotential_hit_le
    (targetCount : ℕ → ℕ) (overhead remaining cached : ℕ) :
    adaptivePrefixPotential targetCount overhead (remaining - 1) cached ≤
      adaptivePrefixPotential targetCount overhead remaining cached :=
  (Finset.sup_mono_fun fun _ _ => adaptivePrefixEnergy_hit_le ..).trans
    (Finset.sup_mono (Finset.range_mono (by omega)))

lemma adaptivePrefixPotential_miss_le
    (targetCount : ℕ → ℕ) (overhead remaining cached : ℕ) (hremaining : 0 < remaining) :
    cached + adaptivePrefixPotential targetCount overhead (remaining - 1) (cached + 1) ≤
      adaptivePrefixPotential targetCount overhead remaining cached := by
  rw [adaptivePrefixPotential, Finset.add_sup (by simp)]
  refine Finset.sup_le fun prefixMisses hprefix => ?_
  rw [adaptivePrefixEnergy_miss_eq]
  apply Finset.le_sup
  simp only [Finset.mem_range] at hprefix ⊢
  omega

/-- An adaptive query consumes one unit of the remaining budget. Hits take the cached
branch. On a miss we charge one possible collision per occupied key and take the largest
continuation over fresh replies, updating the cache before entering the continuation. -/
noncomputable def adaptivePrefixStep [DecidableEq ι] [Finite Y] :
    PFunctor.OpSpec (ι →ₒ Y).toPFunctor (ℕ → ℕ → (ι →ₒ Y).QueryCache → ℕ) :=
  fun t next remaining cached cache =>
    let _ : Fintype Y := Fintype.ofFinite Y
    if remaining = 0 then 0 else
    match cache t with
    | some v => next v (remaining - 1) cached cache
    | none => cached + Finset.univ.sup fun v : Y =>
        next v (remaining - 1) (cached + 1) (cache.cacheQuery t v)

theorem adaptivePrefixStep_mono [DecidableEq ι] [Finite Y] :
    (adaptivePrefixStep (ι := ι) (Y := Y)).Monotone := by
  intro t k k' h m n cache
  simp only [adaptivePrefixStep]
  split
  · exact le_rfl
  split
  · exact h _ _ _ _
  · exact Nat.add_le_add_left (Finset.sup_mono_fun fun v _ => h v _ _ _) _

/-- The cost of the actual prefix tree and starting cache, with the suffix charged only
at the leaves. An exhausted budget at a non-leaf is unreachable under the query bound. -/
noncomputable def adaptivePrefixCost [DecidableEq ι] [Finite Y]
    (targetCount : ℕ → ℕ) (overhead : ℕ) (program : OracleComp (ι →ₒ Y) X) :
    ℕ → ℕ → (ι →ₒ Y).QueryCache → ℕ :=
  PFunctor.FreeM.wpFold adaptivePrefixStep program
    fun _ remaining cached _ => targetCount cached * (remaining + overhead)

/-- The potential is a uniform upper bound on the cache-sensitive fold.
The hit and miss inequalities are the two local obligations of fold fusion. -/
theorem adaptivePrefixCost_le [DecidableEq ι] [Finite Y]
    (targetCount : ℕ → ℕ) (overhead : ℕ) (program : OracleComp (ι →ₒ Y) X)
    (remaining cached : ℕ) (cache : (ι →ₒ Y).QueryCache) :
    adaptivePrefixCost targetCount overhead program remaining cached cache ≤
      adaptivePrefixPotential targetCount overhead remaining cached := by
  let Φ : ℕ → ℕ → (ι →ₒ Y).QueryCache → ℕ :=
    fun m n _ => adaptivePrefixPotential targetCount overhead m n
  have step : ∀ t, adaptivePrefixStep (ι := ι) (Y := Y) t (fun _ => Φ) ≤ Φ := by
    intro t m n c
    simp only [adaptivePrefixStep, Φ]
    split
    · exact Nat.zero_le _
    next hm =>
      split
      · exact adaptivePrefixPotential_hit_le ..
      · exact le_trans (Nat.add_le_add_left
          (Finset.sup_le fun _ _ => le_rfl) _)
          (adaptivePrefixPotential_miss_le _ _ _ _ (Nat.pos_of_ne_zero hm))
  have stop : adaptivePrefixCost targetCount overhead program ≤
      PFunctor.FreeM.wpFold adaptivePrefixStep program (fun _ => Φ) :=
    PFunctor.FreeM.wpFold_mono adaptivePrefixStep_mono program
      (fun _ m n _ => adaptivePrefixPotential_terminal_le targetCount overhead m n)
  exact (stop.trans (PFunctor.FreeM.wpFold_const_le adaptivePrefixStep_mono step program))
    remaining cached cache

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

/-- Bound the winning mass by the cache-sensitive cost of this particular prefix. -/
theorem measure_adaptivePrefixRunFrom_le_cost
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
      (adaptivePrefixCost targetCount overhead prefixComp remaining cached cache : ENNReal) *
        (Nat.card Y : ENNReal)⁻¹ := by
  induction prefixComp using OracleComp.inductionOn generalizing remaining cached cache log with
  | pure x =>
    simp only [adaptivePrefixRunFrom, simulateQ_pure, StateT.run_pure, pure_bind]
    exact hterminal x remaining cached cache log (by simpa using hbound) hno hcacheBound
      hlogCache hcacheLog
  | query_bind t next ih =>
    rw [bind_assoc, isTotalQueryBound_query_bind_iff] at hbound
    obtain ⟨hremaining, hnext⟩ := hbound
    let : Fintype Y := .ofFinite Y
    have step : adaptivePrefixCost targetCount overhead
        ((liftM ((ι →ₒ Y).query t)) >>= next) remaining cached cache =
        adaptivePrefixStep (ι := ι) (Y := Y) t
          (fun v => adaptivePrefixCost targetCount overhead (next v)) remaining cached cache := rfl
    rw [step]
    simp only [adaptivePrefixStep, ite_eq_right (Nat.ne_of_gt hremaining)]
    rcases ht : cache t with _ | v
    · have hrun : adaptivePrefixRunFrom suffix ((liftM ((ι →ₒ Y).query t)) >>= next) cache log =
          (liftM ((ι →ₒ Y).query t) : OracleComp (ι →ₒ Y) Y) >>= fun v =>
            adaptivePrefixRunFrom suffix (next v) (cache.cacheQuery t v) (log ++ [⟨t, v⟩]) := by
        simp only [adaptivePrefixRunFrom, OracleComp.run_simulateQ_query_bind,
          cachingLoggingOracle.run_none ht]
        rfl
      rw [hrun]
      refine (evalDist_bind_apply_le_add_of_bad _ _ Measurable.of_discrete
        (bad := {v | CacheHasCollision (cache.cacheQuery t v)})
        (ε₁ := cached * (Nat.card Y : ENNReal)⁻¹) MeasurableSet.of_discrete hwin ?_ fun v hv =>
          (ih v _ (cached + 1) (hnext v) _ _ hv
            (QueryCache.domain_bound_cacheQuery cache t v cached hcacheBound)
            (QueryCache.log_consistent_cacheQuery_append cache log t v ht hlogCache)
            (QueryCache.cache_covered_cacheQuery_append cache log t v hcacheLog)).trans
            (mul_le_mul_left (Nat.cast_le.mpr (Finset.le_sup (f := fun y : Y =>
              adaptivePrefixCost targetCount overhead (next y) (remaining - 1) (cached + 1)
                (cache.cacheQuery t y)) (Finset.mem_univ v))) _)).trans ?_
      · classical
        obtain ⟨keys, hcard, hmem⟩ := hcacheBound
        rw [hquery, ProbabilityTheory.uniformOn_univ_apply_setOf, Nat.card_eq_fintype_card,
          ← div_eq_mul_inv]
        gcongr
        exact (card_responses_creating_cacheCollision_le (t := t) hno hmem).trans hcard
      · simp [← add_mul]
    · have hrun : adaptivePrefixRunFrom suffix ((liftM ((ι →ₒ Y).query t)) >>= next) cache log =
          adaptivePrefixRunFrom suffix (next v) cache (log ++ [⟨t, v⟩]) := by
        simp only [adaptivePrefixRunFrom, OracleComp.run_simulateQ_query_bind,
          cachingLoggingOracle.run_some ht, pure_bind]
      rw [hrun]
      exact ih v _ cached (hnext v) cache _ hno hcacheBound
        (QueryCache.log_consistent_append cache log t v ht hlogCache)
        (QueryCache.cache_covered_append cache log _ hcacheLog)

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
  refine (measure_adaptivePrefixRunFrom_le_cost hquery suffix continuation win hwin
    targetCount overhead prefixComp remaining cached hbound cache log hno hcacheBound
    hlogCache hcacheLog hterminal).trans ?_
  gcongr
  exact adaptivePrefixCost_le ..

/-- The probability of winning after this prefix is bounded by its cache-sensitive
cost divided by the answer space size. Hits spend budget and follow the recorded branch. -/
theorem prEvent_adaptivePrefixRunFrom_le_cost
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
      (adaptivePrefixCost targetCount overhead prefixComp remaining cached cache : ENNReal) *
        (Nat.card Y : ENNReal)⁻¹ := by
  let : MeasurableSpace Y := ⊤
  let : MeasurableSpace (R × (ι →ₒ Y).QueryCache) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  exact measure_adaptivePrefixRunFrom_le_cost
    (hquery := fun t => evalDist_liftM_query_uniform (spec := ι →ₒ Y) t) suffix continuation win
    MeasurableSet.of_discrete targetCount overhead prefixComp remaining cached hbound
    cache log hno hcacheBound hlogCache hcacheLog
    (by simpa only [prEvent_eq_evalDist_of_discrete] using hterminal)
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
  refine (prEvent_adaptivePrefixRunFrom_le_cost suffix continuation win targetCount overhead
    prefixComp remaining cached hbound cache log hno hcacheBound
    hlogCache hcacheLog hterminal).trans ?_
  gcongr
  exact adaptivePrefixCost_le ..

/-- A uniform fresh reply can collide with an occupied key or hit a target
chosen from the history before the draw. -/
theorem uniformOn_cacheHasCollision_or_mem_le {Query : Type}
    [DecidableEq Query] [Finite Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (query : Query)
    {cache : (Query →ₒ Y).QueryCache} (hno : ¬ CacheHasCollision cache) {cached : ℕ}
    (hcacheBound : ∃ keys : Finset Query, keys.card ≤ cached ∧
      ∀ input, cache input ≠ none → input ∈ keys)
    (target : Finset Y) :
    ProbabilityTheory.uniformOn Set.univ
        {response : Y | CacheHasCollision (cache.cacheQuery query response) ∨ response ∈ target} ≤
      ((cached + target.card : ℕ) : ENNReal) * (Nat.card Y : ENNReal)⁻¹ := by
  classical
  let : Fintype Y := Fintype.ofFinite Y
  obtain ⟨keys, hkeysCard, hkeysMem⟩ := hcacheBound
  rw [ProbabilityTheory.uniformOn_univ_apply_setOf]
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

end OracleComp
