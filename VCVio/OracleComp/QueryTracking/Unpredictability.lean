/-
Copyright (c) 2026 James Waters. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James Waters, Quang Dao
-/

module
public import VCVio.OracleComp.QueryTracking.Birthday
public import VCVio.OracleComp.QueryTracking.ProgrammingOracle
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Fresh answers of a random oracle and unpredictable samples

This file bounds the probability that a lazily sampled random oracle gives a fresh query a
particular answer. A computation `oa` runs with `OracleSpec.cachingOracle` from a cache `cache₀`.
Probabilities use the answer distribution `OracleSpec.UniformAnswerMeasure spec`: each cache miss
is answered with an independent uniform sample, and a repeated query returns the cached answer.
A *fresh hit* on a target value `v₀` is an input that is not in `cache₀` but is cached with an
answer equal to `v₀` (compared with `HEq`) at the end of the run. If `oa` makes at most `n`
queries in total, counting repeated ones, and `cache₀` caches `v₀` at no more than one input,
there is a fresh hit with probability at most `n / |Range default|`. Here `|Range default|` is
`Fintype.card (spec.Range default)`, and the hypothesis `hrange` says that `spec.Range default` is
the smallest answer type. For a finite set `targets` of values the bound is
`targets.card * n / |Range default|`.

The file also defines `OracleComp.HasUnpredictableSample samples β`: every outcome of the
probabilistic computation `samples` has probability at most `β`. It says that `samples` has
min-entropy at least `log₂ (1 / β)` bits.

## Main definitions

* `OracleComp.HasUnpredictableSample samples β`: every outcome of `samples` has probability at
  most `β`.

## Main statements

* `OracleComp.prEvent_fresh_cachingOracle_query`: one query at an input `t` that is not cached
  returns a given answer `u`, and caches it, with probability `1 / Fintype.card (spec.Range t)`.
* `OracleComp.prEvent_cache_has_value_le_of_unique_preimage`: if at most one input of `cache₀`
  has the cached answer `v₀`, a fresh hit on `v₀` has probability at most `n / |Range default|`.
* `OracleComp.prEvent_cache_hits_targets_le_of_unique_preimage`: if each value in `targets` is
  cached at no more than one input of `cache₀`, a fresh hit on some value in `targets` has
  probability at most `targets.card * n / |Range default|`.
* `OracleComp.prEvent_cache_hits_targets_le_of_noCollision_homogeneous`: the same bound for a
  single oracle `ι →ₒ Y` and a cache `cache₀` without collisions, with `Nat.card Y` in place of
  `|Range default|`.
* `OracleComp.HasUnpredictableSample.uniformSample`: the uniform sample `$ᵗ α` from a finite type
  gives each outcome probability at most `1 / Fintype.card α`.
* `OracleComp.HasUnpredictableSample.mono`: a sample with bound `β` also has every larger bound.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal Finset

open scoped OracleSpec.PrimitiveQuery

universe u

namespace OracleComp

/-! ## Unpredictability -/

section Unpredictability

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [UniformAnswerMeasure spec] [∀ t, Fintype (spec.Range t)]

/-- **Fresh query uniformity.** Under uniform answers, one query to `cachingOracle` at an input `t`
that `cache₀` does not contain returns the answer `u` and the cache `cache₀.cacheQuery t u` with
probability exactly `1 / Fintype.card (spec.Range t)`. -/
theorem prEvent_fresh_cachingOracle_query
    (t : spec.Domain) (u : spec.Range t)
    (cache₀ : QueryCache spec) (hfresh : cache₀ t = none) :
    Pr{let z ← (cachingOracle t).run cache₀}[z = (u, cache₀.cacheQuery t u)] =
      (Fintype.card (spec.Range t) : ℝ≥0∞)⁻¹ := by
  classical
  have hevent (u' : spec.Range t) :
      (u', cache₀.cacheQuery t u') = (u, cache₀.cacheQuery t u) ↔ u' = u :=
    ⟨congrArg Prod.fst, fun h => h ▸ rfl⟩
  rw [cachingOracle.run_none hfresh, prEvent_map]
  simp only [hevent]
  rw [prEvent_liftM_query_eq_card_div, Finset.filter_eq' Finset.univ u]
  simp

/-- **Fresh-hit bound.** Let `oa` make at most `n` queries in total, let `spec.Range default` be the
smallest answer type, and start from any cache.
Run `oa` with `cachingOracle` from `cache₀`, with uniform answers. Then the probability that some
input absent from `cache₀` ends up cached with an answer equal to `v₀` is at most
`n / Fintype.card (spec.Range default)`.

Each cache miss is an independent uniform answer, which equals `v₀` with probability at most
`1 / Fintype.card (spec.Range default)`. A union bound over the at most `n` misses gives the
result. In an extractor argument, it bounds the case in which the adversary hits a target value
with a fresh query. -/
theorem prEvent_cache_has_value_le_from_cache {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ) (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    (v₀ : spec.Range default)
    (cache₀ : QueryCache spec) :
    Pr{let z ← (simulateQ cachingOracle oa).run cache₀}[∃ t₀ : spec.Domain,
        ∃ v : spec.Range t₀, z.2 t₀ = some v ∧ cache₀ t₀ = none ∧ HEq v v₀] ≤
      (n : ℝ≥0∞) * (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := by
  classical
  have hhit (t : ι) : Pr{let u ← (liftM (query t) : OracleComp spec (spec.Range t))}[HEq u v₀] ≤
      (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := by
    rw [prEvent_liftM_query_eq_card_div, ← one_div]
    gcongr
    · exact_mod_cast Finset.card_le_one.2
        (by simpa using fun a ha b hb => eq_of_heq (ha.trans hb.symm))
    · exact hrange t
  induction oa using OracleComp.inductionOn generalizing n cache₀ with
  | pure x => exact (prEvent_eq_zero_of_forall_mem_support _ _ (by simp; grind)).trans_le bot_le
  | query_bind t mx ih =>
    obtain ⟨hpos, hrest⟩ := isTotalQueryBound_query_bind_iff.1 hbound
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hpos
    rcases ht : cache₀ t with _ | v
    · rw [run_simulateQ_query_bind, cachingOracle.run_none ht, bind_map_left, Nat.cast_succ,
        add_mul, one_mul, add_comm]
      refine (prEvent_bind_le_prEvent_add_of_support _ _ (HEq · v₀) _ fun u _ hu => ?_).trans
        (add_le_add_left (hhit t) _)
      refine (prEvent_mono_of_support _ _ _ fun z hz ⟨t', v, hv, hn, hb⟩ => ?_).trans
        (ih u n (hrest u) (cache₀.cacheQuery t u))
      have := simulateQ_cachingOracle_cache_le (mx u) _ _ hz (cache₀.cacheQuery_self t u)
      grind
    · rw [run_simulateQ_query_bind, cachingOracle.run_some ht, pure_bind]
      exact (ih v n (hrest v) cache₀).trans (by gcongr; simp)

/-- A single target with a unique preimage in the initial cache. -/
theorem prEvent_cache_has_value_le_of_unique_preimage {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ) (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    (v₀ : spec.Range default)
    (cache₀ : QueryCache spec)
    (hunique_v₀ :
      ∀ t₀ t₁ : spec.Domain,
        ∀ v₁ : spec.Range t₀, ∀ v₂ : spec.Range t₁,
          cache₀ t₀ = some v₁ →
          cache₀ t₁ = some v₂ →
          HEq v₁ v₀ →
          HEq v₂ v₀ →
          t₀ = t₁) :
    Pr{let z ← (simulateQ cachingOracle oa).run cache₀}[∃ t₀ : spec.Domain,
        ∃ v : spec.Range t₀, z.2 t₀ = some v ∧ cache₀ t₀ = none ∧ HEq v v₀] ≤
      (n : ℝ≥0∞) * (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := by
  have _ := hunique_v₀
  exact prEvent_cache_has_value_le_from_cache oa n hbound hrange v₀ cache₀

/-- The fresh-hit bound `n / |Range default|` of `prEvent_cache_has_value_le_of_unique_preimage`
for an initial cache without collisions, which caches `v₀` at no more than one input. -/
theorem prEvent_cache_has_value_le_of_noCollision {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ) (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    (v₀ : spec.Range default)
    (cache₀ : QueryCache spec)
    (hno : ¬ CacheHasCollision cache₀) :
    Pr{let z ← (simulateQ cachingOracle oa).run cache₀}[∃ t₀ : spec.Domain,
        ∃ v : spec.Range t₀, z.2 t₀ = some v ∧ cache₀ t₀ = none ∧ HEq v v₀] ≤
      (n : ℝ≥0∞) * (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ :=
  prEvent_cache_has_value_le_of_unique_preimage oa n hbound hrange v₀ cache₀
    fun _ _ _ v₂ hcache₀ hcache₁ hheq₀ hheq₁ =>
      cache_lookup_eq_of_noCollision hno hcache₀ ⟨v₂, hcache₁, hheq₁.trans hheq₀.symm⟩

/-- The fresh-hit bound `n / |Range default|` of `prEvent_cache_has_value_le_of_unique_preimage`
for an initial cache that caches no answer equal to `v₀`. -/
theorem prEvent_cache_has_value_le {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ) (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    (v₀ : spec.Range default)
    (cache₀ : QueryCache spec)
    (hno_v₀ : ∀ t₀ : spec.Domain, ∀ v : spec.Range t₀, cache₀ t₀ = some v → ¬HEq v v₀) :
    Pr{let z ← (simulateQ cachingOracle oa).run cache₀}[∃ t₀ : spec.Domain,
        ∃ v : spec.Range t₀, z.2 t₀ = some v ∧ cache₀ t₀ = none ∧ HEq v v₀] ≤
      (n : ℝ≥0∞) * (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ :=
  prEvent_cache_has_value_le_of_unique_preimage oa n hbound hrange v₀ cache₀
    fun t₀ _ v₁ _ hcache₁ _ hheq₁ _ => (hno_v₀ t₀ v₁ hcache₁ hheq₁).elim

/-- **Fresh-hit bound for a finite set of targets.** Let `oa` make at most `n` queries in total,
let `spec.Range default` be the smallest answer type, and start from any cache.
Run `oa` with `cachingOracle` from `cache₀`, with uniform answers. Then the probability
that some input absent from `cache₀` ends up cached with an answer
in `targets` is at most `targets.card * n / Fintype.card (spec.Range default)`.

`targets.card` counts distinct output values, not positions or labels carrying those values.
A consumer that starts from a positional collection can deduplicate its values into a `Finset`
and then weaken the result using the corresponding cardinality bound. -/
theorem prEvent_cache_hits_targets_le_from_cache {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ) (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    (targets : Finset (spec.Range default))
    (cache₀ : QueryCache spec) :
    Pr{let z ← (simulateQ cachingOracle oa).run cache₀}[∃ v₀ ∈ targets, ∃ t₀ : spec.Domain,
        ∃ v : spec.Range t₀, z.2 t₀ = some v ∧ cache₀ t₀ = none ∧ HEq v v₀] ≤
      ((targets.card * n : ℕ) : ℝ≥0∞) *
        (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := by
  refine (prEvent_exists_finset_le targets _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ _ fun v₀ _ => prEvent_cache_has_value_le_from_cache
      oa n hbound hrange v₀ cache₀).trans_eq ?_
  simp [mul_assoc]

/-- A finite target set with a unique preimage in the initial cache. -/
theorem prEvent_cache_hits_targets_le_of_unique_preimage {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ) (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    (targets : Finset (spec.Range default))
    (cache₀ : QueryCache spec)
    (hunique : ∀ v₀ ∈ targets,
      ∀ t₀ t₁ : spec.Domain,
        ∀ v₁ : spec.Range t₀, ∀ v₂ : spec.Range t₁,
          cache₀ t₀ = some v₁ →
          cache₀ t₁ = some v₂ →
          HEq v₁ v₀ →
          HEq v₂ v₀ →
          t₀ = t₁) :
    Pr{let z ← (simulateQ cachingOracle oa).run cache₀}[∃ v₀ ∈ targets, ∃ t₀ : spec.Domain,
        ∃ v : spec.Range t₀, z.2 t₀ = some v ∧ cache₀ t₀ = none ∧ HEq v v₀] ≤
      ((targets.card * n : ℕ) : ℝ≥0∞) *
        (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := by
  have _ := hunique
  exact prEvent_cache_hits_targets_le_from_cache oa n hbound hrange targets cache₀

/-- The bound `targets.card * n / |Range default|` of
`prEvent_cache_hits_targets_le_of_unique_preimage` for an initial cache without collisions, which
caches each target value at no more than one input. -/
theorem prEvent_cache_hits_targets_le_of_noCollision {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ) (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    (targets : Finset (spec.Range default))
    (cache₀ : QueryCache spec)
    (hno : ¬ CacheHasCollision cache₀) :
    Pr{let z ← (simulateQ cachingOracle oa).run cache₀}[∃ v₀ ∈ targets, ∃ t₀ : spec.Domain,
        ∃ v : spec.Range t₀, z.2 t₀ = some v ∧ cache₀ t₀ = none ∧ HEq v v₀] ≤
      ((targets.card * n : ℕ) : ℝ≥0∞) *
        (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ :=
  prEvent_cache_hits_targets_le_of_unique_preimage oa n hbound hrange targets cache₀
    fun _ _ _ _ _ v₂ hcache₀ hcache₁ hheq₀ hheq₁ =>
      cache_lookup_eq_of_noCollision hno hcache₀ ⟨v₂, hcache₁, hheq₁.trans hheq₀.symm⟩

end Unpredictability

/-- Fresh-hit bound for a single oracle `ι →ₒ Y` with answers in a finite type `Y`. Let `oa` make
at most `n` queries in total, and run it with `cachingOracle` from a cache `cache₀` without
collisions, with uniform answers. Then the probability that some input absent from `cache₀` ends
up cached with an answer in `targets` is at most `targets.card * n / Nat.card Y`.

Unlike `prEvent_cache_hits_targets_le_of_noCollision`, it does not assume `Inhabited ι`. When `ι`
is empty the event is impossible. -/
theorem prEvent_cache_hits_targets_le_of_noCollision_homogeneous
    {ι Y α : Type} [DecidableEq ι] [Finite Y]
    [UniformAnswerMeasure (ι →ₒ Y)]
    (oa : OracleComp (ι →ₒ Y) α)
    (n : ℕ) (hbound : IsTotalQueryBound oa n)
    (targets : Finset Y)
    (cache₀ : (ι →ₒ Y).QueryCache)
    (hno : ¬ CacheHasCollision cache₀) :
    Pr{let z ← (simulateQ (ι →ₒ Y).cachingOracle oa).run cache₀}[∃ target ∈ targets,
        ∃ input : ι, ∃ value : Y, z.2 input = some value ∧ cache₀ input = none ∧
          value = target] ≤
      ((targets.card * n : ℕ) : ℝ≥0∞) * (Nat.card Y : ℝ≥0∞)⁻¹ := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  cases isEmpty_or_nonempty ι with
  | inl _ =>
      exact (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨_, _, input, _⟩ => isEmptyElim input).trans_le
        zero_le
  | inr hnonempty =>
      let _ : Inhabited ι := Classical.inhabited_of_nonempty hnonempty
      simpa only [Nat.card_eq_fintype_card, heq_eq_eq] using
        prEvent_cache_hits_targets_le_of_noCollision
          (spec := ι →ₒ Y) oa n hbound (fun _ => le_rfl) targets cache₀ hno

/-! ## `HasUnpredictableSample` -/

/-- A probabilistic computation `samples : ProbComp α` is **`β`-unpredictable** if every outcome
has probability at most `β`, that is, `∀ x, Pr{let y ← samples}[y = x] ≤ β`. This says that
`samples` has min-entropy at least `log₂ (1 / β)` bits. It is a structure with one field, and
`OracleComp.hasUnpredictableSample_iff` unfolds it. -/
@[mk_iff]
structure HasUnpredictableSample {α : Type} (samples : ProbComp α) (β : ℝ≥0∞) : Prop where
  prob_le : ∀ x : α, Pr{let y ← samples}[y = x] ≤ β

namespace HasUnpredictableSample

variable {α : Type} {samples : ProbComp α} {β β' : ℝ≥0∞}

/-- Monotonicity in the bound: a `β`-unpredictable sample is also `β'`-unpredictable for any
`β' ≥ β`. -/
lemma mono (h : HasUnpredictableSample samples β) (hβ : β ≤ β') :
    HasUnpredictableSample samples β' :=
  ⟨fun x => (h.prob_le x).trans hβ⟩

/-- The uniform sample `$ᵗ α` from a finite type `α` is `(Fintype.card α)⁻¹`-unpredictable. -/
lemma uniformSample {α : Type} [SampleableType α] [Fintype α] :
    HasUnpredictableSample ($ᵗ α) ((Fintype.card α : ℝ≥0∞)⁻¹) :=
  ⟨fun x => (SampleableType.prEvent_uniformSample_eq_singleton x).le⟩

end HasUnpredictableSample

end OracleComp
