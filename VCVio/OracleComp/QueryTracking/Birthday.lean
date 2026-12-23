/-
Copyright (c) 2026 James Waters. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James Waters
-/

module
public import VCVio.OracleComp.QueryTracking.Collision
public import ToMathlib.Data.ENNReal.Gauss
public import VCVio.OracleComp.EvalDist.Measure

/-!
# Birthday bounds for random-oracle collisions

This file bounds the probability that a computation making at most `n` oracle queries finds a
collision: two distinct inputs with equal answers (`OracleComp.LogHasCollision`,
`OracleComp.CacheHasCollision`). Probabilities use the answer distribution
`OracleSpec.UniformAnswerMeasure spec`, which answers every query made by the computation with an
independent uniform sample from its answer type. The query bound `n` counts every query,
including repeated ones (`OracleComp.IsTotalQueryBound`).

The bounds come in two forms.

* **Log collisions.** Run `oa` with `OracleSpec.loggingOracle` and look for a collision in the log.
  Each query, even one at an input queried before, gets a fresh uniform answer. A collision needs
  two distinct inputs, and a repeated query never counts.
* **Cache collisions.** Run `oa` with `OracleSpec.cachingOracle` from the empty cache and look for
  a collision in the final cache. A repeated query returns the cached answer, which makes this run
  a lazily sampled random oracle. Only cache misses add entries, and only they can create a
  collision.

When the oracles have answer types of different sizes, the bounds use the smallest one. The
hypothesis `hrange` says that `spec.Range default` is the smallest answer type, and the bounds
divide by its cardinality `Fintype.card (spec.Range default)`, written `|Range default|` below.

## Main statements

* `OracleComp.prEvent_pair_collision_le`: two fixed positions of the log have distinct inputs and
  equal answers with probability at most `1 / |Range default|`.
* `OracleComp.prEvent_logCollision_le_birthday_total_tight`: the log has a collision with
  probability at most `choose n 2 / |Range default|`, the number of pairs of positions divided by
  the size of the answer type.
* `OracleComp.prEvent_logCollision_le_birthday_total`: the same with the bound
  `n ^ 2 / (2 * |Range default|)`.
* `OracleComp.card_responses_creating_cacheCollision_le`: in a cache without collisions, caching
  an answer at one input creates a collision for at most `S.card` answers, where the finite set
  `S` contains every populated input.
* `OracleComp.prEvent_cacheCollision_le_birthday_total_tight`: the final cache has a collision with
  probability at most `n * (n - 1) / (2 * |Range default|)`.
* `OracleComp.prEvent_cacheCollision_le_birthday_total`: the same with the bound
  `n ^ 2 / (2 * |Range default|)`.
* `OracleComp.prEvent_cacheCollision_le_birthday`: with at most `t` queries at each of the
  `Fintype.card ι` inputs, the bound `(Fintype.card ι * t) ^ 2 / (2 * |Range default|)`.

## Implementation notes

The proofs follow the textbook birthday argument. A per-pair bound says that two fixed queries
with distinct inputs have equal answers with probability at most `1 / |Range default|`, and a
union bound over the pairs gives the total. The cache bound is proved by induction on the
computation: the `j`-th cache miss creates a collision with probability at most
`j / |Range default|`, and the sum over `j < n` is `n * (n - 1) / (2 * |Range default|)`.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal Finset

open scoped OracleSpec.PrimitiveQuery

namespace OracleComp

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

section logCollision

variable [UniformAnswerMeasure spec] [∀ t, Fintype (spec.Range t)]

/-! ## Per-pair collision bound

For two positions of the log with distinct inputs, the answers are equal with probability at most
`1 / |Range default|`, because each query gets an independent uniform answer. -/

/-- A uniform query answers with the only possible value of a predicate with probability at most
the inverse cardinality of its answer type. -/
private lemma prEvent_query_le_of_unique (t : spec.Domain) {p : spec.Range t → Prop}
    (hp : ∀ u v, p u → p v → u = v) :
    Pr{let u ← (query t : OracleComp spec (spec.Range t))}[p u] ≤
      (Fintype.card (spec.Range t) : ℝ≥0∞)⁻¹ := by
  classical
  rw [prEvent_liftM_query_eq_card_div, ← one_div]
  gcongr
  exact_mod_cast Finset.card_le_one.mpr fun a ha b hb =>
    hp a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

/-- A single uniform query hits a fixed sigma-typed entry with probability at most the inverse
cardinality of that entry's response type. -/
private lemma prEvent_query_mk_eq_le (t : spec.Domain)
    (entry : (t : spec.Domain) × spec.Range t) :
    Pr{let u ← (query t : OracleComp spec (spec.Range t))}[Sigma.mk t u = entry] ≤
      (Fintype.card (spec.Range entry.1) : ℝ≥0∞)⁻¹ := by
  obtain ⟨t', v⟩ := entry
  by_cases ht : t = t'
  · subst ht
    exact prEvent_query_le_of_unique t fun u v hu hv => by simpa using hu.trans hv.symm
  · exact (prEvent_eq_zero_of_forall_not _ _ fun u h => ht (congrArg Sigma.fst h)).trans_le bot_le

omit [∀ t, Fintype (spec.Range t)] in
/-- If every query satisfies `P`, read on its input and its answer, with probability at most `ε`,
then the `k`-th entry of the log of `oa` satisfies `P` with probability at most `ε`. -/
private lemma prEvent_exists_log_entry_le {α : Type} {P : (t : spec.Domain) × spec.Range t → Prop}
    {ε : ℝ≥0∞}
    (hP : ∀ t : spec.Domain,
      Pr{let u ← (query t : OracleComp spec (spec.Range t))}[P ⟨t, u⟩] ≤ ε)
    (oa : OracleComp spec α) (k : ℕ) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[∃ e, z.2[k]? = some e ∧ P e] ≤ ε := by
  induction oa using OracleComp.inductionOn generalizing k with
  | pure x =>
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_).trans_le bot_le
    obtain rfl : z = (x, []) := by simpa using hz
    simp
  | query_bind t mx ih =>
    rw [run_simulateQ_loggingOracle_query_bind]
    cases k with
    | zero =>
      refine (prEvent_bind_le_prEvent_of_forall_eq_zero _ _ (fun u => P ⟨t, u⟩) _
        fun u hu => ?_).trans (hP t)
      rw [prEvent_map]
      exact prEvent_eq_zero_of_forall_not _ _ fun z => by simpa using hu
    | succ k =>
      refine prEvent_bind_le_of_forall_le _ _ _ fun u => ?_
      simpa only [prEvent_map, List.getElem?_cons_succ] using ih u k

/-- Under uniform answers, the `k`-th entry of the log of `oa` is a fixed input-answer pair
`⟨t, v⟩` with probability at most `1 / Fintype.card (spec.Range t)`, because the answer at that
position is an independent uniform sample. -/
theorem prEvent_log_entry_eq_le {α : Type}
    (oa : OracleComp spec α)
    (k : ℕ) (entry : (t : spec.Domain) × spec.Range t) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[z.2[k]? = some entry] ≤
      (Fintype.card (spec.Range entry.1) : ℝ≥0∞)⁻¹ := by
  simpa using prEvent_exists_log_entry_le (P := (· = entry)) (prEvent_query_mk_eq_le · entry) oa k

/-- Under uniform answers, the `k`-th entry of the log of `oa` is a fixed input-answer pair with
probability at most `1 / |Range default|`, when `spec.Range default` is the smallest answer type.
The statement is the same event as `prEvent_log_entry_eq_le`.

It follows from `prEvent_log_entry_eq_le`, which gives `1 / |Range entry.1|`, and the hypothesis
`hrange`. -/
theorem prEvent_log_output_heq_le {α : Type}
    [Inhabited ι]
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    (oa : OracleComp spec α)
    (k : ℕ) (entry : (t : spec.Domain) × spec.Range t) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[z.2[k]? = some entry] ≤
      (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ :=
  (prEvent_log_entry_eq_le oa k entry).trans
    (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hrange entry.1)))

/-- Under uniform answers, the answer in the `k`-th entry of the log of `oa` equals a fixed value
`u₀ : spec.Range t₀` (compared with `HEq`) with probability at most `1 / |Range default|`, when
`spec.Range default` is the smallest answer type. Unlike `prEvent_log_entry_eq_le`, the event
does not constrain the input of the entry. -/
theorem prEvent_log_output_match_le {α : Type}
    [Inhabited ι]
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    (oa : OracleComp spec α)
    (k : ℕ) (t₀ : spec.Domain) (u₀ : spec.Range t₀) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[∃ (s : spec.Domain) (v : spec.Range s),
        z.2[k]? = some (⟨s, v⟩ : (t : spec.Domain) × spec.Range t) ∧ HEq u₀ v] ≤
      (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := by
  simpa only [Sigma.exists] using prEvent_exists_log_entry_le (P := fun e => HEq u₀ e.2)
    (fun t => (prEvent_query_le_of_unique t fun u v hu hv => eq_of_heq (hu.symm.trans hv)).trans
      (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hrange t)))) oa k

/-- **Per-pair collision bound.** Under uniform answers, for two distinct positions `i` and `j`
below `n`, the event that the log of `oa` has entries at both positions, with distinct inputs and
equal answers (compared with `HEq`), has probability at most `1 / |Range default|`. The
hypothesis `hrange` says that `spec.Range default` is the smallest answer type. -/
theorem prEvent_pair_collision_le {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    (i j : Fin n) (hij : i ≠ j) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[z.2.length > i.val ∧ z.2.length > j.val ∧
        z.2[i]?.bind (fun ei : (t : spec.Domain) × spec.Range t => z.2[j]?.map
          (fun ej : (t : spec.Domain) × spec.Range t => ei.1 ≠ ej.1 ∧ HEq ei.2 ej.2)) =
            some true] ≤
      (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := by
  refine le_trans (prEvent_mono _ _ _ fun z h => h.2.2) ?_
  suffices h : ∀ (β : Type) (ob : OracleComp spec β) (i j : ℕ) (_ : i ≠ j),
      Pr{let z ← (simulateQ loggingOracle ob).run}[z.2[i]?.bind
        (fun ei : (t : spec.Domain) × spec.Range t => z.2[j]?.map
          (fun ej : (t : spec.Domain) × spec.Range t => ei.1 ≠ ej.1 ∧ HEq ei.2 ej.2)) =
            some true] ≤
        (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ from
    h α oa i.val j.val (Fin.val_ne_of_ne hij)
  intro β ob
  induction ob using OracleComp.inductionOn with
  | pure x =>
    intro i j _
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_) bot_le
    simp only [simulateQ_pure, WriterT.run_pure', List.empty_eq, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz; simp at h
  | query_bind t mx ih =>
    intro i j hij
    rw [run_simulateQ_loggingOracle_query_bind]
    -- The matched output lives at position `k` in the log; both end cases reduce to
    -- `prEvent_log_output_match_le` after extracting the sigma entry.
    have key : ∀ (u : spec.Range t) (k : ℕ) (e : β × QueryLog spec → Prop),
        (∀ z, e z → ∃ s v, z.2[k]? = some ⟨s, v⟩ ∧ HEq u v) →
        Pr{let z ← (simulateQ loggingOracle (mx u)).run}[e z] ≤
          (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := fun u k e he =>
      (prEvent_mono _ _ _ he).trans (prEvent_log_output_match_le hrange (mx u) k t u)
    refine prEvent_bind_le_of_forall_le _ _ _ fun u => ?_
    rw [prEvent_map]
    match i, j, hij with
    | 0, 0, hij => exact absurd rfl hij
    | 0, j' + 1, _ =>
      refine key u j' _ fun z hev => ?_
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some] at hev
      match hz : z.2[j']? with
      | none => simp [hz] at hev
      | some ⟨s, v⟩ =>
        simp only [hz, Option.map_some] at hev
        change some (t ≠ s ∧ HEq u v) = some (true = true) at hev
        have hp : t ≠ s ∧ HEq u v := (Option.some.inj hev).symm ▸ rfl
        exact ⟨s, v, rfl, hp.2⟩
    | i' + 1, 0, _ =>
      refine key u i' _ fun z hev => ?_
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at hev
      match hz : z.2[i']? with
      | none => simp [hz] at hev
      | some ⟨s, v⟩ =>
        simp only [hz, Option.bind_some, Option.map_some] at hev
        change some (s ≠ t ∧ HEq v u) = some (true = true) at hev
        have hp : s ≠ t ∧ HEq v u := (Option.some.inj hev).symm ▸ rfl
        exact ⟨s, v, rfl, hp.2.symm⟩
    | i' + 1, j' + 1, hij =>
      simpa only [List.getElem?_cons_succ] using ih u i' j' (by lia)

/-! ## Birthday bound for the log

A log collision is a collision at some pair of positions. A union bound over the `choose n 2`
pairs of positions gives `choose n 2 / |Range default|`, which is at most
`n ^ 2 / (2 * |Range default|)`. -/

/-- **Birthday bound for the log.** Let `oa` make at most `n` queries in total, and let
`spec.Range default` be the smallest answer type. Under uniform answers, the log of `oa` has a
collision (two distinct inputs with equal answers) with probability at most
`choose n 2 / |Range default|`, the number of unordered pairs of query positions divided by the
size of the answer type. -/
theorem prEvent_logCollision_le_birthday_total_tight {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ)
    (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t)) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[LogHasCollision z.2] ≤
      (Nat.choose n 2 : ℝ≥0∞) / (Fintype.card (spec.Range default)) := by
  let E : Fin n × Fin n → α × QueryLog spec → Prop := fun ij z =>
    z.2.length > ij.1.val ∧ z.2.length > ij.2.val ∧
      z.2[ij.1]?.bind (fun ei => z.2[ij.2]?.map (fun ej =>
        ei.1 ≠ ej.1 ∧ HEq ei.2 ej.2)) = some true
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  have hcard : pairs.card = n.choose 2 := by
    rw [Fintype.card_product_filter_lt, Fintype.card_fin]
  rw [div_eq_mul_inv, ← hcard]
  refine (prEvent_mono_of_support _ _ (fun z => ∃ ij ∈ pairs, E ij z) ?_).trans
    (prEvent_exists_finset_le_card_mul pairs _ E fun ij hij =>
      prEvent_pair_collision_le oa n hrange ij.1 ij.2 (Finset.mem_filter.mp hij).2.ne)
  rintro z hz ⟨i, j, hij, hdist, heq⟩
  have hlen := log_length_le_of_mem_support_run_simulateQ hbound hz
  have key : ∀ a b : Fin z.2.length, a < b → z.2[a].1 ≠ z.2[b].1 → HEq z.2[a].2 z.2[b].2 →
      ∃ ij ∈ pairs, E ij z := fun a b hab hd he =>
    ⟨(a.castLE hlen, b.castLE hlen), by simpa [pairs] using hab, a.isLt, b.isLt, by
      simp_all⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact key i j hlt hdist heq
  · exact key j i hgt hdist.symm heq.symm

/-- Let `oa` make at most `n` queries in total. Under uniform answers, the log of `oa` has a
collision with probability at most `n ^ 2 / (2 * |Range default|)`. This is a weaker form of
`prEvent_logCollision_le_birthday_total_tight`. -/
theorem prEvent_logCollision_le_birthday_total {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ)
    (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t)) :
    Pr{let z ← (simulateQ loggingOracle oa).run}[LogHasCollision z.2] ≤
      (n ^ 2 : ℝ≥0∞) / (2 * Fintype.card (spec.Range default)) := by
  refine (prEvent_logCollision_le_birthday_total_tight oa n hbound hrange).trans ?_
  have hchoose : 2 * n.choose 2 ≤ n ^ 2 :=
    (n.descFactorial_eq_factorial_mul_choose 2).symm.trans_le (n.descFactorial_le_pow 2)
  rw [← ENNReal.mul_div_mul_left (c := 2) _ _ two_ne_zero ofNat_ne_top]
  gcongr
  exact_mod_cast hchoose

end logCollision

/-! ## Cache Collisions -/

section cacheCollision

variable [DecidableEq ι]

open Classical in
/-- Let `cache₀` have no collision, and let the finite set `S` contain every input that `cache₀`
populates. Then at most `S.card` answers `u` make `cache₀.cacheQuery t u` have a collision: a
collision created by the update must pair `u` with an answer already cached at another input.

The set `S` need only contain the populated inputs; it need not be exactly the set of them. An
adaptive birthday argument can then add one input to `S` after each cache miss. -/
theorem card_responses_creating_cacheCollision_le [∀ t, Fintype (spec.Range t)]
    {cache₀ : QueryCache spec} {t : spec.Domain}
    {S : Finset spec.Domain} (hnocoll : ¬CacheHasCollision cache₀)
    (hSmem : ∀ t', cache₀ t' ≠ none → t' ∈ S) :
    (Finset.univ.filter (fun u => CacheHasCollision (cache₀.cacheQuery t u))).card ≤ S.card := by
  have hmust : ∀ u, CacheHasCollision (cache₀.cacheQuery t u) →
      ∃ t' ∈ S, ∃ v : spec.Range t', cache₀ t' = some v ∧ HEq u v := by
    intro u ⟨t₁, t₂, u₁, u₂, hne, h1, h2, hequ⟩
    by_cases ht1 : t₁ = t
    · subst ht1
      rw [QueryCache.cacheQuery_of_ne _ _ hne.symm] at h2
      obtain rfl : u = u₁ := by simpa using h1
      exact ⟨t₂, hSmem _ (by simp [h2]), u₂, h2, hequ⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ ht1] at h1
      by_cases ht2 : t₂ = t
      · subst ht2
        obtain rfl : u = u₂ := by simpa using h2
        exact ⟨t₁, hSmem _ (by simp [h1]), u₁, h1, hequ.symm⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ ht2] at h2
        exact absurd ⟨t₁, t₂, u₁, u₂, hne, h1, h2, hequ⟩ hnocoll
  have : Nonempty spec.Domain := ⟨t⟩
  choose! f hfS hf using hmust
  refine Finset.card_le_card_of_injOn f (fun u hu => hfS u (Finset.mem_filter.mp hu).2)
    fun u₁ hu₁ u₂ hu₂ hfeq => ?_
  obtain ⟨v₁, hv₁, h₁⟩ := hf u₁ (Finset.mem_filter.mp hu₁).2
  obtain ⟨v₂, hv₂, h₂⟩ := hfeq.symm ▸ hf u₂ (Finset.mem_filter.mp hu₂).2
  cases hv₁.symm.trans hv₂
  exact eq_of_heq (h₁.trans h₂.symm)

private lemma run_simulateQ_cachingOracle_query_bind_of_hit {α : Type} {t : spec.Domain}
    {mx : spec.Range t → OracleComp spec α} {cache₀ : QueryCache spec} {v : spec.Range t}
    (hv : cache₀ t = some v) :
    (simulateQ cachingOracle (liftM (query t) >>= mx)).run cache₀ =
      (simulateQ cachingOracle (mx v)).run cache₀ := by
  rw [run_simulateQ_query_bind, cachingOracle.run_some hv, pure_bind]

private lemma run_simulateQ_cachingOracle_query_bind_of_miss {α : Type} {t : spec.Domain}
    {mx : spec.Range t → OracleComp spec α} {cache₀ : QueryCache spec}
    (ht_none : cache₀ t = none) :
    (simulateQ cachingOracle (liftM (query t) >>= mx)).run cache₀ =
      liftM (query t) >>= fun u =>
        (simulateQ cachingOracle (mx u)).run (cache₀.cacheQuery t u) := by
  rw [run_simulateQ_query_bind, cachingOracle.run_none ht_none, bind_map_left]

variable [UniformAnswerMeasure spec] [∀ t, Fintype (spec.Range t)]

/-- Run `ob`, which makes at most `m` queries, with `cachingOracle` from a cache `cache₀` that has
no collision and whose populated inputs lie in a set of at most `k` elements. Under uniform
answers, the final cache has a collision with probability at most
`∑ j ∈ range m, (k + j) / |Range default|`.

The induction generalizes over the starting cache and over `k`. A cache miss adds one input to
the set, which raises `k` to `k + 1` for the rest of the run. The hypothesis `hrange` says that
`spec.Range default` is the smallest answer type, which gives
`1 / |Range t| ≤ 1 / |Range default|` at every input `t`. The theorem
`prEvent_cacheCollision_le_birthday_total_tight` is the case `k = 0`. -/
private lemma prEvent_cacheCollision_run_le_sum_aux [Inhabited ι]
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t))
    {β : Type} (ob : OracleComp spec β) (m k : ℕ)
    (hm : IsTotalQueryBound ob m)
    (cache₀ : QueryCache spec)
    (hnocoll : ¬CacheHasCollision cache₀)
    (hbnd : ∃ S : Finset spec.Domain, S.card ≤ k ∧ ∀ t, cache₀ t ≠ none → t ∈ S) :
    Pr{let z ← (simulateQ cachingOracle ob).run cache₀}[CacheHasCollision z.2] ≤
      ∑ j ∈ range m, ((k + j : ℕ) : ℝ≥0∞) *
        (Fintype.card (spec.Range default) : ℝ≥0∞)⁻¹ := by
  let C := (Fintype.card (spec.Range default) : ℝ≥0∞)
  induction ob using OracleComp.inductionOn generalizing m k cache₀ with
  | pure x =>
    rw [simulateQ_pure]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_) bot_le
    change z ∈ support (pure (x, cache₀) : OracleComp _ _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hnocoll h
  | query_bind t mx ih =>
    rw [isTotalQueryBound_query_bind_iff] at hm
    obtain ⟨hpos, hrest⟩ := hm
    by_cases ht : ∃ v, cache₀ t = some v
    · obtain ⟨v, hv⟩ := ht
      rw [run_simulateQ_cachingOracle_query_bind_of_hit hv]
      calc Pr{let z ← (simulateQ cachingOracle (mx v)).run cache₀}[CacheHasCollision z.2]
          ≤ ∑ j ∈ range (m - 1), ((k + j : ℕ) : ℝ≥0∞) * C⁻¹ :=
            ih v (m - 1) k (hrest v) cache₀ hnocoll hbnd
        _ ≤ ∑ j ∈ range m, ((k + j : ℕ) : ℝ≥0∞) * C⁻¹ :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le m 1))
    · push Not at ht
      have ht_none : cache₀ t = none := Option.eq_none_iff_forall_ne_some.mpr ht
      rw [run_simulateQ_cachingOracle_query_bind_of_miss ht_none]
      have hε₁ : Pr{let u ← (query t : OracleComp spec (spec.Range t))}[CacheHasCollision
          (cache₀.cacheQuery t u)] ≤ (k : ℝ≥0∞) * C⁻¹ := by
        classical
        obtain ⟨S, hScard, hSmem⟩ := hbnd
        rw [prEvent_liftM_query_eq_card_div]
        have hbad_le_k :=
          (card_responses_creating_cacheCollision_le (t := t) hnocoll hSmem).trans hScard
        calc (↑(Finset.univ.filter (fun u => CacheHasCollision (cache₀.cacheQuery t u))).card :
                ℝ≥0∞) / ↑(Fintype.card (spec.Range t))
            ≤ (k : ℝ≥0∞) / ↑(Fintype.card (spec.Range t)) :=
              ENNReal.div_le_div_right (by exact_mod_cast hbad_le_k) _
          _ ≤ (k : ℝ≥0∞) * C⁻¹ := by
              rw [ENNReal.div_eq_inv_mul, mul_comm]
              gcongr
              change (Fintype.card (spec.Range default) : ℝ≥0∞) ≤ ↑(Fintype.card (spec.Range t))
              exact_mod_cast hrange t
      have hε₂ : ∀ u ∈ support (query t : OracleComp spec (spec.Range t)),
          ¬CacheHasCollision (cache₀.cacheQuery t u) →
          Pr{let z ← (simulateQ cachingOracle (mx u)).run
                 (cache₀.cacheQuery t u)}[CacheHasCollision z.2] ≤
              ∑ j ∈ range (m - 1), ((k + 1 + j : ℕ) : ℝ≥0∞) * C⁻¹ := by
        intro u _ hnocoll'
        apply ih u (m - 1) (k + 1) (hrest u) _ hnocoll'
        obtain ⟨S, hScard, hSmem⟩ := hbnd
        exact ⟨insert t S,
          le_trans (Finset.card_insert_le t S) (by lia),
          fun t' ht' => by
            by_cases heq : t' = t
            · exact heq ▸ Finset.mem_insert_self _ S
            · rw [QueryCache.cacheQuery_of_ne cache₀ _ heq] at ht'
              exact Finset.mem_insert_of_mem (hSmem t' ht')⟩
      calc Pr{let z ← (query t : OracleComp spec (spec.Range t)) >>= fun u =>
              (simulateQ cachingOracle (mx u)).run
                (cache₀.cacheQuery t u)}[CacheHasCollision z.2]
          ≤ (k : ℝ≥0∞) * C⁻¹ + ∑ j ∈ range (m - 1), ((k + 1 + j : ℕ) : ℝ≥0∞) * C⁻¹ :=
            (prEvent_bind_le_prEvent_add_of_support _ _
              (fun u => CacheHasCollision (cache₀.cacheQuery t u)) _ hε₂).trans
              (add_le_add hε₁ le_rfl)
        _ = ∑ j ∈ range m, ((k + j : ℕ) : ℝ≥0∞) * C⁻¹ := by
            conv_rhs => rw [show m = (m - 1) + 1 from by lia]
            rw [Finset.sum_range_succ' (fun j => ((k + j : ℕ) : ℝ≥0∞) * C⁻¹)]
            simp only [Nat.add_zero]
            rw [add_comm, Finset.sum_congr rfl fun j _ => by
              rw [show k + 1 + j = k + (j + 1) from by lia]]

/-- **Birthday bound for the cache.** Let `oa` make at most `n` queries in total, counting
repeated ones, and let `spec.Range default` be the smallest answer type. Run `oa` with
`cachingOracle` from the empty cache, with uniform answers. The final cache has a collision (two
distinct inputs with equal answers) with probability at most `n * (n - 1) / (2 * |Range default|)`.
-/
theorem prEvent_cacheCollision_le_birthday_total_tight {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ)
    (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t)) :
    Pr{let z ← (simulateQ cachingOracle oa).run ∅}[CacheHasCollision z.2] ≤
      ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 * Fintype.card (spec.Range default)) := by
  rw [← ENNReal.gauss_sum_inv_eq]
  simpa using prEvent_cacheCollision_run_le_sum_aux hrange oa n 0 hbound ∅
    (by simp [CacheHasCollision]) ⟨∅, by simp⟩

/-- Let `oa` make at most `n` queries in total. Run with `cachingOracle` from the empty cache and
uniform answers, the final cache has a collision with probability at most
`n ^ 2 / (2 * |Range default|)`. This is a weaker form of
`prEvent_cacheCollision_le_birthday_total_tight`. -/
theorem prEvent_cacheCollision_le_birthday_total {α : Type}
    [Inhabited ι]
    (oa : OracleComp spec α)
    (n : ℕ)
    (hbound : IsTotalQueryBound oa n)
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t)) :
    Pr{let z ← (simulateQ cachingOracle oa).run ∅}[CacheHasCollision z.2] ≤
      (n ^ 2 : ℝ≥0∞) / (2 * Fintype.card (spec.Range default)) := by
  refine (prEvent_cacheCollision_le_birthday_total_tight oa n hbound hrange).trans ?_
  gcongr
  exact_mod_cast (Nat.mul_le_mul_left n n.pred_le).trans_eq (sq n).symm

/-! ## Bounds from a per-input query bound -/

/-- Let `oa` make at most `t` queries at each input, for a finite input type `ι`. Run with
`cachingOracle` from the empty cache and uniform answers, the final cache has a collision with
probability at most `(Fintype.card ι * t) ^ 2 / (2 * |Range default|)`. The proof bounds the
total number of queries by `Fintype.card ι * t` and applies
`prEvent_cacheCollision_le_birthday_total`. -/
theorem prEvent_cacheCollision_le_birthday {α : Type} {t : ℕ}
    [Inhabited ι] [Fintype ι]
    (oa : OracleComp spec α)
    (hbound : IsPerIndexQueryBound oa (fun _ => t))
    (hrange : ∀ t, Fintype.card (spec.Range default) ≤ Fintype.card (spec.Range t)) :
    Pr{let z ← (simulateQ cachingOracle oa).run ∅}[CacheHasCollision z.2] ≤
      ((Fintype.card ι * t) ^ 2 : ℝ≥0∞) / (2 * Fintype.card (spec.Range default)) := by
  have htotal := IsTotalQueryBound.of_perIndex hbound
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at htotal
  exact_mod_cast prEvent_cacheCollision_le_birthday_total oa _ htotal hrange

end cacheCollision

end OracleComp
