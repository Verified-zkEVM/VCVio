/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.Bridge
public import VCVio.OracleComp.QueryTracking.Birthday
public import VCVio.OracleComp.QueryTracking.Unpredictability
public import ToMathlib.Data.BitVec

/-! # Probability bounds for the random oracle

Facts about `lawSt`, the law of a program over the lazily sampled random oracle `hashSpec k`
(`ROMRules.lean`), for bounding the probability of bad events in random-oracle games.

* `lawSt_bind`: the law of a sequenced program is the bind of the laws.
* `extends_of_mem_support_lawSt`: a run only ever adds entries to the cache.
* `lawSt_fresh_eq_le`: an entry absent from the starting cache ends up with any given value
  with probability at most `2⁻ᵏ`.
* `lawSt_fresh_hit_le`: a program making at most `n` queries, from a cache without a
  collision, creates a fresh entry with a given value with probability at most `n · 2⁻ᵏ`.
* `lawSt_collision_le`: a program making at most `n` queries, from the empty cache, ends with a
  collision with probability at most `n (n - 1) / (2 · 2ᵏ)` (the birthday bound).

The last two are VCVio's bounds for `cachingOracle`
(`OracleComp.prEvent_cache_hits_targets_le_of_noCollision_homogeneous`,
`OracleComp.prEvent_cacheCollision_le_birthday_total_tight`), which hold for `lawSt` by
`prEvent_cachingOracle_run_eq_lawSt`.  A collision is VCVio's `OracleComp.CacheHasCollision`.

Probabilities are written with `PMF.toOuterMeasure`. -/

public section

namespace Foxglove

open Interp OracleSpec OracleComp
open scoped ENNReal

noncomputable section

variable {k : ℕ}

/-! ### Generic bounds on `PMF` events -/

section PMFBounds

variable {α β : Type}

lemma toOuterMeasure_le_one (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 := by
  rw [← (PMF.toOuterMeasure_apply_eq_one_iff p Set.univ).2 (Set.subset_univ _)]
  exact MeasureTheory.measure_mono (Set.subset_univ s)

/-- Bounding an event of a bind: the probability that the first stage lands in `T`, plus a
bound `ε` on the event's probability from every other point of its support. -/
lemma toOuterMeasure_bind_le (p : PMF α) (f : α → PMF β) (s : Set β) (T : Set α) (ε : ℝ≥0∞)
    (h : ∀ a ∈ p.support, a ∉ T → (f a).toOuterMeasure s ≤ ε) :
    (p.bind f).toOuterMeasure s ≤ p.toOuterMeasure T + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  calc ∑' a, p a * (f a).toOuterMeasure s
      ≤ ∑' a, (T.indicator p a + p a * ε) := tsum_le_tsum fun a ↦ by
        by_cases hs : a ∈ p.support
        · by_cases hT : a ∈ T
          · rw [Set.indicator_of_mem hT]
            exact le_add_right (mul_le_of_le_one_right' (toOuterMeasure_le_one _ _))
          · rw [Set.indicator_of_notMem hT, zero_add]
            exact mul_le_mul_right (h a hs hT) _
        · rw [(PMF.mem_support_iff p a).not_left.mp hs]
          simp
    _ = ∑' a, T.indicator p a + ε := by
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Bounding an event of a bind uniformly over the support of the first stage. -/
lemma toOuterMeasure_bind_le_of_forall (p : PMF α) (f : α → PMF β) (s : Set β) (ε : ℝ≥0∞)
    (h : ∀ a ∈ p.support, (f a).toOuterMeasure s ≤ ε) :
    (p.bind f).toOuterMeasure s ≤ ε := by
  simpa using toOuterMeasure_bind_le p f s ∅ ε fun a ha _ ↦ h a ha

/-- Bounding an event after a uniform draw of a `BitVec k` by the average of pointwise bounds. -/
lemma uniform_bind_le (h : BitVec k → PMF β) (s : Set β) (g : BitVec k → ℝ≥0∞)
    (hg : ∀ u, (h u).toOuterMeasure s ≤ g u) :
    ((PMF.unifFintype (BitVec k)).bind h).toOuterMeasure s ≤ (∑ u, g u) / 2 ^ k := by
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [PMF.unifFintype_apply, Fintype.card_bitVec]
  push_cast
  exact mul_le_mul_right (hg u) _

end PMFBounds

/-! ### The structure of `lawSt` -/

section Structure

variable {α β : Type}

lemma lawSt_pure (a : α) (c : Cache k) :
    lawSt (pure a : OracleComp (hashSpec k) α) c = δ (a, c) :=
  rfl

lemma lawSt_bind (oa : OracleComp (hashSpec k) α) (f : α → OracleComp (hashSpec k) β)
    (c : Cache k) :
    lawSt (oa >>= f) c = (lawSt oa c).bind fun v ↦ lawSt (f v.1) v.2 := by
  induction oa generalizing c with
  | pure a => exact (PMF.pure_bind (a, c) fun v ↦ lawSt (f v.1) v.2).symm
  | queryBind q g ih =>
    change lawSt (OracleComp.queryBind q fun u ↦ g u >>= f) c = _
    rw [lawSt_queryBind, lawSt_queryBind, PMF.bind_bind]
    exact congrArg _ (funext fun v ↦ ih v.1 v.2)

lemma lawSt_map (f : α → β) (oa : OracleComp (hashSpec k) α) (c : Cache k) :
    lawSt (f <$> oa) c = PMF.map (Prod.map f id) (lawSt oa c) := by
  rw [map_eq_bind_pure_comp, lawSt_bind, PMF.map]
  rfl

/-- `c'` keeps every entry of `c`. -/
@[expose] def Extends (c c' : Cache k) : Prop := ∀ x u, c x = some u → c' x = some u

lemma Extends.refl (c : Cache k) : Extends c c := fun _ _ h ↦ h

lemma Extends.trans {c₁ c₂ c₃ : Cache k} (h₁ : Extends c₁ c₂) (h₂ : Extends c₂ c₃) :
    Extends c₁ c₃ := fun x u h ↦ h₂ x u (h₁ x u h)

/-- What one query can do: answer from the cache, or draw a fresh answer and record it. -/
lemma mem_support_hashQueryLaw {c : Cache k} {q : List Bool}
    {v : BitVec k × Cache k} (hv : v ∈ (hashQueryLaw c q).support) :
    (c q = some v.1 ∧ v.2 = c) ∨ (c q = none ∧ v.2 = c.cacheQuery q v.1) := by
  unfold hashQueryLaw at hv
  cases hc : c q with
  | some u =>
    rw [hc] at hv
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hv
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    rw [hc] at hv
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    exact Or.inr ⟨rfl, rfl⟩

lemma extends_cacheQuery {c : Cache k} {q : List Bool} (h : c q = none) (u : BitVec k) :
    Extends c (c.cacheQuery q u) := by
  intro x a hx
  have hne : x ≠ q := by rintro rfl; rw [h] at hx; cases hx
  exact (QueryCache.cacheQuery_of_ne c u hne).trans hx

lemma extends_of_mem_support_hashQueryLaw {c : Cache k} {q : List Bool}
    {v : BitVec k × Cache k} (hv : v ∈ (hashQueryLaw c q).support) : Extends c v.2 := by
  rcases mem_support_hashQueryLaw hv with ⟨-, h⟩ | ⟨hq, h⟩
  · rw [h]; exact Extends.refl c
  · rw [h]; exact extends_cacheQuery hq _

/-- **A run only adds to the cache.** -/
lemma extends_of_mem_support_lawSt {oa : OracleComp (hashSpec k) α} {c : Cache k}
    {v : α × Cache k} (hv : v ∈ (lawSt oa c).support) : Extends c v.2 := by
  induction oa generalizing c with
  | pure a =>
    change v ∈ (PMF.pure (a, c)).support at hv
    rw [(PMF.mem_support_pure_iff _ _).1 hv]
    exact Extends.refl c
  | queryBind q g ih =>
    rw [lawSt_queryBind, PMF.mem_support_bind_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    exact (extends_of_mem_support_hashQueryLaw hw).trans (ih w.1 hv)

end Structure

/-! ### Fresh entries -/

section Fresh

variable {α : Type}

/-- Summing a constant over `BitVec k` and dividing by `2 ^ k` gives the constant back. -/
lemma sum_const_div_two_pow (a : ℝ≥0∞) : (∑ _u : BitVec k, a) / 2 ^ k = a := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_bitVec, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_comm, mul_div_assoc,
    ENNReal.div_self (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    mul_one]

/-- After a fresh query of `q` answered `u`, every later cache maps `q` to `u`. -/
lemma lawSt_cacheQuery_self {oa : OracleComp (hashSpec k) α} {c : Cache k} {q : List Bool}
    {u : BitVec k} {v : α × Cache k}
    (hv : v ∈ (lawSt oa (c.cacheQuery q u)).support) : v.2 q = some u :=
  extends_of_mem_support_lawSt hv q u (QueryCache.cacheQuery_self c q u)

/-- **A fresh entry takes a given value with probability at most `2⁻ᵏ`.**  If `x` is absent
from the starting cache, the run ends with `x ↦ y` with probability at most `2⁻ᵏ`, however
many queries the program makes: `x` is answered once, uniformly, and kept. -/
lemma lawSt_fresh_eq_le (oa : OracleComp (hashSpec k) α) (c : Cache k) (x : List Bool)
    (y : BitVec k) (hx : c x = none) :
    (lawSt oa c).toOuterMeasure {v | v.2 x = some y} ≤ (2 ^ k)⁻¹ := by
  induction oa generalizing c with
  | pure a =>
    change (PMF.pure (a, c)).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by simp [hx])]
    exact bot_le
  | queryBind q g ih =>
    rw [lawSt_queryBind]
    unfold hashQueryLaw
    cases hq : c q with
    | some u =>
      rw [PMF.pure_bind]
      exact ih u c hx
    | none =>
      rw [PMF.bind_map]
      by_cases hqx : q = x
      · subst hqx
        refine (uniform_bind_le _ _ (fun u ↦ if u = y then 1 else 0) fun u ↦ ?_).trans ?_
        · split_ifs with huy
          · exact toOuterMeasure_le_one _ _
          · refine le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 ?_)
            refine Set.disjoint_left.2 fun v hv hvy ↦ huy ?_
            have := lawSt_cacheQuery_self hv
            rw [Set.mem_ofPred_eq, this] at hvy
            exact Option.some_injective _ hvy
        · rw [Finset.sum_ite_eq' Finset.univ y, ite_eq_left (Finset.mem_univ y), one_div]
      · refine (uniform_bind_le _ _ (fun _ ↦ (2 ^ k)⁻¹) fun u ↦ ih u _ ?_).trans
          (le_of_eq (sum_const_div_two_pow _))
        exact (QueryCache.cacheQuery_of_ne c u (Ne.symm hqx)).trans hx

/-- A cache that keeps every entry of a cache with a collision has a collision. -/
lemma cacheHasCollision_of_extends {c c' : Cache k} (h : Extends c c')
    (hc : CacheHasCollision c) : CacheHasCollision c' := by
  obtain ⟨x, x', y, y', hne, hx, hx', hy⟩ := hc
  exact ⟨x, x', y, y', hne, h x y hx, h x' y' hx', hy⟩

/-- **Fresh hits on a target.**  A program making at most `n` queries, from a cache without a
collision, creates a fresh cache entry with value `y` with probability at most `n · 2⁻ᵏ`.
This is VCVio's `prEvent_cache_hits_targets_le_of_noCollision_homogeneous` for the single
target `y`, read on `lawSt` by `prEvent_cachingOracle_run_eq_lawSt`. -/
lemma lawSt_fresh_hit_le (oa : OracleComp (hashSpec k) α) (n : ℕ)
    (hn : IsTotalQueryBound oa n) (c : Cache k) (hc : ¬CacheHasCollision c) (y : BitVec k) :
    (lawSt oa c).toOuterMeasure {v | ∃ x, c x = none ∧ v.2 x = some y}
      ≤ n * (2 ^ k)⁻¹ := by
  let : UniformAnswerMeasure (hashSpec k) := UniformAnswerMeasure.ofFiniteNonempty _
  rw [← prEvent_cachingOracle_run_eq_lawSt]
  refine (prEvent_mono _ _ _ fun v ⟨x, hx, hxy⟩ ↦ ?_).trans
    ((prEvent_cache_hits_targets_le_of_noCollision_homogeneous oa n hn {y} c hc).trans_eq ?_)
  · simp [Nat.card_eq_fintype_card, Fintype.card_bitVec]
  · exact ⟨y, Finset.mem_singleton_self y, x, y, hxy, hx, rfl⟩

end Fresh

/-! ### Collisions -/

section Collision

variable {α : Type}

/-- **The birthday bound.**  A program making at most `n` queries, from the empty cache, ends
with a collision with probability at most `n (n - 1) / (2 · 2ᵏ)`.  This is VCVio's
`prEvent_cacheCollision_le_birthday_total_tight`, read on `lawSt` by
`prEvent_cachingOracle_run_eq_lawSt`. -/
lemma lawSt_collision_le (oa : OracleComp (hashSpec k) α) (n : ℕ)
    (hn : IsTotalQueryBound oa n) :
    (lawSt oa ∅).toOuterMeasure {v | CacheHasCollision v.2}
      ≤ ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 * 2 ^ k) := by
  let : UniformAnswerMeasure (hashSpec k) := UniformAnswerMeasure.ofFiniteNonempty _
  rw [← prEvent_cachingOracle_run_eq_lawSt]
  refine (prEvent_cacheCollision_le_birthday_total_tight oa n hn fun _ ↦ le_rfl).trans_eq ?_
  simp [Fintype.card_bitVec]

end Collision

end

end Foxglove
