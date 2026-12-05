/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.ROMRules

/-! # Probability bounds for the random oracle

Facts about `lawSt`, the law of a program over the lazily sampled random oracle `hashSpec k`
(`ROMRules.lean`), for bounding the probability of bad events in random-oracle games.

* `lawSt_bind`: the law of a sequenced program is the bind of the laws.
* `extends_of_mem_support_lawSt`: a run only ever adds entries to the cache.
* `lawSt_fresh_eq_le`: an entry absent from the starting cache ends up with any given value
  with probability at most `2⁻ᵏ`.
* `lawSt_fresh_hit_le`: a program making at most `n` queries creates a fresh entry with a
  given value with probability at most `n · 2⁻ᵏ`.
* `lawSt_collision_le`: a program making at most `n` queries, from a collision-free cache with
  at most `m` entries, ends with a collision with probability at most
  `(∑ j < n, (m + j)) · 2⁻ᵏ` (the birthday bound).

Probabilities are written with `PMF.toOuterMeasure`. -/

@[expose] public section

namespace Foxglove

open Interp OracleSpec OracleComp
open scoped ENNReal

noncomputable section

variable {k : ℕ}

/-- The cache of the random oracle `hashSpec k`. -/
abbrev Cache (k : ℕ) := (hashSpec k).QueryCache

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

/-- `BitVec k` has `2 ^ k` elements. -/
lemma card_bitVec (k : ℕ) : Fintype.card (BitVec k) = 2 ^ k := by
  rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]

/-- Bounding an event after a uniform draw of a `BitVec k` by the average of pointwise bounds. -/
lemma uniform_bind_le (h : BitVec k → PMF β) (s : Set β) (g : BitVec k → ℝ≥0∞)
    (hg : ∀ u, (h u).toOuterMeasure s ≤ g u) :
    ((PMF.unifFintype (BitVec k)).bind h).toOuterMeasure s ≤ (∑ u, g u) / 2 ^ k := by
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [PMF.unifFintype_apply, card_bitVec]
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
def Extends (c c' : Cache k) : Prop := ∀ x u, c x = some u → c' x = some u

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
  rw [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul, Nat.cast_pow,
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

/-- **Fresh hits on a target.**  A program making at most `n` queries creates a fresh cache
entry with value `y` with probability at most `n · 2⁻ᵏ`. -/
lemma lawSt_fresh_hit_le (oa : OracleComp (hashSpec k) α) (n : ℕ)
    (hn : IsTotalQueryBound oa n) (c : Cache k) (y : BitVec k) :
    (lawSt oa c).toOuterMeasure {v | ∃ x, c x = none ∧ v.2 x = some y}
      ≤ n * (2 ^ k)⁻¹ := by
  induction oa generalizing c n with
  | pure a =>
    change (PMF.pure (a, c)).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
    · exact bot_le
    · rintro ⟨x, hx, hx'⟩
      cases hx.symm.trans hx'
  | queryBind q g ih =>
    obtain ⟨hpos, hg⟩ := (isTotalQueryBound_query_bind_iff (t := q) (mx := g)).1 hn
    rw [lawSt_queryBind]
    unfold hashQueryLaw
    cases hq : c q with
    | some u =>
      rw [PMF.pure_bind]
      refine (ih u (n - 1) (hg u) c).trans ?_
      gcongr
      exact Nat.sub_le n 1
    | none =>
      rw [PMF.bind_map]
      refine (uniform_bind_le _ _
        (fun u ↦ (if u = y then 1 else 0) + ((n - 1 : ℕ) : ℝ≥0∞) * (2 ^ k)⁻¹)
        fun u ↦ ?_).trans (le_of_eq ?_)
      · by_cases huy : u = y
        · rw [ite_eq_left huy]
          exact (toOuterMeasure_le_one _ _).trans le_self_add
        · rw [ite_eq_right huy, zero_add]
          refine le_trans (PMF.toOuterMeasure_mono _ ?_) (ih u (n - 1) (hg u) _)
          rintro v ⟨⟨x, hx, hxy⟩, hv⟩
          refine ⟨x, ?_, hxy⟩
          by_cases hxq : x = q
          · subst hxq
            have := lawSt_cacheQuery_self hv
            rw [this] at hxy
            exact absurd (Option.some_injective _ hxy) huy
          · exact (QueryCache.cacheQuery_of_ne c u hxq).trans hx
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y, ite_eq_left (Finset.mem_univ y),
          ENNReal.add_div, sum_const_div_two_pow, one_div]
        have hn1 : (n : ℝ≥0∞) = 1 + ((n - 1 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (by omega : n = 1 + (n - 1))
        rw [hn1, add_mul, one_mul]

end Fresh

/-! ### Collisions -/

section Collision

open Classical

variable {α : Type}

/-- Two distinct queries with the same answer. -/
def HasCollision (c : Cache k) : Prop :=
  ∃ x x' : List Bool, x ≠ x' ∧ ∃ y : BitVec k, c x = some y ∧ c x' = some y

/-- The birthday sum `∑ j < n, (m + j)`. -/
def birthday (n m : ℕ) : ℕ := ∑ j ∈ Finset.range n, (m + j)

lemma birthday_succ (n m : ℕ) : birthday (n + 1) m = m + birthday n (m + 1) := by
  unfold birthday
  rw [Finset.sum_range_succ', add_zero, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by omega

lemma birthday_mono {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') : birthday n m ≤ birthday n' m' :=
  le_trans (Finset.sum_le_sum fun j _ ↦ by omega)
    (Finset.sum_le_sum_of_subset (Finset.range_mono hn))

/-- At most `|D|` answers are already taken by the keys in `D`. -/
lemma sum_taken_le (c : Cache k) (D : Finset (List Bool)) :
    ∑ u : BitVec k, (if ∃ x ∈ D, c x = some u then (1 : ℝ≥0∞) else 0) ≤ D.card := by
  calc ∑ u : BitVec k, (if ∃ x ∈ D, c x = some u then (1 : ℝ≥0∞) else 0)
      ≤ ∑ u : BitVec k, ∑ x ∈ D, (if c x = some u then (1 : ℝ≥0∞) else 0) :=
        Finset.sum_le_sum fun u _ ↦ by
          split_ifs with h
          · obtain ⟨x, hx, hxu⟩ := h
            exact le_trans (by rw [ite_eq_left hxu]) (Finset.single_le_sum
              (f := fun x ↦ if c x = some u then (1 : ℝ≥0∞) else 0) (fun _ _ ↦ bot_le) hx)
          · exact bot_le
    _ = ∑ x ∈ D, ∑ u : BitVec k, (if c x = some u then (1 : ℝ≥0∞) else 0) := Finset.sum_comm
    _ ≤ ∑ _x ∈ D, (1 : ℝ≥0∞) := Finset.sum_le_sum fun x _ ↦ by
        cases hx : c x with
        | none => simp
        | some w =>
          rw [Finset.sum_eq_single (w : BitVec k)
            (fun u _ hu ↦ ite_eq_right fun h ↦ hu (Option.some_injective _ h).symm)
            (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    _ = D.card := by simp

/-- **The birthday bound.**  A program making at most `n` queries, from a collision-free
cache whose keys lie in `D`, ends with a collision with probability at most
`birthday n |D| · 2⁻ᵏ`: the `j`-th fresh answer must avoid the `|D| + j` answers already
taken. -/
lemma lawSt_collision_le (oa : OracleComp (hashSpec k) α) (n : ℕ)
    (hn : IsTotalQueryBound oa n) (c : Cache k) (D : Finset (List Bool))
    (hD : ∀ x, c x ≠ none → x ∈ D) (hc : ¬HasCollision c) :
    (lawSt oa c).toOuterMeasure {v | HasCollision v.2}
      ≤ (birthday n D.card : ℝ≥0∞) * (2 ^ k)⁻¹ := by
  induction oa generalizing c n D with
  | pure a =>
    change (PMF.pure (a, c)).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_pure_apply,
      ite_eq_right (show (a, c) ∉ {v : α × Cache k | HasCollision v.2} from hc)]
    exact bot_le
  | queryBind q g ih =>
    obtain ⟨hpos, hg⟩ := (isTotalQueryBound_query_bind_iff (t := q) (mx := g)).1 hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [lawSt_queryBind]
    unfold hashQueryLaw
    cases hq : c q with
    | some u =>
      rw [PMF.pure_bind]
      refine (ih u n (hg u) c D hD hc).trans ?_
      gcongr
      exact birthday_mono (Nat.le_succ n) le_rfl
    | none =>
      rw [PMF.bind_map]
      refine (uniform_bind_le _ _
        (fun u ↦ (if ∃ x ∈ D, c x = some u then 1 else 0)
          + (birthday n (D.card + 1) : ℝ≥0∞) * (2 ^ k)⁻¹)
        fun u ↦ ?_).trans ?_
      · split_ifs with htaken
        · exact (toOuterMeasure_le_one _ _).trans le_self_add
        · rw [zero_add]
          -- the new cache is still collision-free, and its keys lie in `insert q D`
          have hD' : ∀ x, c.cacheQuery q u x ≠ none → x ∈ insert q D := by
            intro x hx
            by_cases hxq : x = q
            · exact hxq ▸ Finset.mem_insert_self q D
            · rw [QueryCache.cacheQuery_of_ne c u hxq] at hx
              exact Finset.mem_insert_of_mem (hD x hx)
          have hc' : ¬HasCollision (c.cacheQuery q u) := by
            rintro ⟨x, x', hne, y, hx, hx'⟩
            have key : ∀ z, z ≠ q → c.cacheQuery q u z = some y → q ≠ z → False := by
              intro z hz hzy _
              rw [QueryCache.cacheQuery_of_ne c u hz] at hzy
              exact htaken ⟨z, hD z (by rw [hzy]; simp), by
                rw [hzy]
                by_cases hxq : x = q
                · subst hxq
                  rw [QueryCache.cacheQuery_self] at hx
                  rw [hx]
                · by_cases hx'q : x' = q
                  · subst hx'q
                    rw [QueryCache.cacheQuery_self] at hx'
                    rw [hx']
                  · rw [QueryCache.cacheQuery_of_ne c u hxq] at hx
                    rw [QueryCache.cacheQuery_of_ne c u hx'q] at hx'
                    exact absurd ⟨x, x', hne, y, hx, hx'⟩ hc⟩
            by_cases hxq : x = q
            · exact key x' (fun h ↦ hne (hxq.trans h.symm)) hx' (fun h ↦ hne (hxq.trans h))
            · exact key x hxq hx (Ne.symm hxq)
          refine (ih u n (hg u) _ (insert q D) hD' hc').trans ?_
          gcongr
          exact birthday_mono le_rfl (Finset.card_insert_le q D)
      · rw [Finset.sum_add_distrib, ENNReal.add_div, sum_const_div_two_pow, birthday_succ,
          Nat.cast_add, add_mul]
        gcongr
        rw [ENNReal.div_eq_inv_mul, mul_comm]
        gcongr
        exact sum_taken_le c D

end Collision

end

end Foxglove
