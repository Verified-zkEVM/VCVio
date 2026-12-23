/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.Birthday
public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedPotential
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Birthday bound at an adaptive stopping time

A miss from a cache with `k` entries adds `k` pairs of entries, and its reply repeats a cached one
with probability at most `k / N`, where every reply type has at least `N` elements. The miss pays
for its new pairs whatever the reply, so the client may stop on any reply. Repeated reads add no
entry and are free.

The domain may be infinite, as for an oracle on byte strings. The potential of an infinite cache is
infinite, and a run from the empty cache reaches only finite ones.

## Main statements

* `OracleComp.prEvent_romImpl_collision_le_expected_pairs`: the collision probability is at most the
  expected number of pairs of entries in the final cache, divided by `N`.
* `OracleComp.prEvent_romImpl_collision_le_choose`: if the final cache never has more than `q`
  entries, the collision probability is at most `q.choose 2 / N`. A bound on the number of hash
  queries gives the hypothesis through
  `OracleComp.enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle`.
-/

public section
open OracleSpec
open scoped ENNReal

namespace OracleComp
variable {ι α : Type} {spec : OracleSpec.{0, 0} ι} {N : ℕ}

/-- The number of unordered pairs of cache entries, divided by `N`; infinite at an infinite cache.
`pairPotential_eq_choose_div` evaluates it at a finite cache. -/
noncomputable def pairPotential (N : ℕ) (c : spec.QueryCache) : ℝ≥0∞ :=
  c.enncard * (c.enncard - 1) / (2 * N)

/-- The pair potential grows with the number of entries. -/
theorem pairPotential_mono {c d : spec.QueryCache} (h : c.enncard ≤ d.enncard) :
    pairPotential N c ≤ pairPotential N d := by
  unfold pairPotential
  gcongr

private theorem mul_sub_one_div (n : ℕ) :
    (n * (n - 1) / (2 * N) : ℝ≥0∞) = (n.choose 2 : ℝ≥0∞) / N := by
  have two : (n * (n - 1) : ℝ≥0∞) = 2 * (n.choose 2 : ℕ) := by
    rw [Nat.choose_two_right]
    exact_mod_cast (Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd).symm
  rw [two, ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]

/-- A cache with `n` entries has `n.choose 2` pairs. -/
theorem pairPotential_eq_choose_div {n : ℕ} {c : spec.QueryCache} (h : c.enncard = n) :
    pairPotential N c = (n.choose 2 : ℝ≥0∞) / N := by
  rw [pairPotential, h, mul_sub_one_div]

/-- A cache with at most `n` entries has at most `n.choose 2` pairs. -/
theorem pairPotential_le_choose_div {n : ℕ} {c : spec.QueryCache} (h : c.enncard ≤ n) :
    pairPotential N c ≤ (n.choose 2 : ℝ≥0∞) / N := by
  rw [← mul_sub_one_div, pairPotential]
  gcongr

private theorem not_cacheHasCollision_empty : ¬CacheHasCollision (∅ : spec.QueryCache) := by
  simp [CacheHasCollision]

variable [DecidableEq ι]

/-- Each new entry forms one pair with every entry already present. -/
theorem pairPotential_cacheQuery {c : spec.QueryCache} {t : ι} (u : spec.Range t)
    (h : c t = none) :
    pairPotential N (c.cacheQuery t u) = c.enncard / N + pairPotential N c := by
  have pairs : (c.enncard + 1) * c.enncard = 2 * c.enncard + c.enncard * (c.enncard - 1) := by
    rcases eq_or_ne c.toSet.encard 0 with h | h
    · simp [QueryCache.enncard, h]
    · obtain ⟨k, hk⟩ := exists_add_of_le (ENat.toENNReal_le.2 (Order.one_le_iff_ne_zero.2 h))
      rw [QueryCache.enncard, hk, ENat.toENNReal_one,
        ENNReal.add_sub_cancel_left ENNReal.one_ne_top]
      ring
  rw [pairPotential, pairPotential, QueryCache.enncard_cacheQuery _ _ _ h,
    ENNReal.add_sub_cancel_right ENNReal.one_ne_top, pairs, ENNReal.add_div,
    ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]

/-- A reply that creates a collision repeats a reply already cached. -/
private theorem exists_mem_toSet_heq {c : spec.QueryCache} (hc : ¬CacheHasCollision c)
    {t : ι} {u : spec.Range t} (h : CacheHasCollision (c.cacheQuery t u)) :
    ∃ e ∈ c.toSet, HEq e.2 u := by
  obtain ⟨t₁, t₂, u₁, u₂, hne, h₁, h₂, heq⟩ := h
  by_cases ht₁ : t₁ = t
  · subst ht₁
    exact ⟨⟨t₂, u₂⟩, by simpa [Ne.symm hne] using h₂, by simp_all [heq.symm]⟩
  · by_cases ht₂ : t₂ = t
    · subst ht₂
      exact ⟨⟨t₁, u₁⟩, by simpa [hne] using h₁, by simp_all⟩
    · exact absurd ⟨t₁, t₂, u₁, u₂, hne, by simpa [ht₁] using h₁, by simpa [ht₂] using h₂, heq⟩ hc

variable [∀ t, SampleableType (spec.Range t)]

/-- A fresh uniform reply creates a collision with probability at most the number of cached
entries divided by the size of the reply type. -/
theorem prEvent_uniformSample_cacheHasCollision_le {c : spec.QueryCache}
    (hc : ¬CacheHasCollision c) {t : ι} (hN : N ≤ Nat.card (spec.Range t)) :
    Pr{let u ← $ᵗ (spec.Range t)}[CacheHasCollision (c.cacheQuery t u)] ≤ c.enncard / N := by
  refine (prEvent_mono_of_support _ _ _ fun _ _ => exists_mem_toSet_heq hc).trans ?_
  rw [ENNReal.div_eq_inv_mul, QueryCache.enncard]
  refine prEvent_exists_mem_le_encard_mul _ _ (fun (e : (t : ι) × spec.Range t) u => HEq e.2 u)
    fun e _ => ?_
  let : MeasurableSpace (spec.Range t) := ⊤
  rw [prEvent_eq_evalDist_of_discrete, ← one_div]
  refine (SampleableType.evalDist_uniformSample_le_encard_div _).trans ?_
  have one : {u : spec.Range t | HEq e.2 u}.encard ≤ 1 :=
    Set.encard_le_one_iff.2 fun _ _ h h' => eq_of_heq (h.symm.trans h')
  gcongr
  exact_mod_cast one

/-- The pair potential pays for every collision of the random oracle. -/
theorem isPotentialStep_randomOracle_pairPotential (hN : ∀ t, N ≤ Nat.card (spec.Range t)) :
    IsPotentialStep spec.randomOracle CacheHasCollision (pairPotential N) where
  mono t c z hz :=
    pairPotential_mono (QueryCache.enncard_mono (QueryImpl.withCaching_cache_le _ t c z hz))
  step t c hc := by
    cases h : c t with
    | some u => exact .inl ⟨u, c, QueryImpl.withCaching_run_some _ h, hc⟩
    | none =>
      exact .inr ⟨$ᵗ spec.Range t, c.cacheQuery t, c.enncard / N,
        QueryImpl.withCaching_run_none _ h, prEvent_uniformSample_cacheHasCollision_le hc (hN t),
        fun u => (pairPotential_cacheQuery u h).ge⟩

/-- The collision probability is at most the expected number of pairs of distinct requests, divided
by a lower bound `N` on the number of replies. The client may use private randomness and stop
adaptively, and its repeated reads are free. -/
theorem prEvent_romImpl_collision_le_expected_pairs (hN : ∀ t, N ≤ Nat.card (spec.Range t))
    (p : OracleComp (unifSpec + spec) α) :
    Pr{let z ← (simulateQ spec.romImpl p).run ∅}[CacheHasCollision z.2] ≤
      ∑' z, Pr{let y ← (simulateQ spec.romImpl p).run ∅}[y = z] * pairPotential N z.2 :=
  (isPotentialStep_randomOracle_pairPotential hN).passthrough_add.prEvent_le_expected p ∅
    not_cacheHasCollision_empty

/-- The expected-pairs bound for a program without private randomness. -/
theorem prEvent_randomOracle_collision_le_expected_pairs (hN : ∀ t, N ≤ Nat.card (spec.Range t))
    (p : OracleComp spec α) :
    Pr{let z ← (simulateQ spec.randomOracle p).run ∅}[CacheHasCollision z.2] ≤
      ∑' z, Pr{let y ← (simulateQ spec.randomOracle p).run ∅}[y = z] * pairPotential N z.2 :=
  (isPotentialStep_randomOracle_pairPotential hN).prEvent_le_expected p ∅
    not_cacheHasCollision_empty

/-- If every run ends with at most `q` cache entries, the collision probability is at most
`q.choose 2 / N`. The client may use private randomness. -/
theorem prEvent_romImpl_collision_le_choose (hN : ∀ t, N ≤ Nat.card (spec.Range t))
    (p : OracleComp (unifSpec + spec) α) (q : ℕ)
    (h : ∀ z ∈ support ((simulateQ spec.romImpl p).run ∅), z.2.enncard ≤ q) :
    Pr{let z ← (simulateQ spec.romImpl p).run ∅}[CacheHasCollision z.2] ≤
      (q.choose 2 : ℝ≥0∞) / N :=
  (isPotentialStep_randomOracle_pairPotential hN).passthrough_add.prEvent_le_of_forall_mem_support
    p ∅ not_cacheHasCollision_empty fun z hz => pairPotential_le_choose_div (h z hz)

/-- The fixed-budget bound for a program without private randomness. -/
theorem prEvent_randomOracle_collision_le_choose (hN : ∀ t, N ≤ Nat.card (spec.Range t))
    (p : OracleComp spec α) (q : ℕ)
    (h : ∀ z ∈ support ((simulateQ spec.randomOracle p).run ∅), z.2.enncard ≤ q) :
    Pr{let z ← (simulateQ spec.randomOracle p).run ∅}[CacheHasCollision z.2] ≤
      (q.choose 2 : ℝ≥0∞) / N :=
  (isPotentialStep_randomOracle_pairPotential hN).prEvent_le_of_forall_mem_support p ∅
    not_cacheHasCollision_empty fun z hz => pairPotential_le_choose_div (h z hz)

end OracleComp
