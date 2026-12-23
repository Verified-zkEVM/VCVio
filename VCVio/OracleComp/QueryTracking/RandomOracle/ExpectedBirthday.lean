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

Each miss after `k` entries adds exactly `k` pairs. Charging that increment
before seeing the new answer allows the reader to stop on any reply.
-/

public section
open OracleSpec
open scoped ENNReal

namespace OracleComp
variable {D R α : Type} [Fintype D] [DecidableEq D]

/-- The occupied addresses of a finite table. -/
@[expose] def occupied (c : (D →ₒ R).QueryCache) : Finset D :=
  Finset.univ.filter fun d => (c d).isSome

/-- Populating a missing key increases the number of occupied cells by one. -/
theorem card_occupied_cacheQuery_of_none (c : (D →ₒ R).QueryCache) (i : D) (u : R)
    (h : c i = none) :
    (occupied (c.cacheQuery i u)).card = (occupied c).card + 1 := by
  have step : occupied (c.cacheQuery i u) = insert i (occupied c) := by
    ext d
    simp [occupied, QueryCache.isSome_cacheQuery_apply_iff]
  rw [step, Finset.card_insert_of_notMem (by simp [occupied, h])]

variable [SampleableType R] [Fintype R]

/-- The unordered-pair potential for a cache of persistent random replies. -/
@[expose] noncomputable def pairPotential (c : (D →ₒ R).QueryCache) : ℝ≥0∞ :=
  ((occupied c).card.choose 2 : ℝ≥0∞) / Fintype.card R

/-- Each newly populated address pays for all possible new pairs, even if the
client stops immediately after observing its answer. -/
theorem randomOracle_pairPotential :
    IsPotentialStep (D →ₒ R).randomOracle CacheHasCollision pairPotential := by
  classical
  let Φ := pairPotential (D := D) (R := R)
  have fee (c : (D →ₒ R).QueryCache) (i : D) (u : R) (h : c i = none) :
      (occupied c).card / (Fintype.card R : ℝ≥0∞) + Φ c = Φ (c.cacheQuery i u) := by
    simp only [Φ, pairPotential, card_occupied_cacheQuery_of_none c i u h, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.cast_add, ENNReal.div_eq_inv_mul, mul_add]
  constructor
  · intro i c z hz
    rw [randomOracle.run_eq] at hz
    cases h : c i with
    | some u =>
      simp only [h, mem_support_pure_iff] at hz
      subst z
      exact le_rfl
    | none =>
      simp only [h, mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨u, _, rfl⟩ := hz
      exact (le_add_self).trans_eq (fee c i u h)
  · intro i c hc
    rw [randomOracle.run_eq]
    cases h : c i with
    | some u => exact Or.inl ⟨u, c, rfl, hc⟩
    | none =>
      refine Or.inr ⟨($ᵗ R), c.cacheQuery i, (occupied c).card / (Fintype.card R : ℝ≥0∞),
        by rw [bind_pure_comp], ?_, fun u => (fee c i u h).le⟩
      rw [SampleableType.prEvent_uniformSample]
      apply ENNReal.div_le_div_right
      exact Nat.cast_le.mpr (card_responses_creating_cacheCollision_le hc
        (fun t ht => by simp [occupied, Option.isSome_iff_ne_none, ht]))

/-- Adding private draws to a random oracle preserves its potential estimate. -/
theorem IsPotentialStep.romImpl {ι : Type} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ i, SampleableType (spec.Range i)] {P : spec.QueryCache → Prop}
    {Φ : spec.QueryCache → ℝ≥0∞} (h : IsPotentialStep spec.randomOracle P Φ) :
    IsPotentialStep spec.romImpl P Φ := by
  constructor
  · rintro (n | i) c z hz
    · rw [OracleSpec.romImpl, roSim.run_apply_inl, support_map] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact le_rfl
    · exact h.mono i c z hz
  · rintro (n | i) c hc
    · exact Or.inr ⟨(unifSpec.query n : ProbComp _), fun _ => c, 0,
        roSim.run_apply_inl _ n c, by simp [hc], fun _ => by simp⟩
    · exact h.step i c hc

omit [Fintype D] [DecidableEq D] [SampleableType R] [Fintype R] in
private theorem clean_empty : ¬CacheHasCollision (∅ : (D →ₒ R).QueryCache) := by
  rintro ⟨i, j, x, y, _, h, _⟩
  simp at h

/-- Private randomness and adaptive stopping are both allowed in the pair bound. -/
theorem prEvent_romImpl_collision_le_expected_pairs
    (p : OracleComp (unifSpec + (D →ₒ R)) α) :
    Pr{let z ← (simulateQ (D →ₒ R).romImpl p).run ∅}[CacheHasCollision z.2] ≤
      ∑' z, Pr{let y ← (simulateQ (D →ₒ R).romImpl p).run ∅}[y = z] * pairPotential z.2 :=
  randomOracle_pairPotential.romImpl.prEvent_le_expected p ∅ clean_empty

/-- Collision probability is bounded by the expected number of unordered pairs of
distinct requests divided by the range size. Repeated reads are free in this bound. -/
theorem prEvent_randomOracle_collision_le_expected_pairs (p : OracleComp (D →ₒ R) α) :
    Pr{let z ← (simulateQ randomOracle p).run ∅}[CacheHasCollision z.2] ≤
      ∑' z, Pr{let y ← (simulateQ randomOracle p).run ∅}[y = z] *
        (((occupied z.2).card.choose 2 : ℝ≥0∞) / Fintype.card R) :=
  randomOracle_pairPotential.prEvent_le_expected p ∅ clean_empty

/-- A pathwise bound on the number of distinct addresses recovers the fixed-budget
birthday estimate. -/
theorem prEvent_randomOracle_collision_le_choose (p : OracleComp (D →ₒ R) α) (q : ℕ)
    (h : ∀ z ∈ support ((simulateQ randomOracle p).run ∅), (occupied z.2).card ≤ q) :
    Pr{let z ← (simulateQ randomOracle p).run ∅}[CacheHasCollision z.2] ≤
      (q.choose 2 : ℝ≥0∞) / Fintype.card R := by
  let m := (simulateQ randomOracle p).run ∅
  refine (prEvent_randomOracle_collision_le_expected_pairs p).trans ?_
  have he := tsum_prEvent_mul_of_const_on_support m
    (f := fun _ => (q.choose 2 : ℝ≥0∞) / Fintype.card R) (fun _ _ => rfl)
  refine le_trans ?_ he.le
  apply tsum_le_tsum
  intro z
  by_cases hz : z ∈ support m
  · exact mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right
      (Nat.cast_le.mpr (Nat.choose_le_choose 2 (h z hz))) _) zero_le
  · dsimp only [m] at hz ⊢
    simp only [prEvent_eq_zero_of_not_mem_support _ hz, zero_mul, le_refl]

end OracleComp
