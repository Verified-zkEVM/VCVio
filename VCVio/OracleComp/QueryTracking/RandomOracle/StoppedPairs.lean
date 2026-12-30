/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.OccupiedPolynomialCompute
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.QueryTracking.Instability.Collision

/-!
# An exact collision probability from stopped reads

Scan the log through the first collision, including the key which caused it.
A miss after k clean reads collides with probability k divided by the number
of replies. It adds exactly k pairs to the stopped count, even when it collides.
-/

public section

open OracleSpec Polynomial MeasureTheory
open scoped ENNReal NNReal NNRat

namespace OracleComp

variable {D Y α : Type} [DecidableEq D] [DecidableEq Y]

/-- Start at `s.card` and count new addresses through the first one whose reply
has already appeared. Cache hits leave the count unchanged. When `c` is
collision-free and `s` is its set of replies, this counts distinct addresses
including those already in `c`. -/
@[expose] def stoppedReads (c : (D →ₒ Y).QueryCache) (s : Finset Y) :
    QueryLog (D →ₒ Y) → ℕ
  | [] => s.card
  | ⟨i,u⟩ :: l =>
    if c i = none then
      if u ∈ s then s.card + 1
      else stoppedReads (c.cacheQuery i u) (insert u s) l
    else stoppedReads c s l

/-- Even on an arbitrary log the scan counts at most the initially distinct
replies plus the number of new keys in the log. -/
theorem stoppedReads_le (c : (D →ₒ Y).QueryCache) (s : Finset Y) (l : QueryLog (D →ₒ Y)) :
    stoppedReads c s l ≤ s.card + (newQueryKeys c l).card := by
  induction l generalizing c s with
  | nil => simp [stoppedReads]
  | cons e l ih =>
    obtain ⟨i, u⟩ := e
    by_cases hi : c i = none
    · have h : newQueryKeys c (⟨i, u⟩ :: l) =
          insert i (newQueryKeys (c.cacheQuery i u) l) := by
        ext j
        by_cases hj : j = i <;> simp [hj, hi]
      rw [stoppedReads, ite_eq_left hi, h, Finset.card_insert_of_notMem (by simp)]
      split
      · omega
      · rename_i hu
        have he := ih (c.cacheQuery i u) (insert u s)
        rw [Finset.card_insert_of_notMem hu] at he
        omega
    · have h : newQueryKeys c (⟨i, u⟩ :: l) = newQueryKeys c l := by
        ext j
        by_cases hj : j = i <;> simp [hj, hi]
      rw [stoppedReads, ite_eq_right hi, h]
      exact ih c s

namespace Stopped

private def Clean (c : (D →ₒ Y).QueryCache) (s : Finset Y) :=
  ¬CacheHasCollision c ∧ ∀ u, u ∈ s ↔ ∃ i, c i = some u

private theorem clean_insert {c : (D →ₒ Y).QueryCache} {s : Finset Y}
    (hc : Clean c s) {t : D} (ht : c t = none) {u : Y} (hu : u ∉ s) :
    Clean (c.cacheQuery t u) (insert u s) := by
  have hne (i : D) (hi : c i = some u) := hu ((hc.2 u).mpr ⟨i, hi⟩)
  constructor
  · rintro ⟨i,j,v,w,hij,hi,hj,hvw⟩
    obtain rfl : v = w := eq_of_heq hvw
    by_cases hit : i = t
    · subst i
      simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hi
      subst v
      exact hne j (by simpa [hij.symm] using hj)
    by_cases hjt : j = t
    · subst j
      simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hj
      subst v
      exact hne i (by simpa [hit] using hi)
    exact hc.1 ⟨i,j,v,v,hij,by simpa [hit] using hi,by simpa [hjt] using hj,HEq.rfl⟩
  · intro v
    rw [Finset.mem_insert, hc.2]
    constructor
    · rintro (rfl | ⟨i, hi⟩)
      · exact ⟨t, by simp⟩
      · have h : i ≠ t := by rintro rfl; simp [ht] at hi
        exact ⟨i, by simp [h, hi]⟩
    · rintro ⟨i, hi⟩
      by_cases h : i = t
      · left; subst i; simpa using hi.symm
      · right; exact ⟨i, by simpa [h] using hi⟩

variable [SampleableType Y] [Fintype Y]
    (p : OracleComp (unifSpec + (D →ₒ Y)) α)

omit [DecidableEq Y] [Fintype Y] in
private theorem persists {c : (D →ₒ Y).QueryCache} (h : CacheHasCollision c) :
    Pr{let z ← (simulateQ (D →ₒ Y).romImpl p).run c}[CacheHasCollision z.2] = 1 := by
  apply prEvent_eq_one_of_forall_mem_support
  apply simulateQ_run_preservesInv _ CacheHasCollision _ p c h
  rintro (n | t) d hd z hz
  · rw [unifFwdImpl.snd_eq_of_mem_support_run n d hz]
    exact hd
  · exact CacheHasCollision.mono (QueryImpl.withCaching_cache_le _ t d z hz) hd

private noncomputable def mean {β : Type} (m : ProbComp β) (f : β → ℝ≥0∞) :=
  ∑' z, Pr{let y ← m}[y = z] * f z

private theorem mean_add {β : Type} (m : ProbComp β) (f g : β → ℝ≥0∞) :
    mean m (fun x => f x + g x) = mean m f + mean m g := by
  simp only [mean, mul_add, tsum_add]

private theorem mean_const {β : Type} (m : ProbComp β) (k : ℝ≥0∞) :
    mean m (fun _ => k) = k :=
  tsum_prEvent_mul_of_const_on_support m (fun _ _ => rfl)

private noncomputable def cost (Y : Type) [Fintype Y] (k : ℕ) : ℝ≥0∞ :=
  (k.choose 2 : ℝ≥0∞) / Fintype.card Y

omit [DecidableEq Y] in
private theorem cost_succ (s : Finset Y) :
    cost Y (s.card + 1) = cost Y s.card + Pr{let u ← $ᵗ Y}[u ∈ s] := by
  classical
  rw [cost, cost, SampleableType.prEvent_uniformSample,
    show Finset.univ.filter (fun u => u ∈ s) = s by ext; simp,
    Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ENNReal.add_div, add_comm]

private theorem average {β : Type} (m : ProbComp β) (f g : β → ℝ≥0∞) (k : ℝ≥0∞)
    (h : ∀ u, f u = g u + k) : mean m f = mean m g + k := by
  simp only [funext h, mean_add, mean_const]

private theorem average_miss (s : Finset Y) (f g : Y → ℝ≥0∞)
    (h : ∀ u, f u + (if u ∈ s then 1 else 0) = g u + cost Y (s.card + 1)) :
    mean ($ᵗ Y) f = mean ($ᵗ Y) g + cost Y s.card := by
  have e : mean ($ᵗ Y) (fun u => if u ∈ s then 1 else 0) =
      Pr{let u ← $ᵗ Y}[u ∈ s] := by
    rw [mean, prEvent_eq_tsum_ite]
    exact tsum_congr fun u => by split <;> simp
  have he := congrArg (mean ($ᵗ Y)) (funext h)
  rw [mean_add, mean_add, mean_const, e, cost_succ, ← add_assoc] at he
  exact (ENNReal.add_left_inj (prEvent_ne_top _)).mp he

private theorem identity (c : (D →ₒ Y).QueryCache) (s : Finset Y) (hc : Clean c s) :
    mean (randomOracleLoggedRun p c) (fun z => cost Y (stoppedReads c s z.1.2)) =
      Pr{let z ← (simulateQ (D →ₒ Y).romImpl p).run c}[CacheHasCollision z.2] +
        cost Y s.card := by
  induction p using OracleComp.inductionOn generalizing c s with
  | pure a =>
    have e : randomOracleLoggedRun (pure a : OracleComp (unifSpec + (D →ₒ Y)) α) c =
        pure ((a, []), c) := by simp [randomOracleLoggedRun]
    rw [mean, e, tsum_prEvent_pure_mul]
    simp [stoppedReads, hc.1]
  | query_bind i f ih =>
    rw [mean, randomOracleLoggedRun_bind, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases i with
    | inl n =>
      rw [randomOracleLoggedRun_uniformQuery, bind_map_left, tsum_prEvent_bind_mul,
        romImpl, QueryImpl.add_apply_inl, unifFwdImpl, QueryImpl.liftTarget_apply, StateT.run_liftM,
        bind_pure_comp, bind_map_left, prEvent_bind_eq_tsum]
      simp only [tsum_prEvent_map_mul, List.nil_append]
      apply average
      intro u
      exact ih u c s hc
    | inr t =>
      rw [randomOracleLoggedRun_hashQuery, bind_map_left, romImpl_apply_inr]
      cases ht : c t with
      | some v =>
        rw [QueryImpl.withCaching_run_some _ ht, pure_bind, pure_bind, tsum_prEvent_map_mul]
        simp only [List.singleton_append, stoppedReads, ht, reduceCtorEq, ↓reduceIte]
        exact ih v c s hc
      | none =>
        rw [randomOracle.run_eq, ht, bind_assoc, bind_assoc]
        simp only [pure_bind]
        rw [tsum_prEvent_bind_mul, prEvent_bind_eq_tsum]
        simp only [tsum_prEvent_map_mul, List.singleton_append]
        apply average_miss s
        intro u
        by_cases hu : u ∈ s
        · obtain ⟨j,hj⟩ := (hc.2 u).mp hu
          have hne : t ≠ j := by rintro rfl; simp [ht] at hj
          have hbad : CacheHasCollision (c.cacheQuery t u) :=
            ⟨t, j, u, u, hne, by simp, by simpa [hne.symm] using hj, HEq.rfl⟩
          rw [persists _ hbad]
          simp only [stoppedReads, ht, hu, ↓reduceIte, tsum_prEvent_mul_of_const_on_support,
            add_comm]
        · simpa [mean, stoppedReads, ht, hu] using ih u _ _ (clean_insert hc ht hu)

end Stopped

variable [SampleableType Y] (p : OracleComp (unifSpec + (D →ₒ Y)) α)

/-- Count reads up to and including the first collision in a run from empty. -/
@[expose] def stoppedCount : ProbComp ℕ :=
  let run := ((simulateQ (unifSpec.passthrough + recordReplies) p).run).run ∅
  (fun z => stoppedReads ∅ ∅ z.1.2) <$> run

theorem stoppedCount_eq :
    stoppedCount p = (fun z => stoppedReads ∅ ∅ z.1.2) <$> randomOracleLoggedRun p ∅ := by
  rw [stoppedCount, recordReplies_eq]
  rfl

open PFunctor.FreeM in
/-- Each path contributes its mass at the number of keys through its first collision. -/
noncomputable def stoppedPolynomial : ℝ≥0∞[X] :=
  let m := stoppedCount p
  let : MeasurableSpace (Path m) := ⊤
  pathPolynomial m (output m) (fun _ => 1)

theorem hasseDeriv_stoppedPolynomial (k : ℕ) :
    (hasseDeriv k (stoppedPolynomial p)).eval 1 =
      ∑' n, Pr{let j ← stoppedCount p}[j = n] * (n.choose k : ℝ≥0∞) := by
  let m := stoppedCount p
  let : MeasurableSpace (PFunctor.FreeM.Path m) := ⊤
  change _ = ∑' n, Pr{let y ← m}[y = n] * (n.choose k : ℝ≥0∞)
  rw [← lintegral_evalDist_eq_tsum, PFunctor.FreeM.evalDist_eq_denote,
    ← PFunctor.FreeM.map_output_pathMeasure, lintegral_map Measurable.of_discrete
      Measurable.of_discrete]
  simp only [stoppedPolynomial, PFunctor.FreeM.hasseDeriv_pathPolynomial_eval_one, mul_one]
  rfl

/-- At every order, the stopped binomial moment is at most the full one. -/
theorem hasseDeriv_stoppedPolynomial_le (k : ℕ) :
    (hasseDeriv k (stoppedPolynomial p)).eval 1 ≤
      (hasseDeriv k (occupiedPolynomial p)).eval 1 := by
  rw [hasseDeriv_stoppedPolynomial, stoppedCount_eq, tsum_prEvent_map_mul,
    ← occupiedPolynomialFrom_empty, hasseDeriv_occupiedPolynomialFrom]
  apply tsum_le_tsum
  intro z
  have he := stoppedReads_le ∅ ∅ z.1.2
  rw [Finset.card_empty, zero_add] at he
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose k he) zero_le

open Stopped in
/-- The original program may keep reading after a collision. Its exact collision
probability uses the second Hasse derivative of the stopped polynomial. -/
theorem prEvent_romImpl_collision_eq_stopped [Fintype Y] :
    Pr{let z ← (simulateQ (D →ₒ Y).romImpl p).run ∅}[CacheHasCollision z.2] =
      (hasseDeriv 2 (stoppedPolynomial p)).eval 1 / Fintype.card Y := by
  have h := Stopped.identity p ∅ ∅ (by simp [Clean, CacheHasCollision])
  rw [hasseDeriv_stoppedPolynomial, stoppedCount_eq, tsum_prEvent_map_mul,
    ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  simpa [mean, cost, ENNReal.div_eq_inv_mul, mul_left_comm] using h.symm

/-- Exact rational binomial moment of the stopped count, using finite support. -/
@[expose] def stoppedMoment (k : ℕ) : ℚ≥0 :=
  let m := simulateQ (FinRatPMF.finRatImpl (spec := unifSpec)) (stoppedCount p)
  ∑ n ∈ m.support, m.prob n * (n.choose k : ℚ≥0)

theorem hasseDeriv_stoppedPolynomial_eq_rat (k : ℕ) :
    (hasseDeriv k (stoppedPolynomial p)).eval 1 = ((stoppedMoment p k : ℝ≥0) : ℝ≥0∞) := by
  let m := simulateQ (FinRatPMF.finRatImpl (spec := unifSpec)) (stoppedCount p)
  rw [hasseDeriv_stoppedPolynomial]
  simp_rw [← FinRatPMF.finRatImpl.prEvent_simulateQ (stoppedCount p),
    prEvent_eq_evalDist_singleton, FinRatPMF.Raw.evalDist_apply_singleton_eq_prob]
  rw [tsum_eq_sum (s := m.support) (fun n hn => by
    rw [FinRatPMF.Raw.prob_eq_zero_of_not_mem_support m hn]; simp)]
  simp only [stoppedMoment, m, NNRat.cast_sum, ENNReal.ofNNReal_finsetSum,
    NNRat.cast_mul, NNRat.cast_natCast, ENNReal.coe_mul, ENNReal.coe_natCast]

/-- A closed client can certify an exact probability by computing a single moment. -/
theorem prEvent_romImpl_collision_eq_of_stoppedMoment [Fintype Y] (q : ℚ≥0)
    (h : stoppedMoment p 2 / Fintype.card Y = q) :
    Pr{let z ← (simulateQ (D →ₒ Y).romImpl p).run ∅}[CacheHasCollision z.2] =
      ((q : ℝ≥0) : ℝ≥0∞) := by
  rw [prEvent_romImpl_collision_eq_stopped, hasseDeriv_stoppedPolynomial_eq_rat, ← h,
    NNRat.cast_div, NNRat.cast_natCast, ENNReal.coe_div (by positivity), ENNReal.coe_natCast]

end OracleComp
