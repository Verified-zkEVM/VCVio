/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Moments
public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedBirthday
public import VCVio.OracleComp.QueryTracking.RandomOracle.InitialCacheExpectedQuery

/-!
# Generating polynomials of distinct new reads

Run the client with the lazy oracle and project the ordered log to the number of
distinct addresses absent from the starting cache. The resulting uniform program
has finitely many paths even on an infinite domain. Its first derivative at one
is the expected new-key charge at unit price. From an empty cache the second Hasse
derivative bounds the collision probability after division by the reply count.
-/

public section

open OracleSpec Polynomial MeasureTheory
open scoped ENNReal

namespace OracleComp
variable {D α : Type} {R : D → Type} [DecidableEq D] [∀ d, SampleableType (R d)]
    (p : OracleComp (unifSpec + ofFn R) α) (c : (ofFn R).QueryCache)

/-- The run returns just the number of distinct newly sampled addresses. -/
@[expose] def occupiedCountFrom : ProbComp ℕ :=
  (fun z => (newQueryKeys c z.1.2).card) <$> randomOracleLoggedRun p c

open PFunctor.FreeM in
/-- Each path contributes its mass at the number of new addresses on that path. -/
noncomputable def occupiedPolynomialFrom : ℝ≥0∞[X] :=
  let m := occupiedCountFrom p c
  let : MeasurableSpace (Path m) := ⊤
  pathPolynomial m (output m) (fun _ => 1)

/-- Generating polynomial of the final number of populated entries. -/
noncomputable def occupiedPolynomial : ℝ≥0∞[X] := occupiedPolynomialFrom p ∅

theorem occupiedPolynomialFrom_empty :
    occupiedPolynomialFrom p ∅ = occupiedPolynomial p := by rw [occupiedPolynomial]

open PFunctor.FreeM in
/-- The coefficient at degree n is the probability of populating n new entries. -/
theorem coeff_occupiedPolynomialFrom (n : ℕ) :
    (occupiedPolynomialFrom p c).coeff n =
      Pr{let z ← randomOracleLoggedRun p c}[(newQueryKeys c z.1.2).card = n] := by
  let m := occupiedCountFrom p c
  let : MeasurableSpace (Path m) := ⊤
  rw [← prEvent_map (randomOracleLoggedRun p c) (fun z => (newQueryKeys c z.1.2).card)
    (· = n), prEvent_eq_evalDist_singleton]
  change (pathPolynomial m (output m) (fun _ => 1)).coeff n = 𝒟[m] {n}
  rw [coeff_pathPolynomial_one, evalDist_eq_denote, ← map_output_pathMeasure,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  rfl

/-- The Hasse derivative averages the number of k-subsets of the new keys. -/
theorem hasseDeriv_occupiedPolynomialFrom (k : ℕ) :
    (hasseDeriv k (occupiedPolynomialFrom p c)).eval 1 =
      ∑' z, Pr{let y ← randomOracleLoggedRun p c}[y = z] *
        ((newQueryKeys c z.1.2).card.choose k : ℝ≥0∞) := by
  let m := occupiedCountFrom p c
  let : MeasurableSpace (PFunctor.FreeM.Path m) := ⊤
  rw [← tsum_prEvent_map_mul (randomOracleLoggedRun p c) (fun z => (newQueryKeys c z.1.2).card)
    (fun n => (n.choose k : ℝ≥0∞))]
  change _ = ∑' n, Pr{let y ← m}[y = n] * (n.choose k : ℝ≥0∞)
  rw [← lintegral_evalDist_eq_tsum, PFunctor.FreeM.evalDist_eq_denote,
    ← PFunctor.FreeM.map_output_pathMeasure, lintegral_map Measurable.of_discrete
      Measurable.of_discrete]
  simp only [occupiedPolynomialFrom, PFunctor.FreeM.hasseDeriv_pathPolynomial_eval_one, mul_one]
  rfl

/-- The ordinary derivative at one gives the expected distinct new reads. -/
theorem derivative_occupiedPolynomialFrom :
    (derivative (occupiedPolynomialFrom p c)).eval 1 = expectedNewQueryCharge p c (fun _ => 1) := by
  rw [← hasseDeriv_one, hasseDeriv_occupiedPolynomialFrom]
  simp [expectedNewQueryCharge, newQueryCharge, lintegral_evalDist_eq_tsum]

/-- A logged random-oracle run adds one cache entry for each distinct new key. -/
theorem enncard_of_mem_support_randomOracleLoggedRun {p : OracleComp (unifSpec + ofFn R) α}
    {c : (ofFn R).QueryCache} {z} (hz : z ∈ support (randomOracleLoggedRun p c)) :
    z.2.enncard = c.enncard + (newQueryKeys c z.1.2).card := by
  have hset : {t | z.2 t ≠ none} = {t | c t ≠ none} ∪ newQueryKeys c z.1.2 := by
    ext t
    simp only [Set.mem_ofPred_eq, cache_ne_none_iff_of_mem_support_randomOracleLoggedRun hz,
      Set.mem_union, Finset.mem_coe, mem_newQueryKeys]
    tauto
  rw [QueryCache.enncard_eq_encard, hset, Set.encard_union_eq, ENat.toENNReal_add,
    ← QueryCache.enncard_eq_encard, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  exact Set.disjoint_left.mpr fun t ht hn => ht ((mem_newQueryKeys ..).mp hn).2

/-- On a finite domain, count the populated entries by filtering the addresses. -/
@[expose] def occupied [Fintype D] (d : (ofFn R).QueryCache) : Finset D :=
  Finset.univ.filter fun i => (d i).isSome

/-- For a finite table, the log count is the increase in cache size. -/
theorem card_newQueryKeys_eq [Fintype D] {z} (h : z ∈ support (randomOracleLoggedRun p c)) :
    (newQueryKeys c z.1.2).card = (occupied z.2).card - (occupied c).card := by
  have hk := cache_ne_none_iff_of_mem_support_randomOracleLoggedRun h
  have eq : newQueryKeys c z.1.2 = occupied z.2 \ occupied c := by
    ext i
    simp only [mem_newQueryKeys, Finset.mem_sdiff, occupied, Finset.mem_filter,
      Finset.mem_univ, true_and, Option.isSome_iff_ne_none, hk]
    tauto
  rw [eq, Finset.card_sdiff_of_subset fun i hi => ?_]
  simp_all [occupied, Option.isSome_iff_ne_none]

/-- Summing by final cache gives the same polynomial when both types are finite. -/
theorem occupiedPolynomial_eq_countWith [Fintype D] :
    occupiedPolynomial p =
      (PFunctor.ofArity (fun d : (ofFn R).QueryCache => (occupied d).card)).countWith
        (fun d => Pr{let y ← Prod.snd <$> (simulateQ (ofFn R).romImpl p).run ∅}[y = d]) := by
  classical
  let := fun d => Fintype.ofFinite (R d)
  ext n
  rw [occupiedPolynomial, coeff_occupiedPolynomialFrom, ← randomOracleLoggedRun_project,
    Functor.map_map]
  have h : Pr{let z ← randomOracleLoggedRun p ∅}[(newQueryKeys ∅ z.1.2).card = n] =
      Pr{let d ← Prod.snd <$> randomOracleLoggedRun p ∅}[(occupied d).card = n] := by
    rw [prEvent_map]
    apply prEvent_congr_of_support
    intro z hz
    rw [card_newQueryKeys_eq p ∅ hz]
    simp [occupied]
  rw [h, prEvent_eq_tsum_ite, tsum_fintype]
  simp only [PFunctor.countWith_ofArity, finsetSum_coeff, coeff_monomial, Finsupp.single_apply,
    eq_comm (a := n)]

/-- Each reply type has at least N values. Repeated reads and private draws add no pairs. -/
theorem prEvent_romImpl_collision_le_hasseDeriv_of_card {N : ℕ}
    (hN : ∀ t, N ≤ Nat.card (R t)) :
    Pr{let z ← (simulateQ (ofFn R).romImpl p).run ∅}[CacheHasCollision z.2] ≤
      (hasseDeriv 2 (occupiedPolynomial p)).eval 1 / N := by
  refine (prEvent_romImpl_collision_le_expected_pairs hN p).trans_eq ?_
  rw [← randomOracleLoggedRun_project, tsum_prEvent_map_mul, occupiedPolynomial,
    hasseDeriv_occupiedPolynomialFrom, ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ support (randomOracleLoggedRun p ∅)
  · have hc := enncard_of_mem_support_randomOracleLoggedRun hz
    rw [QueryCache.enncard_empty, zero_add] at hc
    rw [pairPotential_eq_choose_div hc, ENNReal.div_eq_inv_mul]
    ac_rfl
  · simp [prEvent_eq_zero_of_not_mem_support _ hz]

/-- The collision bound for one common reply type. -/
theorem prEvent_romImpl_collision_le_hasseDeriv {Y : Type} [SampleableType Y] [Fintype Y]
    (p : OracleComp (unifSpec + (D →ₒ Y)) α) :
    Pr{let z ← (simulateQ (D →ₒ Y).romImpl p).run ∅}[CacheHasCollision z.2] ≤
      (hasseDeriv 2 (occupiedPolynomial p)).eval 1 / Fintype.card Y :=
  prEvent_romImpl_collision_le_hasseDeriv_of_card p (by simp [Nat.card_eq_fintype_card])

end OracleComp
