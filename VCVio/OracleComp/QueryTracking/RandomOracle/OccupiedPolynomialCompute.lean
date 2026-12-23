/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.OccupiedPolynomial
public import Mathlib.Algebra.Polynomial.CoeffList
public import VCVio.OracleComp.FinRatPMF

/-!
# Computing the generating polynomial of new cache entries

Run the client with the lazy random oracle, project to the increase in cache size,
and enumerate the remaining uniform draws with `FinRatPMF.finRatImpl`. This works
for small closed programs with executable samplers. The number of branches can
grow exponentially in the number of draws.

## Main definitions

* `OracleComp.occupiedLawFrom` and `OracleComp.occupiedTailRatFrom` work on infinite domains.
* `OracleComp.occupiedCoeffsFrom` lists exact rational weights from degree zero up.
* `OracleComp.occupiedMomentFrom` computes the expected number of sets of `k` new keys.

## Main statements

* `OracleComp.occupiedPolynomialFrom_eq_ofCoeffList` recovers the polynomial from the list.
* `OracleComp.prEvent_romImpl_collision_le_of_occupiedMoment` reduces a collision bound
  to an inequality on nonnegative rationals, checkable by `decide +kernel`.
-/

public section

open OracleSpec Polynomial
open scoped ENNReal NNReal NNRat

namespace OracleComp

variable {D α : Type} {R : D → Type} [DecidableEq D] [∀ d, SampleableType (R d)]
    (p : OracleComp (unifSpec + ofFn R) α) (c : (ofFn R).QueryCache)

/-- An executable presentation of the logged handler for kernel reduction. -/
@[expose, simps -isSimp] def recordReplies :
    QueryImpl (ofFn R) (WriterT (QueryLog (ofFn R)) (StateT (ofFn R).QueryCache ProbComp)) :=
  ⟨fun t => do
    let u ← (ofFn R).randomOracle t
    tell [⟨t, u⟩]
    return u⟩

theorem recordReplies_eq :
    recordReplies (R := R) = (ofFn R).randomOracle.withLogging := by
  apply QueryImpl.ext
  intro t
  exact (QueryImpl.withLogging_apply _ _).symm

/-- The exact rational distribution of new reads, even on an infinite domain. -/
@[expose] def occupiedLawFrom : FinRatPMF.Raw ℕ :=
  let run := ((simulateQ (unifSpec.passthrough + recordReplies) p).run).run c
  simulateQ (FinRatPMF.finRatImpl (spec := unifSpec))
    ((fun z => (newQueryKeys c z.1.2).card) <$> run)

theorem coeff_occupiedPolynomialFrom_eq_prob (n : ℕ) :
    (occupiedPolynomialFrom p c).coeff n = (((occupiedLawFrom p c).prob n : ℝ≥0) : ℝ≥0∞) := by
  rw [occupiedLawFrom, recordReplies_eq, ← FinRatPMF.Raw.evalDist_apply_singleton_eq_prob,
    ← prEvent_eq_evalDist_singleton, FinRatPMF.finRatImpl.prEvent_simulateQ,
    prEvent_map, coeff_occupiedPolynomialFrom]
  rfl

section Dense
variable [Fintype D]

/-- The probabilities of populating zero through `Fintype.card D` new keys in the run
of `p` with `romImpl` from cache `c`. The list includes trailing zeros. -/
@[expose] def occupiedCoeffsFrom : List ℚ≥0 :=
  (List.range (Fintype.card D + 1)).map (occupiedLawFrom p c).prob

/-- Reading past the end of the computed list gives the zero coefficient. -/
theorem coeff_occupiedPolynomialFrom_eq_getD (n : ℕ) :
    (occupiedPolynomialFrom p c).coeff n =
      (((occupiedCoeffsFrom p c).getD n 0 : ℝ≥0) : ℝ≥0∞) := by
  rw [occupiedCoeffsFrom, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  by_cases hn : n < Fintype.card D + 1
  · rw [List.getElem?_range hn]
    simp only [Option.map_some, Option.getD_some]
    exact coeff_occupiedPolynomialFrom_eq_prob p c n
  · rw [List.getElem?_eq_none (by simpa using hn)]
    simp only [Option.map_none, Option.getD_none, NNRat.cast_zero, ENNReal.coe_zero]
    rw [coeff_occupiedPolynomialFrom]
    apply prEvent_eq_zero_of_forall_not
    intro z h
    have := Finset.card_le_univ (newQueryKeys c z.1.2)
    omega

/-- Casting the exact coefficients and reading them in increasing degree order gives
the generating polynomial of the run from `c`. -/
theorem occupiedPolynomialFrom_eq_ofCoeffList :
    occupiedPolynomialFrom p c =
      ofCoeffList ((occupiedCoeffsFrom p c).map fun q : ℚ≥0 => ((q : ℝ≥0) : ℝ≥0∞)) := by
  ext n
  rw [coeff_occupiedPolynomialFrom_eq_getD, coeff_ofCoeffList]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (occupiedCoeffsFrom p c)[n]? <;> simp

end Dense

/-- Expected number of unordered subsets of `k` distinct new keys under `romImpl`. -/
@[expose] def occupiedMomentFrom (k : ℕ) : ℚ≥0 :=
  let m := occupiedLawFrom p c
  ∑ n ∈ m.support, (n.choose k : ℚ≥0) * m.prob n

/-- The computed binomial moment is the Hasse derivative at one. -/
theorem hasseDeriv_occupiedPolynomialFrom_eval_one (k : ℕ) :
    (hasseDeriv k (occupiedPolynomialFrom p c)).eval 1 =
      ((occupiedMomentFrom p c k : ℝ≥0) : ℝ≥0∞) := by
  have hs : (occupiedPolynomialFrom p c).support ⊆
      (occupiedLawFrom p c).support := by
    intro n hn
    by_contra h
    apply (mem_support_iff.mp hn)
    rw [coeff_occupiedPolynomialFrom_eq_prob, FinRatPMF.Raw.prob_eq_zero_of_not_mem_support _ h]
    simp
  rw [← sum_monomial_eq (occupiedPolynomialFrom p c),
    sum_eq_of_subset _ (fun i => map_zero (monomial i)) hs]
  simp only [map_sum, eval_finsetSum, hasseDeriv_monomial, eval_monomial, one_pow, mul_one,
    coeff_occupiedPolynomialFrom_eq_prob, occupiedMomentFrom, NNRat.cast_sum,
    ENNReal.ofNNReal_finsetSum, NNRat.cast_mul, NNRat.cast_natCast, ENNReal.coe_mul,
    ENNReal.coe_natCast]

/-- Probability mass strictly above the budget. -/
noncomputable def occupiedTailFrom (q : ℕ) : ℝ≥0∞ :=
  ∑ n ∈ (occupiedPolynomialFrom p c).support.filter (q < ·), (occupiedPolynomialFrom p c).coeff n

theorem occupiedTailFrom_eq_prEvent (q : ℕ) :
    occupiedTailFrom p c q = Pr{let n ← occupiedCountFrom p c}[q < n] := by
  have h (n : ℕ) : Pr{let k ← occupiedCountFrom p c}[k = n] =
      (occupiedPolynomialFrom p c).coeff n := by
    rw [occupiedCountFrom, prEvent_map, coeff_occupiedPolynomialFrom]
  rw [occupiedTailFrom, Finset.sum_filter, prEvent_eq_tsum_ite]
  simp_rw [h]
  exact (tsum_eq_sum fun i hi => by simp [notMem_support_iff.mp hi]).symm

/-- Sum only the rational weights at reachable counts above the budget. -/
@[expose] def occupiedTailRatFrom (q : ℕ) : ℚ≥0 :=
  let m := occupiedLawFrom p c
  ∑ n ∈ m.support.filter (q < ·), m.prob n

theorem occupiedTailFrom_eq_rat (q : ℕ) :
    occupiedTailFrom p c q = ((occupiedTailRatFrom p c q : ℝ≥0) : ℝ≥0∞) := by
  have hs : (occupiedPolynomialFrom p c).support = (occupiedLawFrom p c).support := by
    ext i
    rw [mem_support_iff, coeff_occupiedPolynomialFrom_eq_prob, FinRatPMF.Raw.mem_support_iff]
    simp
  simp only [occupiedTailFrom, hs, coeff_occupiedPolynomialFrom_eq_prob, occupiedTailRatFrom,
    NNRat.cast_sum, ENNReal.ofNNReal_finsetSum]

/-- For a client starting with an empty cache, it suffices to check a rational bound
on the expected number of pairs divided by the number of possible replies. -/
theorem prEvent_romImpl_collision_le_of_occupiedMoment {Y : Type}
    [SampleableType Y] [Fintype Y] (p : OracleComp (unifSpec + (D →ₒ Y)) α) (a b : ℕ)
    (h : occupiedMomentFrom p ∅ 2 / Fintype.card Y ≤ (a : ℚ≥0) / b) :
    Pr{let z ← (simulateQ (D →ₒ Y).romImpl p).run ∅}[CacheHasCollision z.2] ≤
      (a : ℝ≥0∞) / b := by
  refine (prEvent_romImpl_collision_le_hasseDeriv p).trans ?_
  rw [← occupiedPolynomialFrom_empty, hasseDeriv_occupiedPolynomialFrom_eval_one]
  have hr : (Fintype.card Y : ℝ≥0) ≠ 0 := by positivity
  have h' := ENNReal.coe_le_coe.mpr (NNRat.cast_le (K := ℝ≥0) |>.mpr h)
  simp only [NNRat.cast_div, NNRat.cast_natCast, ENNReal.coe_div hr,
    ENNReal.coe_natCast] at h'
  exact h'.trans (by simpa only [ENNReal.coe_natCast] using
    (ENNReal.coe_div_le (p := a) (r := b)))

end OracleComp
