/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Derivative.Count
public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedBirthday
import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# Collision probability from the polynomial of occupied entries

Project the run to its final cache. The resulting family of shapes is finite even
when the return type is infinite. Each occupied key is one direction of its cache.
For a run from a populated cache, count the increase in size. Across a bind these
increments add, even if the two phases query overlapping sets of keys.
-/

public section
open OracleSpec Polynomial
open scoped ENNReal

namespace OracleComp
variable {D R α : Type} [Fintype D] [DecidableEq D] [SampleableType R]

/-- Count only cells populated during this run, with the supplied cache already in place. -/
noncomputable def occupiedPolynomialFrom (p : OracleComp (unifSpec + (D →ₒ R)) α)
    (c : (D →ₒ R).QueryCache) : ℝ≥0∞[X] :=
  let m := Prod.snd <$> (simulateQ (D →ₒ R).romImpl p).run c
  (PFunctor.ofArity (fun d : (D →ₒ R).QueryCache =>
    (occupied d).card - (occupied c).card)).countWith
    (fun d => Pr{let y ← m}[y = d])

/-- Generating polynomial of the final number of populated entries. -/
noncomputable def occupiedPolynomial (p : OracleComp (unifSpec + (D →ₒ R)) α) : ℝ≥0∞[X] :=
  occupiedPolynomialFrom p ∅

variable {β : Type} (p : OracleComp (unifSpec + (D →ₒ R)) α)
  (f : α → OracleComp (unifSpec + (D →ₒ R)) β) (c : (D →ₒ R).QueryCache)

/-- The coefficient at degree n is the probability of populating exactly n new cells. -/
theorem coeff_occupiedPolynomialFrom (n : ℕ) :
    (occupiedPolynomialFrom p c).coeff n =
      Pr{let z ← (simulateQ (D →ₒ R).romImpl p).run c}[
        (occupied z.2).card - (occupied c).card = n] := by
  classical
  let := Fintype.ofFinite R
  rw [← prEvent_map (simulateQ (D →ₒ R).romImpl p |>.run c) Prod.snd
    (fun d => (occupied d).card - (occupied c).card = n), prEvent_eq_tsum_ite, tsum_fintype]
  simp only [occupiedPolynomialFrom, PFunctor.countWith_ofArity, finsetSum_coeff,
    coeff_monomial, Finsupp.single_apply]

private theorem occupied_le_of_run {z : α × (D →ₒ R).QueryCache}
    (h : z ∈ support ((simulateQ (D →ₒ R).romImpl p).run c)) :
    (occupied c).card ≤ (occupied z.2).card := by
  have hc : c ≤ z.2 :=
    le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl p h
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ => QueryCache.isSome_mono hc)

private theorem coeff_shift (k n : ℕ) :
    (X ^ k * occupiedPolynomialFrom p c).coeff n =
      Pr{let z ← (simulateQ (D →ₒ R).romImpl p).run c}[
        k + ((occupied z.2).card - (occupied c).card) = n] := by
  rw [coeff_X_pow_mul', coeff_occupiedPolynomialFrom]
  split_ifs
  · exact prEvent_congr_of_support _ _ _ fun _ _ => by omega
  · exact (prEvent_eq_zero_of_forall_not _ _ fun _ h => by omega).symm

/-- The prefix chooses both the continuation and its initial cache. Shift each suffix
distribution by the number of cells that the prefix has already populated. -/
theorem coeff_occupiedPolynomialFrom_bind (n : ℕ) :
    (occupiedPolynomialFrom (p >>= f) c).coeff n =
      ∑' z, Pr{let y ← (simulateQ (D →ₒ R).romImpl p).run c}[y = z] *
        (X ^ ((occupied z.2).card - (occupied c).card) *
          occupiedPolynomialFrom (f z.1) z.2).coeff n := by
  rw [coeff_occupiedPolynomialFrom, simulateQ_bind, StateT.run_bind, prEvent_bind_eq_tsum]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ support ((simulateQ (D →ₒ R).romImpl p).run c)
  · rw [coeff_shift]
    refine congrArg (_ * ·) (prEvent_congr_of_support _ _ _ fun y hy => ?_)
    have := occupied_le_of_run p c hz
    have := occupied_le_of_run (f z.1) z.2 hy
    omega
  · simp only [prEvent_eq_zero_of_not_mem_support _ hz, zero_mul]

private theorem coeff_occupiedPolynomialFrom_mul (Q : ℝ≥0∞[X]) (n : ℕ) :
    (occupiedPolynomialFrom p c * Q).coeff n =
      ∑' z, Pr{let y ← (simulateQ (D →ₒ R).romImpl p).run c}[y = z] *
        (X ^ ((occupied z.2).card - (occupied c).card) * Q).coeff n := by
  classical
  let := Fintype.ofFinite R
  refine Eq.trans ?_ (tsum_prEvent_map_mul ((simulateQ (D →ₒ R).romImpl p).run c) Prod.snd
    (fun d => (X ^ ((occupied d).card - (occupied c).card) * Q).coeff n))
  rw [tsum_fintype, occupiedPolynomialFrom, PFunctor.countWith_ofArity, Finset.sum_mul,
    finsetSum_coeff]
  simp only [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul]

/-- Multiplication suffices if the suffix has the same distribution of new cells
at every reachable handoff. Its queries may overlap the prefix. -/
theorem occupiedPolynomialFrom_bind_of_constant (Q : ℝ≥0∞[X])
    (h : ∀ z ∈ support ((simulateQ (D →ₒ R).romImpl p).run c),
      occupiedPolynomialFrom (f z.1) z.2 = Q) :
    occupiedPolynomialFrom (p >>= f) c = occupiedPolynomialFrom p c * Q := by
  ext n
  rw [coeff_occupiedPolynomialFrom_bind, coeff_occupiedPolynomialFrom_mul]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ support ((simulateQ (D →ₒ R).romImpl p).run c)
  · rw [h z hz]
  · simp only [prEvent_eq_zero_of_not_mem_support _ hz, zero_mul]

/-- The probabilities of the possible increments sum to one. -/
@[simp] theorem occupiedPolynomialFrom_eval_one :
    (occupiedPolynomialFrom p c).eval 1 = 1 := by
  classical
  let := Fintype.ofFinite R
  simpa only [occupiedPolynomialFrom, PFunctor.countWith_ofArity, eval_finsetSum, eval_monomial,
    one_pow, mul_one, tsum_fintype] using
    tsum_prEvent_eq_one (Prod.snd <$> (simulateQ (D →ₒ R).romImpl p).run c)

/-- Count pairs within each phase and across the bind. The suffix counts only entries
added after the prefix, so a key read in both phases contributes just once. -/
theorem hasseDeriv_two_occupiedPolynomialFrom_bind_of_constant (Q : ℝ≥0∞[X])
    (h : ∀ z ∈ support ((simulateQ (D →ₒ R).romImpl p).run c),
      occupiedPolynomialFrom (f z.1) z.2 = Q) :
    let T := occupiedPolynomialFrom p c
    (hasseDeriv 2 (occupiedPolynomialFrom (p >>= f) c)).eval 1 =
      (hasseDeriv 2 T).eval 1 + (derivative T).eval 1 * (derivative Q).eval 1 +
        (hasseDeriv 2 Q).eval 1 := by
  obtain ⟨z, hz⟩ := support_nonempty ((simulateQ (D →ₒ R).romImpl p).run c)
  have hq : Q.eval 1 = 1 := by rw [← h z hz, occupiedPolynomialFrom_eval_one]
  rw [occupiedPolynomialFrom_bind_of_constant p f c Q h, hasseDeriv_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, hq, add_comm, add_left_comm]

/-- From an empty cache the increment counts all occupied cells. -/
theorem occupiedPolynomialFrom_empty :
    occupiedPolynomialFrom p ∅ = occupiedPolynomial p := by rw [occupiedPolynomial]

/-- Returning immediately leaves the cache unchanged. -/
@[simp] theorem occupiedPolynomialFrom_pure (x : α) :
    occupiedPolynomialFrom (pure x) c = 1 := by
  ext n
  rw [coeff_occupiedPolynomialFrom, simulateQ_pure, StateT.run_pure, prEvent_pure, coeff_one]
  simp [eq_comm]

/-- A hit passes the stored answer to the continuation at zero cost. -/
theorem occupiedPolynomialFrom_hit (i : D) (g : R → OracleComp (unifSpec + (D →ₒ R)) α)
    {u : R} (h : c i = some u) :
    occupiedPolynomialFrom (liftM ((unifSpec + (D →ₒ R)).query (.inr i)) >>= g) c =
      occupiedPolynomialFrom (g u) c := by
  ext n
  rw [coeff_occupiedPolynomialFrom, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
    romImpl_apply_inr, QueryImpl.withCaching_run_some _ h, pure_bind, coeff_occupiedPolynomialFrom]

/-- A miss pays one and installs the sampled answer. To factor out X it suffices
that each continuation has the same polynomial in its own updated cache. -/
theorem occupiedPolynomialFrom_miss (i : D) (g : R → OracleComp (unifSpec + (D →ₒ R)) α)
    (h : c i = none) (Q : ℝ≥0∞[X])
    (hg : ∀ u, occupiedPolynomialFrom (g u) (c.cacheQuery i u) = Q) :
    occupiedPolynomialFrom (liftM ((unifSpec + (D →ₒ R)).query (.inr i)) >>= g) c =
      X * Q := by
  ext n
  rw [coeff_occupiedPolynomialFrom_bind, simulateQ_spec_query, romImpl_apply_inr,
    randomOracle.run_eq, h]
  apply tsum_prEvent_mul_of_const_on_support
  intro z hz
  simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨u, _, rfl⟩ := hz
  simp only [hg, card_occupied_cacheQuery_of_none c i u h, Nat.add_sub_cancel_left, pow_one]

/-- Branching on a private draw takes a probability-weighted mixture. Both branches
start in the very same cache. -/
theorem occupiedPolynomialFrom_branch (m : ProbComp β) (test : β → Prop) [DecidablePred test]
    (other : OracleComp (unifSpec + (D →ₒ R)) α) :
    occupiedPolynomialFrom (liftM m >>= fun x => if test x then p else other) c =
      C (Pr{let x ← m}[test x]) * occupiedPolynomialFrom p c +
        C (Pr{let x ← m}[¬ test x]) * occupiedPolynomialFrom other c := by
  ext n
  rw [coeff_occupiedPolynomialFrom_bind, simulateQ_romImpl_liftM_run, tsum_prEvent_map_mul,
    coeff_add, coeff_C_mul, coeff_C_mul]
  apply tsum_prEvent_mul_eq_of_ite
  intro x _
  split <;> simp

/-- A collision costs at most the second binomial moment divided by the range size. -/
theorem prEvent_romImpl_collision_le_hasseDeriv [Fintype R]
    (p : OracleComp (unifSpec + (D →ₒ R)) α) :
    Pr{let z ← (simulateQ (D →ₒ R).romImpl p).run ∅}[CacheHasCollision z.2] ≤
      (hasseDeriv 2 (occupiedPolynomial p)).eval 1 / Fintype.card R := by
  classical
  refine (prEvent_romImpl_collision_le_expected_pairs p).trans_eq ?_
  rw [← tsum_prEvent_map_mul ((simulateQ (D →ₒ R).romImpl p).run ∅) Prod.snd pairPotential,
    occupiedPolynomial, occupiedPolynomialFrom, PFunctor.hasseDeriv_countWith_ofArity_eval_one,
    tsum_fintype, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [pairPotential, ENNReal.div_eq_inv_mul]
  simp only [show (occupied (∅ : (D →ₒ R).QueryCache)).card = 0 by simp [occupied], Nat.sub_zero]
  ac_rfl

end OracleComp
