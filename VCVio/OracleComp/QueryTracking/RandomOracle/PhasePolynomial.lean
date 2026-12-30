/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.OccupiedPolynomialCompute
public import PolyFun.PFunctor.Derivative.Count

/-!
# Two phases of a cached computation

Use a separate variable for each phase. A key used in both contributes to the
first phase only. The mixed derivative counts cross-phase pairs even if the
continuation depends on everything learned during the first phase.
-/

public section
open OracleSpec Polynomial MeasureTheory
open scoped ENNReal NNRat NNReal

namespace OracleComp
namespace PhaseCounts

open PFunctor.FreeM

variable (m : ProbComp (ℕ × ℕ))

/-- A path is a shape. Its directions are the charged units of either phase. -/
abbrev container : PFunctor :=
  ⟨Path m, fun r => Fin (output m r).1 ⊕ Fin (output m r).2⟩

/-- The first phase is labelled false and the second true. -/
def phase (r : (container m).A) (u : (container m).B r) : Bool :=
  Sum.isRight u

/-- The joint generating polynomial with path probabilities as weights. -/
noncomputable def joint : MvPolynomial Bool ℝ≥0∞ :=
  let : MeasurableSpace (Path m) := ⊤
  PFunctor.mvCountWith (container m) (phase m) (fun r => pathMeasure m {r})

/-- Expected value of a statistic of the two increments. -/
noncomputable def expected (f : ℕ → ℕ → ℕ) : ℝ≥0∞ :=
  ∑' z, Pr{let y ← m}[y = z] * (f z.1 z.2 : ℝ≥0∞)

/-- Compute a joint statistic by summing over reachable pairs. -/
@[expose] def expectedRat (f : ℕ → ℕ → ℕ) : ℚ≥0 :=
  let d := simulateQ (FinRatPMF.finRatImpl (spec := unifSpec)) m
  ∑ z ∈ d.support, d.prob z * (f z.1 z.2 : ℚ≥0)

theorem expected_eq_rat (f : ℕ → ℕ → ℕ) :
    expected m f = ((expectedRat m f : ℝ≥0) : ℝ≥0∞) := by
  let d := simulateQ (FinRatPMF.finRatImpl (spec := unifSpec)) m
  rw [expected]
  simp_rw [← FinRatPMF.finRatImpl.prEvent_simulateQ m, prEvent_eq_evalDist_singleton,
    FinRatPMF.Raw.evalDist_apply_singleton_eq_prob]
  rw [tsum_eq_sum (s := d.support) (fun n hn => by
    rw [FinRatPMF.Raw.prob_eq_zero_of_not_mem_support d hn]; simp)]
  simp only [expectedRat, d, NNRat.cast_sum, ENNReal.ofNNReal_finsetSum, NNRat.cast_mul,
    NNRat.cast_natCast, ENNReal.coe_mul, ENNReal.coe_natCast]

/-- Mark one key from each phase. -/
noncomputable def mixed : ℝ≥0∞ :=
  MvPolynomial.eval (fun _ => 1)
    (MvPolynomial.pderiv true (MvPolynomial.pderiv false (joint m)))

private theorem expected_paths (f : ℕ → ℕ → ℕ)
    [MeasurableSpace (Path m)] [DiscreteMeasurableSpace (Path m)] [Fintype (Path m)] :
    expected m f =
      ∑ r : Path m, (f (output m r).1 (output m r).2 : ℝ≥0∞) * pathMeasure m {r} := by
  rw [expected, ← lintegral_evalDist_eq_tsum, PFunctor.FreeM.evalDist_eq_denote,
    ← PFunctor.FreeM.map_output_pathMeasure, lintegral_map Measurable.of_discrete
      Measurable.of_discrete, lintegral_fintype]

private theorem degree_phase (r : Path m) (b : Bool) :
    PFunctor.degree (P := container m) (phase m) r b =
      if b then (output m r).2 else (output m r).1 := by
  rw [PFunctor.degree_eq_sum, sum_apply]
  change (∑ i : Fin (output m r).1 ⊕ Fin (output m r).2,
    Finsupp.single (Sum.isRight i) (1 : ℕ) b) = _
  rw [Fintype.sum_sum_type]
  cases b <;> simp

/-- Each coefficient is the mass at the corresponding pair of increments. -/
theorem coeff_joint (d : Bool →₀ ℕ) :
    (joint m).coeff d = Pr{let z ← m}[z = (d false, d true)] := by
  classical
  let : MeasurableSpace (Path m) := ⊤
  let := Fintype.ofFinite (Path m)
  have h (r : Path m) : PFunctor.degree (P := container m) (phase m) r = d ↔
      output m r = (d false, d true) := by
    rw [Finsupp.ext_iff, Prod.ext_iff]
    simp [degree_phase, Bool.forall_bool]
  have e : Pr{let z ← m}[z = (d false, d true)] =
      expected m (fun a b => if (a, b) = (d false, d true) then 1 else 0) := by
    rw [prEvent_eq_tsum_ite, expected]
    exact tsum_congr fun z => by split <;> simp
  rw [e, expected_paths, joint, PFunctor.coeff_mvCountWith, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  simp [h, Prod.ext_iff]

theorem mixed_eq_expected : mixed m = expected m (· * ·) := by
  classical
  let : MeasurableSpace (Path m) := ⊤
  let := Fintype.ofFinite (Path m)
  rw [mixed, joint, PFunctor.eval_pderiv_pderiv_mvCountWith _ _ (by decide),
    expected_paths]
  apply Finset.sum_congr rfl
  intro r _
  simp only [degree_phase, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
  ac_rfl

/-- The diagonal forgets where the phase boundary was. -/
noncomputable def diagonal : ℝ≥0∞[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X) (joint m)

theorem diagonal_eq :
    let : MeasurableSpace (Path m) := ⊤
    diagonal m = pathPolynomial m (fun r => (output m r).1 + (output m r).2) (fun _ => 1) := by
  classical
  let := Fintype.ofFinite (Path m)
  dsimp only [diagonal, joint]
  rw [PFunctor.mvCountWith_diagonal, PFunctor.countWith_eq_sum]
  unfold pathPolynomial
  rw [PFunctor.countWith_ofArity]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [Nat.card_eq_fintype_card]

private theorem choose_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, ih, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.choose_one_right, Nat.mul_succ, show Nat.succ 1 = 2 from rfl]
    omega

/-- Split the pair count without any independence hypothesis. -/
theorem pairs :
    (hasseDeriv 2 (diagonal m)).eval 1 =
      expected m (fun i _ => i.choose 2) + mixed m + expected m (fun _ j => j.choose 2) := by
  let : MeasurableSpace (Path m) := ⊤
  let := Fintype.ofFinite (Path m)
  rw [diagonal_eq, hasseDeriv_pathPolynomial_eval_one, lintegral_fintype,
    mixed_eq_expected, expected_paths, expected_paths, expected_paths]
  simp only [choose_add, Nat.cast_add, Nat.cast_mul, mul_one, add_mul, Finset.sum_add_distrib]

end PhaseCounts

variable {D α β : Type} {R : D → Type} [DecidableEq D] [∀ d, SampleableType (R d)]
    (p : OracleComp (unifSpec + ofFn R) α) (f : α → OracleComp (unifSpec + ofFn R) β)

/-- A logged run whose projections reduce on closed programs. -/
@[expose] def phaseRun (c : (ofFn R).QueryCache) :=
  ((simulateQ (unifSpec.passthrough + recordReplies) p).run).run c

theorem phaseRun_eq (c : (ofFn R).QueryCache) :
    phaseRun p c = randomOracleLoggedRun p c := by
  rw [phaseRun, recordReplies_eq]
  rfl

/-- Record increments on either side of a bind, passing the actual cache along. -/
@[expose] def phaseCounts : ProbComp (ℕ × ℕ) := do
  let z ← phaseRun p ∅
  let y ← phaseRun (f z.1.1) z.2
  return ((newQueryKeys ∅ z.1.2).card, (newQueryKeys z.2 y.1.2).card)

theorem phaseCounts_diagonal :
    PhaseCounts.diagonal (phaseCounts p f) = occupiedPolynomial (p >>= f) := by
  let m := phaseCounts p f
  let : MeasurableSpace (PFunctor.FreeM.Path m) := ⊤
  ext n
  rw [PhaseCounts.diagonal_eq, PFunctor.FreeM.coeff_pathPolynomial_one,
    ← occupiedPolynomialFrom_empty, coeff_occupiedPolynomialFrom]
  have hm : Pr{let z ← m}[z.1 + z.2 = n] =
      PFunctor.FreeM.pathMeasure m {r | (PFunctor.FreeM.output m r).1 +
        (PFunctor.FreeM.output m r).2 = n} := by
    rw [prEvent_eq_evalDist_of_discrete, PFunctor.FreeM.evalDist_eq_denote,
      ← PFunctor.FreeM.map_output_pathMeasure, Measure.map_apply Measurable.of_discrete
        MeasurableSet.of_discrete]
    rfl
  rw [← hm, randomOracleLoggedRun_bind]
  unfold m phaseCounts
  simp only [phaseRun_eq]
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ support (randomOracleLoggedRun p ∅)
  · simp only [bind_pure_comp, prEvent_map, card_newQueryKeys_append p ∅ hz]
  · simp [prEvent_eq_zero_of_not_mem_support _ hz]

/-- A support-wise limit on the actual final cache recovers the fixed pair budget. -/
theorem occupied_pairs_le {q : ℕ}
    (h : ∀ z ∈ support ((simulateQ (ofFn R).romImpl p).run ∅), z.2.enncard ≤ q) :
    (hasseDeriv 2 (occupiedPolynomial p)).eval 1 ≤ (q.choose 2 : ℝ≥0∞) := by
  rw [← occupiedPolynomialFrom_empty, hasseDeriv_occupiedPolynomialFrom]
  have e := tsum_prEvent_mul_of_const_on_support (randomOracleLoggedRun p ∅)
    (f := fun _ => (q.choose 2 : ℝ≥0∞)) (fun _ _ => rfl)
  refine le_trans ?_ e.le
  apply tsum_le_tsum
  intro z
  by_cases hz : z ∈ support (randomOracleLoggedRun p ∅)
  · have hb : z.2.enncard ≤ q := by
      apply h (z.1.1, z.2)
      rw [← randomOracleLoggedRun_project, support_map]
      exact ⟨z, hz, rfl⟩
    rw [enncard_of_mem_support_randomOracleLoggedRun hz, QueryCache.enncard_empty, zero_add] at hb
    have hk : (newQueryKeys ∅ z.1.2).card ≤ q := by exact_mod_cast hb
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose 2 hk) zero_le
  · simp [prEvent_eq_zero_of_not_mem_support _ hz]

end OracleComp
