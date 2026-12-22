/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Derivative.Count
public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedBirthday

/-!
# Collision probability from the polynomial of occupied entries

Project the run to its final cache. The resulting family of shapes is finite even
when the return type is infinite. Each occupied key is one direction of its cache.
-/

public section
open OracleSpec Polynomial
open scoped ENNReal

namespace OracleComp
variable {D R α : Type} [Fintype D] [DecidableEq D] [SampleableType R] [Fintype R]

/-- Generating polynomial of the final number of populated entries. -/
noncomputable def occupiedPolynomial (p : OracleComp (unifSpec + (D →ₒ R)) α) : ℝ≥0∞[X] :=
  let m := Prod.snd <$> (simulateQ (D →ₒ R).romImpl p).run ∅
  (PFunctor.ofArity (fun c : (D →ₒ R).QueryCache => (occupied c).card)).countWith
    (fun c => Pr{let y ← m}[y = c])

/-- A collision costs at most the second binomial moment divided by the range size. -/
theorem prEvent_romImpl_collision_le_hasseDeriv
    (p : OracleComp (unifSpec + (D →ₒ R)) α) :
    Pr{let z ← (simulateQ (D →ₒ R).romImpl p).run ∅}[CacheHasCollision z.2] ≤
      (hasseDeriv 2 (occupiedPolynomial p)).eval 1 / Fintype.card R := by
  classical
  refine (prEvent_romImpl_collision_le_expected_pairs p).trans_eq ?_
  rw [← tsum_prEvent_map_mul ((simulateQ (D →ₒ R).romImpl p).run ∅) Prod.snd pairPotential,
    occupiedPolynomial, PFunctor.hasseDeriv_countWith_ofArity_eval_one, tsum_fintype,
    ENNReal.div_eq_inv_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [pairPotential, ENNReal.div_eq_inv_mul]
  ac_rfl

end OracleComp
