/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.PhasePolynomial

/-!
# A shared read correlates the two phase costs

A false first bit gives one commitment key and no extra opening key. A true
bit gives two commitment keys and one extra opening key. The opening always
rereads the first key. The joint polynomial is (X + X²Y)/2.
-/

public section

open OracleComp OracleSpec Polynomial
open scoped ENNReal

namespace PhasePolynomialTest

abbrev Client := OracleComp (unifSpec + (Fin 3 →ₒ Bool))

def read (i : Fin 3) : Client Bool :=
  liftM ((unifSpec + (Fin 3 →ₒ Bool)).query (.inr i))

def commit : Client Unit := do
  if ← read 0 then
    let _ ← read 1
    return ()

def opening (_ : Unit) : Client Unit := do
  if ← read 0 then
    let _ ← read 2
    return ()

def counts := phaseCounts commit opening

example : PhaseCounts.diagonal counts = occupiedPolynomial (commit >>= opening) :=
  phaseCounts_diagonal _ _

example : PhaseCounts.expectedRat counts (fun i _ => i) = 3 / 2 := by decide +kernel
example : PhaseCounts.expectedRat counts (fun _ j => j) = 1 / 2 := by decide +kernel

example : (PhaseCounts.joint counts).coeff
    (Finsupp.single false 2 + Finsupp.single true 1) = 1 / 2 := by
  rw [PhaseCounts.coeff_joint]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, add_zero, zero_add]
  rw [← FinRatPMF.finRatImpl.prEvent_simulateQ, prEvent_eq_evalDist_singleton,
    FinRatPMF.Raw.evalDist_apply_singleton_eq_prob]
  have h : (simulateQ (FinRatPMF.finRatImpl (spec := unifSpec)) counts).prob (2, 1) =
      1 / 2 := by decide +kernel
  rw [h]
  norm_num [ENNReal.coe_inv]

-- The product of the means would give only 3/4.
example : PhaseCounts.mixed counts = 1 := by
  rw [PhaseCounts.mixed_eq_expected, PhaseCounts.expected_eq_rat,
    show PhaseCounts.expectedRat counts (· * ·) = 1 by decide +kernel]
  simp

example : (hasseDeriv 2 (occupiedPolynomial (commit >>= opening))).eval 1 = 3 / 2 := by
  rw [← phaseCounts_diagonal, PhaseCounts.pairs, PhaseCounts.mixed_eq_expected]
  simp only [PhaseCounts.expected_eq_rat]
  rw [show PhaseCounts.expectedRat (phaseCounts commit opening) (fun i _ => i.choose 2) =
        1 / 2 by decide +kernel,
    show PhaseCounts.expectedRat (phaseCounts commit opening) (· * ·) = 1 by decide +kernel,
    show PhaseCounts.expectedRat (phaseCounts commit opening) (fun _ j => j.choose 2) =
        0 by decide +kernel]
  norm_num [ENNReal.coe_inv]
  conv_lhs => rhs; rw [← ENNReal.div_self (show (2 : ℝ≥0∞) ≠ 0 by norm_num) (by finiteness)]
  rw [← one_div, ← ENNReal.add_div]
  norm_num

end PhasePolynomialTest
