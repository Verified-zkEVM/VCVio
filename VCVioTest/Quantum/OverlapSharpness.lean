/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.OverlapSharpness

/-!
# Concrete checks of the optimal single-lane price

The examples check the exact thresholds with and without hidden hits. Adding the two
half-probabilities would give four in the second example and fail the check for three.
-/

public section
namespace VCVioTest.OverlapSharpness
open Quantum.AllowedTable.Parallel
export Quantum.AllowedTable.Parallel.OverlapSharpness
  (phase test input input_norm output_norm price price_iff linear_coefficient_ge_eight)
export Quantum.AllowedTable.Parallel.OverlapSharpness (fraction jointRead jointPrice_iff)

/-- Permitting just one bit value gives an exact price of two. -/
theorem one_bit (rate : ℝ) : price ({0} : Finset (Fin 2)) rate ↔ 2 ≤ rate := by
  rw [price_iff _ (by simp), overlap, Real.sq_sqrt (by positivity)]
  norm_num

/-- Half of the hidden values hit and half of the table answers are forbidden.
The joint price is exactly three. -/
theorem half_hit_half_forbidden (rate : ℝ) :
    BatchPrice (fun _ : Unit => ({0} : Finset (Fin 2))) (fun _ : Unit => 1)
      (fun (_ : Unit) _ => test {0}) (fun _ _ => jointRead {0} (fun b : Bool => b)) rate ↔
      3 ≤ rate := by
  have h : fraction (fun b : Bool => b) = 1 / 2 := by
    rw [fraction, show (Finset.univ.filter fun b : Bool => b = true) = {true} by decide]
    norm_num
  rw [jointPrice_iff _ _ (by simp), h, overlap, Real.sq_sqrt (by positivity)]
  norm_num

end VCVioTest.OverlapSharpness
