/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.TaggedSharpness

/-!
# Hidden exceptions in a single tagged lane

The test fails if the one-hit threshold grows with the number of users.
-/

public section
namespace VCVioTest.TaggedSharpness
open Quantum.AllowedTable.Parallel
export Quantum.AllowedTable.Parallel.TaggedSharpness
  (minus flip amplitude minus_ne_zero hidden_price_eq batchPrice_iff)

/-- A single exceptional value among 256 attains price 1/64. -/
theorem one_hit {U : Type} [Fintype U] [DecidableEq U] [Nonempty U] (rate : ℝ) :
    BatchPrice (fun _ : Empty => (∅ : Finset Unit)) (fun _ : Unit => 1)
      (fun (_ : Unit) _ _ _ _ => (0 : ZMod 2))
      (fun _ _ => flip (U := U) (fun z : Fin 256 => decide (z = 0))) rate ↔
      1 / 64 ≤ rate := by
  rw [batchPrice_iff]
  have e : (Finset.univ.filter fun z : Fin 256 => z = 0) = {0} := by ext; simp
  norm_num [e]

end VCVioTest.TaggedSharpness
