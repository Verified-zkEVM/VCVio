/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryMeasurement

/-!
# Regression tests for two-outcome comparisons

The accepting mass and the discarded mass both reduce the guaranteed
rejecting mass. A comparison with zero cost still preserves acceptance.

Dropping the trace loss or charging positive error at zero cost breaks these endpoints.
-/

public section

open Quantum.QuantumRuntime

/-- Zero reference acceptance and full survival give the single-block curve. -/
example {v r : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r) (ht : v + r ≤ 1)
    (hd : (1 - √v) ^ 2 + r ≤ 1) : √r ≤ √(3 / 4 : ℝ) := by
  have h := le_of_chord_with_reference (u := 1) (p := 0) (loss := 0) (c := 1)
    (by norm_num) hv (by norm_num) hr (by norm_num) ht (by norm_num)
    (by simpa [Real.sq_sqrt hr] using hd)
  norm_num [min_def, max_def] at h ⊢
  exact h

/-- Reference acceptance 1/16 and missing mass 3/16 give a total allowance of 1/4. -/
example {v r : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r) (ht : v + r ≤ 1)
    (hd : (√(3 / 4) - √v) ^ 2 + (√(1 / 16) - √r) ^ 2 ≤ 1) :
    √r ≤ √(1 / 16) + √(55 / 64) := by
  have h := le_of_chord_with_reference (u := 3 / 4) (p := 1 / 16) (loss := 3 / 16)
    (by norm_num) hv (by norm_num) hr (by norm_num) ht (by norm_num) hd
  norm_num [min_def, max_def] at h ⊢
  exact h

/-- With no disagreement a lossy reference incurs no extra root charge. -/
example {u v p r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hs : u + p ≤ 1) (ht : v + r ≤ 1) (hd : (√u - √v) ^ 2 + (√p - √r) ^ 2 ≤ 0) :
    √r ≤ √p := by
  have h := le_of_chord_with_reference (loss := 1) hu hv hp hr hs ht (by linarith) hd
  exact h.trans (by simpa using add_le_add (le_refl (√p)) (Real.sqrt_le_sqrt
    (min_le_left (0 : ℝ) (1 + p + (1 - (1 - min 1 (max 0 (0 - (1 + p)) / 2)) ^ 2)))))
