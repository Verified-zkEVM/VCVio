/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryChord

/-!
# Endpoint checks for the history hybrid

The sharp event bound at squared chord one is three quarters. At squared chord two
the two endpoints can already be orthogonal. Larger budgets must keep the cap at one.

The examples check the three-quarter bound, saturation at two and the dependence on trace loss.
They fail if the unit-cost estimate weakens to one or the loss parameter disappears.
-/

public section

open Quantum QuantumRuntime
open scoped ENNReal

namespace VCVioTest.HistoryChord

/-- At zero cost the two endpoints have the same success probability. -/
example {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : (1 - √(1 - p)) ^ 2 + (√p) ^ 2 ≤ 0) : p = 0 := by
  exact le_antisymm (by simpa using le_of_chord_zero hp hp' h) hp

/-- A unit squared chord gives a strict improvement over the uncurved bound of one. -/
example {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : (1 - √(1 - p)) ^ 2 + (√p) ^ 2 ≤ 1) : p ≤ 3 / 4 := by
  exact (le_of_chord_zero hp hp' h).trans (by norm_num)

/-- The improved bound is attained. -/
example : (1 - √(1 - (3 / 4 : ℝ))) ^ 2 + (√(3 / 4 : ℝ)) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4),
    show (1 : ℝ) - 3 / 4 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- For orthogonal outcomes the clamped bound stays at one even above the cutoff. -/
example {c : ℝ} (h : 2 ≤ c) : 1 ≤ 1 - (1 - min 1 (c / 2)) ^ 2 := by
  apply le_of_chord_zero zero_le_one le_rfl
  norm_num
  exact h

/-- A loss budget of one quarter still gives a gain at squared cost one. -/
example {a b p : ℝ} (ha : 3 / 4 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b + p ≤ 1)
    (hd : (√a - √b) ^ 2 + p ≤ 1) : p ≤ 55 / 64 := by
  apply (le_of_chord_loss (loss := 1 / 4) (by linarith) hb ha' hb' (by norm_num)
    (by linarith) hd).trans
  norm_num

/-- The bound scales with branch mass, including the zero branch.
At weights two the coefficient on the mass budget is one half. -/
example {m u v p r b c : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (ht : v + r ≤ m) (hs : v + r ≤ u + p + b)
    (hd : (√u - √v) ^ 2 + (√p - √r) ^ 2 ≤ c) :
    3 * r ≤ 2 * c + 3 * p + b + m := by
  have h := affine_chord_le_of_mass (t := 2) (w := 2) hu hv hp hr ht hs hd
    (by norm_num) (by norm_num)
  linarith only [h]

/-- With equal total masses the affine comparison allows reference wins. -/
example {u v p r c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (ht : v + r ≤ 1) (hs : v + r = u + p)
    (hd : (√u - √v) ^ 2 + (√p - √r) ^ 2 ≤ c) :
    r ≤ 2 * (p + c) := by
  have h := affine_chord_le (b := 0) (t := 1) (w := 2) hu hv hp hr ht
    (by linarith) hd le_rfl (by norm_num)
  linarith only [h]

end VCVioTest.HistoryChord
