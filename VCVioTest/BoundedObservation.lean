/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.PRF.Perfect

/-! # Fixed and adaptive statistical distance for small restrictions -/

public section
namespace BoundedObservationTest

/-- Numerator of total variation with common denominator 16. -/
@[expose] def distance (i j k : Fin 3) : ℕ :=
  let read (t : Bool × Bool × Bool) :=
    let f : Fin 3 → Bool := ![t.1, t.2.1, t.2.2]
    (f i, f (if f i then k else j))
  let biased :=
    [(false, false, false), (true, false, false), (true, true, false), (false, false, true)]
  let all := (List.product [false, true] (List.product [false, true] [false, true]))
  let mass := fun v =>
    let a := 2 * (biased.map read).count v
    let b := (all.map read).count v
    (a - b) + (b - a)
  mass (false, false) + mass (false, true) + mass (true, false) + mass (true, true)

-- Fixed pairs have distance at most 1/4. A response-dependent second query reaches 1/2.
example : (∀ i j, distance i j j ≤ 4) ∧ distance 0 1 2 = 8 := by decide

end BoundedObservationTest
