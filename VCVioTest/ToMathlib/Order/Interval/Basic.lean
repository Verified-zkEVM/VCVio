/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import Mathlib.Order.Fin.Basic
public import ToMathlib.Order.Interval.Basic

/-!
# Checks for membership in nonempty intervals

`decide` evaluates membership in `[2, 4]` at `Fin 8`, inside, outside and at both endpoints, and
at `ℕ`, inside and outside. `simp` proves that every element lies in `⊤` at a variable size. The
checks fail if the instance search stops finding the decidability instance or if
`NonemptyInterval.mem_top` leaves the `simp` set.
-/

public section

namespace VCVioTest.NonemptyIntervalMem

/-- The interval `[2, 4]` in `Fin 8`. -/
def middle : NonemptyInterval (Fin 8) := ⟨(2, 4), by decide⟩

example : (2 : Fin 8) ∈ middle ∧ (3 : Fin 8) ∈ middle ∧ (4 : Fin 8) ∈ middle := by decide

example : (1 : Fin 8) ∉ middle ∧ (5 : Fin 8) ∉ middle := by decide

example : (3 : ℕ) ∈ (⟨(2, 4), by decide⟩ : NonemptyInterval ℕ) := by decide

example : (5 : ℕ) ∉ (⟨(2, 4), by decide⟩ : NonemptyInterval ℕ) := by decide

example (n : ℕ) [NeZero n] (a : Fin n) : a ∈ (⊤ : NonemptyInterval (Fin n)) := by simp

end VCVioTest.NonemptyIntervalMem
