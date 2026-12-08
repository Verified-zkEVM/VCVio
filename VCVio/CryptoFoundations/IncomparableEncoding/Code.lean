/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Bounded codewords and equal-sum incomparability

The global code law requires distinct codewords to have strict coordinates in both directions.
Equal digit sums (`Codeword.digitSum`) suffice for this property at any length and radix.
`findLt x y` returns the first coordinate at which `x` is strictly below `y`, and finds one for
any two distinct members of an incomparable code.
-/

public section

namespace IncomparableEncoding

/-- A word of length `n` whose digits are natural numbers strictly below `radix`. -/
abbrev Codeword (n radix : ℕ) := Fin n → Fin radix

/-- There are `r ^ v` words of length `v` in radix `r`. -/
theorem Codeword.card (v r : ℕ) :
    Fintype.card (Codeword v r) = r ^ v := by
  simp [Codeword]

/-- The sum of the digits of a word, as natural numbers. -/
@[expose] def Codeword.digitSum {n radix : ℕ} (x : Codeword n radix) : ℕ :=
  ∑ i, (x i).val

/-- Two words have a strictly smaller coordinate in each direction. -/
@[expose] def IncomparableWords {n radix : ℕ} (x y : Codeword n radix) : Prop :=
  (∃ i, x i < y i) ∧ (∃ j, y j < x j)

/-- Any two distinct members of a single global code have strict coordinates in both directions. -/
@[expose] def IncomparableCode {n radix : ℕ} (C : Set (Codeword n radix)) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → x ≠ y →
    (∃ i, x i < y i) ∧ (∃ j, y j < x j)

/-- Comparable words with equal digit sums are equal. -/
private theorem eq_of_sum_eq_of_le {n radix : ℕ} {x y : Codeword n radix}
    (hsum : x.digitSum = y.digitSum)
    (hle : ∀ i, x i ≤ y i) : x = y := by
  have hcoords : ∀ i ∈ Finset.univ, (x i).val = (y i).val :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ show (x i).val ≤ (y i).val from hle i).mp hsum
  funext i
  exact Fin.ext (hcoords i (Finset.mem_univ i))

/-- Distinct words with equal digit sums are incomparable. -/
theorem incomparableWords_of_sum_eq {n radix : ℕ} {x y : Codeword n radix}
    (hne : x ≠ y) (hsum : x.digitSum = y.digitSum) :
    IncomparableWords x y := by
  have strict_coordinate : ∀ {a b : Codeword n radix},
      a ≠ b → a.digitSum = b.digitSum → ∃ i, a i < b i := by
    intro a b hab hsum'
    by_contra h
    have hle : ∀ i, b i ≤ a i := by
      intro i
      exact le_of_not_gt (fun hi ↦ h ⟨i, hi⟩)
    exact hab (eq_of_sum_eq_of_le hsum'.symm hle).symm
  exact ⟨strict_coordinate hne hsum, strict_coordinate hne.symm hsum.symm⟩

/-- The first coordinate at which `x` is strictly below `y`, if there is one. -/
@[expose] def findLt {n radix : ℕ} (x y : Codeword n radix) : Option (Fin n) :=
  Fin.find? fun i => decide (x i < y i)

/-- At the coordinate returned by `findLt`, `x` is strictly below `y`. -/
theorem findLt_sound {n radix : ℕ} {x y : Codeword n radix} {i : Fin n}
    (hi : findLt x y = some i) : x i < y i :=
  of_decide_eq_true (Fin.eq_true_of_find?_eq_some hi)

/-- `findLt x y` finds a coordinate exactly when `x` is strictly below `y` somewhere. -/
theorem isSome_findLt_iff {n radix : ℕ} {x y : Codeword n radix} :
    (findLt x y).isSome ↔ ∃ i, x i < y i := by
  simp [findLt]

/-- For two distinct members of an incomparable code, `findLt` finds a coordinate. -/
theorem IncomparableCode.isSome_findLt {n radix : ℕ} {C : Set (Codeword n radix)}
    (hC : IncomparableCode C) {x y : Codeword n radix} (hx : x ∈ C) (hy : y ∈ C)
    (hne : x ≠ y) : (findLt x y).isSome :=
  isSome_findLt_iff.mpr (hC hx hy hne).1

end IncomparableEncoding
