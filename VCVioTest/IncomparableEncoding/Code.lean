/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.IncomparableEncoding.Code
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Encoding convention probes

For length two and radix four, `(0, 3)` and `(1, 2)` both sum to three. Coordinate zero
increases and coordinate one decreases. The distinct pair `(0, 1)` and `(1, 2)` is comparable
and cannot belong to an incomparable code. The binary words `(0, 1)` and `(1, 0)` form an
incomparable code. Empty domains, empty alphabets, singleton alphabets, and unattainable sums
have their ordinary finite-function meanings.
-/

public section

namespace VCVioTest.IncomparableCode

open IncomparableEncoding

/-- A probe-only sum slice for testing arbitrary radix boundaries. -/
@[expose] def sumSlice (n radix target : ℕ) : Set (Codeword n radix) :=
  {x | x.digitSum = target}

/-- Membership in the sum slice is exactly the specified target digit sum. -/
theorem mem_sumSlice {n radix target : ℕ} {x : Codeword n radix} :
    x ∈ sumSlice n radix target ↔ x.digitSum = target := Iff.rfl

/-- The digit sum of the radix-four word `(2, 0, 1)` is three. -/
theorem digitSum_two_zero_one : Codeword.digitSum (![2, 0, 1] : Codeword 3 4) = 3 := by
  decide

/-- The empty word has digit sum zero. -/
theorem digitSum_empty (x : Codeword 0 4) : x.digitSum = 0 := by
  simp [Codeword.digitSum]

/-- The nontrivial pair has the common target sum three. -/
theorem fixed_sum_pair_mem :
    (![0, 3] : Codeword 2 4) ∈ sumSlice 2 4 3 ∧
    (![1, 2] : Codeword 2 4) ∈ sumSlice 2 4 3 := by
  simp [sumSlice, Codeword.digitSum, Fin.sum_univ_two]

/-- Coordinate zero of the first word is strictly smaller: zero is below one. -/
theorem fixed_sum_pair_lt :
    (![0, 3] : Codeword 2 4) 0 < (![1, 2] : Codeword 2 4) 0 := by
  decide

/-- Coordinate one of the second word is strictly smaller: two is below three. -/
theorem fixed_sum_pair_reverse_lt :
    (![1, 2] : Codeword 2 4) 1 < (![0, 3] : Codeword 2 4) 1 := by
  decide

/-- The distinct sum-three words satisfy the direct two-word relation. -/
theorem fixed_sum_pair_incomparable :
    IncomparableWords (![0, 3] : Codeword 2 4) ![1, 2] := by
  apply incomparableWords_of_sum_eq
  · decide
  · simp [Codeword.digitSum, Fin.sum_univ_two]

/-- The binary words `(0, 1)` and `(1, 0)` form an incomparable code. -/
theorem binary_sum_one_code_incomparable :
    IncomparableCode {word : Codeword 2 2 | word = ![0, 1] ∨ word = ![1, 0]} := by
  intro x hx y hy hne
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    exact incomparableWords_of_sum_eq hne (by decide)

/-- The binary words of length two whose digit values sum to one form an incomparable code. -/
theorem raw_sum_one_code_incomparable :
    IncomparableCode {word : Codeword 2 2 | ∑ i, (word i).val = 1} := by
  intro x hx y hy hne
  exact incomparableWords_of_sum_eq hne (hx.trans hy.symm)

/-- Equal words are not incomparable, even though their singleton code is incomparable. -/
theorem identical_pair_not_incomparable :
    ¬ IncomparableWords (![0, 3] : Codeword 2 4) ![0, 3] := by
  intro h
  obtain ⟨i, hi⟩ := h.1
  exact (lt_irrefl _) hi

/-- The comparable pair is distinct. -/
theorem comparable_pair_ne :
    (![0, 1] : Codeword 2 4) ≠ (![1, 2] : Codeword 2 4) := by
  decide

/-- Every coordinate of the first comparable word is below the second. -/
theorem comparable_pair_le :
    ∀ i, (![0, 1] : Codeword 2 4) i ≤ (![1, 2] : Codeword 2 4) i := by
  decide

/-- The coordinatewise comparable pair fails the direct two-word relation. -/
theorem comparable_pair_not_incomparable :
    ¬ IncomparableWords (![0, 1] : Codeword 2 4) ![1, 2] := by
  intro h
  obtain ⟨j, hj⟩ := h.2
  exact (not_lt_of_ge (comparable_pair_le j)) hj

/-- A set containing this comparable distinct pair fails the global incomparability law. -/
theorem comparable_pair_excluded :
    ¬ IncomparableCode ({![0, 1], ![1, 2]} : Set (Codeword 2 4)) := by
  intro h
  obtain ⟨j, hj⟩ := (h (by simp) (by simp) comparable_pair_ne).2
  exact (not_lt_of_ge (comparable_pair_le j)) hj

/-- An empty word has sum zero, even when its alphabet is empty. -/
theorem zero_length_zero_radix : sumSlice 0 0 0 = Set.univ := by
  ext x
  simp [sumSlice, Codeword.digitSum]

/-- No empty word has sum one. -/
theorem zero_length_impossible_sum : sumSlice 0 4 1 = ∅ := by
  ext x
  simp [sumSlice, Codeword.digitSum]

/-- A nonempty word cannot have digits in an empty alphabet. -/
theorem zero_radix_empty : sumSlice 1 0 0 = ∅ := by
  ext x
  exact Fin.elim0 (x 0)

/-- With a singleton alphabet, the length-two zero-sum code contains exactly the zero word. -/
theorem singleton_radix_code :
    sumSlice 2 1 0 = {(![0, 0] : Codeword 2 1)} := by
  ext x
  have hx : x = ![0, 0] := Subsingleton.elim _ _
  simp [sumSlice, Codeword.digitSum, hx]

/-- At length one, target two selects exactly the digit two. -/
theorem singleton_length_code :
    sumSlice 1 4 2 = {(![2] : Codeword 1 4)} := by
  ext x
  simp only [mem_sumSlice, Codeword.digitSum, Fin.sum_univ_one, Set.mem_singleton_iff]
  constructor
  · intro h
    funext i
    fin_cases i
    exact Fin.ext h
  · intro h
    simp [h]

/-- Two radix-four digits sum to at most six, so target seven is impossible. -/
theorem impossible_sum_code : sumSlice 2 4 7 = ∅ := by
  ext x
  simp only [mem_sumSlice, Codeword.digitSum, Fin.sum_univ_two, Set.mem_empty_iff_false,
    iff_false]
  have hzero := (x 0).isLt
  have hone := (x 1).isLt
  omega

/-! ## The first strictly smaller coordinate -/

/-- The first coordinate at which the first word is below the second is returned. -/
example : IncomparableEncoding.findLt (n := 3) (radix := 4) ![2, 0, 1] ![1, 3, 2] = some 1 := by
  decide

/-- A word that is nowhere below the other gives no coordinate. -/
example : IncomparableEncoding.findLt (n := 2) (radix := 4) ![2, 3] ![2, 1] = none := by decide

/-- At the returned coordinate the first word is below the second. -/
example : (![2, 0, 1] : IncomparableEncoding.Codeword 3 4) 1 < ![1, 3, 2] 1 :=
  IncomparableEncoding.findLt_sound (x := ![2, 0, 1]) (y := ![1, 3, 2]) (by decide)

/-- In the incomparable code `{![0, 1], ![1, 0]}`, each word is below the other somewhere. -/
example : (IncomparableEncoding.findLt (n := 2) (radix := 2) ![0, 1] ![1, 0]).isSome :=
  IncomparableEncoding.IncomparableCode.isSome_findLt (C := {![0, 1], ![1, 0]})
    (by
      intro x hx y hy hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hne | decide)
    (by simp) (by simp) (by decide)

end VCVioTest.IncomparableCode
