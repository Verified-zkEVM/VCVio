/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD

/-!
# Ordered radix digits

Pointwise comparison of natural digit lists compares their reconstructed values. Reversal
connects the little-endian reconstruction to a big-endian accumulator, and padded digit
coordinates agree with quotient remainders.
-/

public section

namespace Nat

/-- Coordinatewise larger digit lists have larger numerical values at a fixed radix. -/
theorem ofDigits_le_of_forall₂ (b : ℕ) {xs ys : List ℕ}
    (h : List.Forall₂ (· ≤ ·) xs ys) : ofDigits b xs ≤ ofDigits b ys := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => rw [ofDigits_cons, ofDigits_cons]; gcongr

/-- Reconstructing the reversed list is the big-endian multiply-add fold. -/
theorem ofDigits_reverse_eq_foldl (b : ℕ) (ds : List ℕ) :
    ofDigits b ds.reverse = ds.foldl (fun acc d => acc * b + d) 0 := by
  simp [ofDigits_eq_foldr, List.foldr_reverse, Nat.add_comm, Nat.mul_comm]

/-- The padded low-first digit at any coordinate is the corresponding quotient remainder. -/
theorem getD_digitsAppend (b l n i : ℕ) (hb : 1 < b) (hn : n < b ^ l) :
    (digitsAppend b l n).getD i 0 = n / b ^ i % b := by
  have hds := (mapsTo_digitsAppend hb l hn).2
  have hrec : ofDigits b (digitsAppend b l n) = n := (setInvOn_digitsAppend_ofDigits hb l).2 hn
  generalize digitsAppend b l n = ds at hds hrec ⊢
  subst hrec
  rw [ofDigits_div_pow_eq_ofDigits_drop i (by omega) ds hds, ofDigits_mod_eq_head!]
  rcases Nat.lt_or_ge i ds.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi, List.drop_eq_getElem_cons hi, List.head!_cons,
      Nat.mod_eq_of_lt (hds _ (List.getElem_mem hi))]
  · simp [List.drop_eq_nil_of_le hi, hi]

/-- Padded digits are the finite tuple of quotient remainders at the prescribed width. -/
theorem digitsAppend_eq_ofFn (b l n : ℕ) (hb : 1 < b) (hn : n < b ^ l) :
    digitsAppend b l n = List.ofFn (fun i : Fin l => n / b ^ i.val % b) := by
  refine List.ext_getElem (by simp [length_digitsAppend hb l hn]) fun i hi _ => ?_
  rw [← List.getD_eq_getElem _ 0 hi, getD_digitsAppend b l n i hb hn, List.getElem_ofFn]

end Nat
