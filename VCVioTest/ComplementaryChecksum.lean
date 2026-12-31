/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.Algorithms.ComplementaryChecksum.Basic
public import VCVio.Algorithms.RadixEncoding

/-!
# Complementary-checksum decoder regressions

Both endian conventions reconstruct the same checksum but place its decreasing coordinate at
different positions. Leading zeroes and a nonsymmetric radix-4 example distinguish the layouts.
-/

public section

namespace VCVioTest.ComplementaryChecksum

open VCVio.Algorithms
open VCVio.Algorithms.RadixEncoding

/-- A radix-4 checksum word with two big-endian checksum digits. -/
@[expose] def wordBE (payload : List ℕ) : List ℕ :=
  ComplementaryChecksum.append (fun n => digitsOfBaseW n 4 2) 4 payload

/-- A radix-4 checksum word using the padded little-endian representation. -/
@[expose] def wordLE (payload : List ℕ) : List ℕ :=
  ComplementaryChecksum.append (Nat.digitsAppend 4 2) 4 payload

example : digitsOfBaseW 22 4 3 = [1, 1, 2] := by decide
example : digitsOfBaseW 22 4 4 = [0, 1, 1, 2] := by decide
example : Nat.digitsAppend 4 4 22 = [2, 1, 1, 0] := by
  rw [Nat.digitsAppend_eq_ofFn 4 4 22 (by decide) (by decide)]
  decide
example : digitsOfBaseW 22 4 0 = [] := rfl

/-- The shared big-endian inverse recovers the nonsymmetric three-digit value. -/
theorem big_endian_reconstruct : fromBaseW 4 (digitsOfBaseW 22 4 3) = 22 :=
  fromBaseW_digitsOfBaseW_of_lt 22 4 3 (by decide)

/-- The canonical little-endian inverse recovers the same value. -/
theorem little_endian_reconstruct : Nat.ofDigits 4 (Nat.digitsAppend 4 3 22) = 22 :=
  (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 4) 3).2 (by decide)

example : wordBE [0, 0] = [0, 0, 1, 2] := by decide
example : wordBE [1, 1] = [1, 1, 1, 0] := by decide
example : wordLE [0, 0] = [0, 0, 2, 1] := by
  change [0, 0] ++ Nat.digitsAppend 4 2 6 = _
  rw [Nat.digitsAppend_eq_ofFn 4 2 6 (by decide) (by decide)]
  decide
example : wordLE [1, 1] = [1, 1, 0, 1] := by
  change [1, 1] ++ Nat.digitsAppend 4 2 4 = _
  rw [Nat.digitsAppend_eq_ofFn 4 2 4 (by decide) (by decide)]
  decide

/-- Advancing both payload digits forces a decrease in the big-endian checksum. -/
theorem big_endian_not_le : ¬ List.Forall₂ (· ≤ ·) (wordBE [0, 0]) (wordBE [1, 1]) := by
  intro hle
  have heq := ComplementaryChecksum.eq_of_append_le (base := 4)
    (fun n => digitsOfBaseW n 4 2) (fromBaseW 4)
    (by decide : ([0, 0] : List ℕ).length = ([1, 1] : List ℕ).length)
    (by simp) (by simp) (fun h => fromBaseW_pointwiseLE h) (by decide) (by decide) hle
  exact (by decide : ([0, 0] : List ℕ) ≠ [1, 1]) heq

/-- The decoder-parametric law also forbids advancement in the little-endian layout. -/
theorem little_endian_not_le : ¬ List.Forall₂ (· ≤ ·) (wordLE [0, 0]) (wordLE [1, 1]) := by
  intro hle
  have heq := ComplementaryChecksum.eq_of_append_le (base := 4)
    (Nat.digitsAppend 4 2) (Nat.ofDigits 4)
    (by decide : ([0, 0] : List ℕ).length = ([1, 1] : List ℕ).length)
    (by simp) (by simp) (Nat.ofDigits_le_of_forall₂ 4)
    ((Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 4) 2).2 (by decide))
    ((Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 4) 2).2 (by decide)) hle
  exact (by decide : ([0, 0] : List ℕ) ≠ [1, 1]) heq

/-! ## Radix three -/

/-- The largest checksum of two radix-three digits is four, which needs two digits. -/
theorem width_three_two : ComplementaryChecksum.width 3 2 = 2 := by decide

/-- The largest checksum of two radix-three digits is below `3 ^ width 3 2` but not below `3 ^ 1`.
-/
theorem max_checksum_three_two :
    2 * (3 - 1) < 3 ^ ComplementaryChecksum.width 3 2 ∧ ¬ 2 * (3 - 1) < 3 ^ 1 :=
  ⟨ComplementaryChecksum.mul_pred_lt_pow_width (by decide) 2, by decide⟩

/-- Every radix-three checksum of two digits is below nine, whatever the digits. -/
theorem value_three_lt_nine (a b : ℕ) : ComplementaryChecksum.value 3 [a, b] < 9 := by
  simpa [width_three_two] using
    ComplementaryChecksum.value_lt_pow_width (by decide : 1 < 3) [a, b]

/-- The padded radix-three checksum digits of the payload `[0, 1]` decode to its checksum three. -/
theorem radix_three_reconstruct :
    Nat.ofDigits 3 (Nat.digitsAppend 3 (ComplementaryChecksum.width 3 2)
      (ComplementaryChecksum.value 3 [0, 1])) = 3 :=
  (ComplementaryChecksum.ofDigits_digitsAppend_value (by decide) [0, 1]).trans (by decide)

/-- The radix-three payload `(0, 1)`. -/
@[expose] def zeroOne : Fin 2 → Fin 3 := fun i => if i = 0 then 0 else 1

/-- The radix-three payload `(1, 1)`. -/
@[expose] def oneOne : Fin 2 → Fin 3 := fun _ => 1

/-- The payload `(0, 1)` is coordinatewise below `(1, 1)` and different from it, so the padded
checksum digits of `(0, 1)` are not coordinatewise below those of `(1, 1)`. -/
theorem radix_three_checksum_digits_not_le :
    ¬ List.Forall₂ (· ≤ ·)
      (Nat.digitsAppend 3 (ComplementaryChecksum.width 3 2)
        (ComplementaryChecksum.value 3 (List.ofFn fun i => (zeroOne i).val)))
      (Nat.digitsAppend 3 (ComplementaryChecksum.width 3 2)
        (ComplementaryChecksum.value 3 (List.ofFn fun i => (oneOne i).val))) :=
  fun h => (by decide : zeroOne ≠ oneOne)
    (ComplementaryChecksum.fin_eq_of_le_of_digitsAppend_le (by decide) zeroOne oneOne
      (by decide) h)

end VCVioTest.ComplementaryChecksum
