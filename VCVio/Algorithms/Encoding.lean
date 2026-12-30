/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny, Alexander Hicks
-/

module

public import Mathlib.Data.UInt

/-!
# Shared byte encodings

Fixed-width big-endian encoding of natural numbers. Values wider than the
requested width retain their least significant bytes.
-/

public section

namespace VCVio.Algorithms.Encoding

/-- Encode a natural number in exactly `width` bytes, most significant byte first. -/
@[expose] def natToBytesBE (x width : ℕ) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofNat (x / 256 ^ (width - 1 - i) % 256))

@[simp] theorem natToBytesBE_length (x width : ℕ) :
    (natToBytesBE x width).length = width := by
  simp [natToBytesBE]

theorem natToBytesBE_zero (x : ℕ) : natToBytesBE x 0 = [] := rfl

/-- The last byte is the least significant one. -/
theorem natToBytesBE_succ (x width : ℕ) :
    natToBytesBE x (width + 1) = natToBytesBE (x / 256) width ++ [UInt8.ofNat x] := by
  have h (i : ℕ) (hi : i < width) : x / 256 ^ (width - i) = x / 256 / 256 ^ (width - 1 - i) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ', show width - 1 - i + 1 = width - i by omega]
  simp +contextual [natToBytesBE, List.range_succ, h, UInt8.ofNat_eq_iff_mod_eq_toNat]

/-- The low `width` bytes of `x` in front of `acc`. Each step drops one byte of `x`, so no power
of 256 is computed. -/
def natToBytesBEAcc : (width x : ℕ) → (acc : List UInt8) → List UInt8
  | 0, _, acc => acc
  | width + 1, x, acc => natToBytesBEAcc width (x / 256) (UInt8.ofNat x :: acc)

/-- `natToBytesBEAcc` puts the bytes of `natToBytesBE` in front of `acc`. -/
theorem natToBytesBEAcc_eq (width x : ℕ) (acc : List UInt8) :
    natToBytesBEAcc width x acc = natToBytesBE x width ++ acc := by
  induction width generalizing x acc with
  | zero => rfl
  | succ width ih => simp [natToBytesBEAcc, natToBytesBE_succ, ih]

/-- `natToBytesBE` without powers of 256. -/
def natToBytesBEFast (x width : ℕ) : List UInt8 := natToBytesBEAcc width x []

/-- Calls of `natToBytesBE` compile as calls of `natToBytesBEFast`. -/
@[csimp] theorem natToBytesBE_eq_natToBytesBEFast : @natToBytesBE = @natToBytesBEFast := by
  funext x width
  simp [natToBytesBEFast, natToBytesBEAcc_eq]

end VCVio.Algorithms.Encoding
