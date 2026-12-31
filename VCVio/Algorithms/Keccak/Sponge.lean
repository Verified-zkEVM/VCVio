/-
Copyright (c) 2026 Nicolas Consigny. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny
-/

module

public import VCVio.Algorithms.Keccak.Lanes

/-!
# The Keccak sponge on 25 named lanes

The sponge of FIPS 202 on `State`, for a rate of `r` whole lanes. The input is absorbed in place,
one lane of 8 bytes at a time, with one bounds check per block. The final block is padded as it is
read, without a padded copy of the input. Each output block is written one lane at a time into a
buffer of its size.

Reads and writes of whole lanes use machine-word indices (`USize`), which compile to plain loads
and stores. They do not wrap in a buffer of less than `2 ^ 32` bytes, on any platform. A larger
input is read a byte at a time.

`VCVio.Algorithms.Keccak` proves `State.sponge` equal to its byte-wise sponge at the rates of its
hash functions, and registers the equations with `@[csimp]`.

## References

- FIPS 202, §4 (the sponge construction), §5.1 (`pad10*1`), §B.1 (bytes and lanes)
-/

public section

namespace VCVio.Algorithms.Keccak

namespace State

/-- The all-zero state. -/
def zero : State :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-! ## Absorbing -/

/-- The lane of 8 bytes, the first into its low byte (FIPS 202 §B.1). -/
@[inline] def ofBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ^^^ b1.toUInt64 <<< 8 ^^^ b2.toUInt64 <<< 16 ^^^ b3.toUInt64 <<< 24 ^^^
    b4.toUInt64 <<< 32 ^^^ b5.toUInt64 <<< 40 ^^^ b6.toUInt64 <<< 48 ^^^ b7.toUInt64 <<< 56

/-- The lane of the bytes `g o, …, g (o + 7)`. -/
@[inline] def laneOf (g : ℕ → UInt8) (o : ℕ) : UInt64 :=
  ofBytes (g o) (g (o + 1)) (g (o + 2)) (g (o + 3)) (g (o + 4)) (g (o + 5)) (g (o + 6)) (g (o + 7))

/-- Byte `i` of `b`, or `0` past its end. -/
@[inline] def byteAt (b : ByteArray) (i : ℕ) : UInt8 :=
  if h : i < b.size then b[i] else 0

/-- Adding `k < 8` to the machine-word index of 8 bytes that lie within a buffer of less than
`2 ^ 32` bytes does not wrap. -/
private theorem toNat_add_of_lt {n : ℕ} {i k : USize} (h : i.toNat + 8 ≤ n ∧ n < 4294967296)
    (hk : k.toNat < 8) : (i + k).toNat = i.toNat + k.toNat := by
  rw [USize.toNat_add, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (by omega) USize.le_size

/-- The lane of the 8 bytes of `b` from byte `i` on, read at a machine-word index. -/
@[inline] def laneU (b : ByteArray) (i : USize) (h : i.toNat + 8 ≤ b.size ∧ b.size < 4294967296) :
    UInt64 :=
  have hi {k : USize} (hk : k.toNat < 8) : (i + k).toNat < b.size := by
    rw [toNat_add_of_lt h hk]; omega
  ofBytes (b.uget i (by omega)) (b.uget (i + 1) (hi (by simp))) (b.uget (i + 2) (hi (by simp)))
    (b.uget (i + 3) (hi (by simp))) (b.uget (i + 4) (hi (by simp))) (b.uget (i + 5) (hi (by simp)))
    (b.uget (i + 6) (hi (by simp))) (b.uget (i + 7) (hi (by simp)))

/-- The lane of the 8 bytes of `b` from byte `o` on. One bounds check covers them all when they
lie within `b`. -/
def laneAt (b : ByteArray) (o : ℕ) : UInt64 :=
  if h : o + 8 ≤ b.size ∧ b.size < 4294967296 then
    laneU b (USize.ofNat o) (by
      rwa [USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by omega) USize.le_size)])
  else laneOf (byteAt b) o

/-- Lanes `f 0, …, f (r - 1)` XORed into the first `r` lanes. -/
@[inline] def xorLanes (r : ℕ) (f : Fin r → UInt64) (A : State) : State :=
  ⟨if h : 0 < r then A.a0 ^^^ f ⟨0, h⟩ else A.a0,
   if h : 1 < r then A.a1 ^^^ f ⟨1, h⟩ else A.a1,
   if h : 2 < r then A.a2 ^^^ f ⟨2, h⟩ else A.a2,
   if h : 3 < r then A.a3 ^^^ f ⟨3, h⟩ else A.a3,
   if h : 4 < r then A.a4 ^^^ f ⟨4, h⟩ else A.a4,
   if h : 5 < r then A.a5 ^^^ f ⟨5, h⟩ else A.a5,
   if h : 6 < r then A.a6 ^^^ f ⟨6, h⟩ else A.a6,
   if h : 7 < r then A.a7 ^^^ f ⟨7, h⟩ else A.a7,
   if h : 8 < r then A.a8 ^^^ f ⟨8, h⟩ else A.a8,
   if h : 9 < r then A.a9 ^^^ f ⟨9, h⟩ else A.a9,
   if h : 10 < r then A.a10 ^^^ f ⟨10, h⟩ else A.a10,
   if h : 11 < r then A.a11 ^^^ f ⟨11, h⟩ else A.a11,
   if h : 12 < r then A.a12 ^^^ f ⟨12, h⟩ else A.a12,
   if h : 13 < r then A.a13 ^^^ f ⟨13, h⟩ else A.a13,
   if h : 14 < r then A.a14 ^^^ f ⟨14, h⟩ else A.a14,
   if h : 15 < r then A.a15 ^^^ f ⟨15, h⟩ else A.a15,
   if h : 16 < r then A.a16 ^^^ f ⟨16, h⟩ else A.a16,
   if h : 17 < r then A.a17 ^^^ f ⟨17, h⟩ else A.a17,
   if h : 18 < r then A.a18 ^^^ f ⟨18, h⟩ else A.a18,
   if h : 19 < r then A.a19 ^^^ f ⟨19, h⟩ else A.a19,
   if h : 20 < r then A.a20 ^^^ f ⟨20, h⟩ else A.a20,
   if h : 21 < r then A.a21 ^^^ f ⟨21, h⟩ else A.a21,
   if h : 22 < r then A.a22 ^^^ f ⟨22, h⟩ else A.a22,
   if h : 23 < r then A.a23 ^^^ f ⟨23, h⟩ else A.a23,
   if h : 24 < r then A.a24 ^^^ f ⟨24, h⟩ else A.a24⟩

/-- The `r` lanes of `b` from byte `off` on, XORed into the first `r` lanes. One bounds check
covers them all when they lie within `b`. -/
@[inline] def xorBlock (r : ℕ) (b : ByteArray) (off : ℕ) (A : State) : State :=
  if h : off + 8 * r ≤ b.size ∧ b.size < 4294967296 then
    let o := USize.ofNat off
    A.xorLanes r fun i => laneU b (o + USize.ofNat (8 * i)) (by
      have hs := USize.le_size
      have hi := i.isLt
      rw [USize.toNat_add, USize.toNat_ofNat_of_lt' (by omega), USize.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega) hs)]
      omega)
  else A.xorLanes r fun i => laneAt b (off + 8 * i)

/-- `count` whole blocks of `b`, the first at byte `off`, absorbed in order. -/
@[specialize r] def absorbBlocks (r : ℕ) (b : ByteArray) : (off count : ℕ) → State → State
  | _, 0, A => A
  | off, count + 1, A =>
    absorbBlocks r b (off + 8 * r) count (A.xorBlock r b off).keccakF

/-- Byte `j` of the final block, which starts at byte `base` of `b` and has `8 * r` bytes: the
bytes of `b` while there are any, then `pad`, then zeros, with `0x80` ORed into the last byte. -/
def padByte (r : ℕ) (pad : UInt8) (b : ByteArray) (base j : ℕ) : UInt8 :=
  let v := if base + j = b.size then pad else byteAt b (base + j)
  if j + 1 = 8 * r then v ||| 0x80 else v

/-- Lane `i` of the final block, read a byte at a time. -/
def padLaneBytes (r : ℕ) (pad : UInt8) (b : ByteArray) (base i : ℕ) : UInt64 :=
  laneOf (padByte r pad b base) (8 * i)

/-- Lane `i` of the final block. Only the lane in which `b` ends is read a byte at a time. -/
@[inline] def padLane (r : ℕ) (pad : UInt8) (b : ByteArray) (base : ℕ) (i : Fin r) : UInt64 :=
  let o := base + 8 * i
  if b.size < o then if i + 1 = r then 0x8000000000000000 else 0
  else if o + 8 ≤ b.size then laneAt b o
  else padLaneBytes r pad b base i

/-- `b` padded with `pad`, and absorbed at a rate of `r` lanes. -/
@[inline] def absorb (r : ℕ) (pad : UInt8) (b : ByteArray) : State :=
  let count := b.size / (8 * r)
  let base := count * (8 * r)
  ((absorbBlocks r b 0 count zero).xorLanes r (padLane r pad b base)).keccakF

/-! ## Squeezing -/

/-- Lane `i`, or `0` when `25 ≤ i`. -/
def lane (A : State) : ℕ → UInt64
  | 0 => A.a0 | 1 => A.a1 | 2 => A.a2 | 3 => A.a3 | 4 => A.a4
  | 5 => A.a5 | 6 => A.a6 | 7 => A.a7 | 8 => A.a8 | 9 => A.a9
  | 10 => A.a10 | 11 => A.a11 | 12 => A.a12 | 13 => A.a13 | 14 => A.a14
  | 15 => A.a15 | 16 => A.a16 | 17 => A.a17 | 18 => A.a18 | 19 => A.a19
  | 20 => A.a20 | 21 => A.a21 | 22 => A.a22 | 23 => A.a23 | 24 => A.a24
  | _ => 0

/-- The low `n` bytes of `x` written to `out` from byte `o` on, least significant first. -/
def putBytes : (n o : ℕ) → (x : UInt64) → (out : ByteArray) → ByteArray
  | 0, _, _, out => out
  | n + 1, o, x, out =>
    if h : o < out.size then putBytes n (o + 1) (x >>> 8) (out.set o x.toUInt8 h) else out

private theorem size_uset (b : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < b.size) :
    (b.uset i v h).size = b.size :=
  Array.size_uset ..

/-- The 8 bytes of `x` written to `out` from byte `i` on, least significant first. -/
@[inline] def putLane (i : USize) (x : UInt64) (out : ByteArray)
    (h : i.toNat + 8 ≤ out.size ∧ out.size < 4294967296) : ByteArray :=
  have hi {k : USize} (hk : k.toNat < 8) : (i + k).toNat < out.size := by
    rw [toNat_add_of_lt h hk]; omega
  (((((((out.uset i x.toUInt8 (by omega)).uset
    (i + 1) (x >>> 8).toUInt8 (by simpa only [size_uset] using hi (by simp))).uset
    (i + 2) (x >>> 16).toUInt8 (by simpa only [size_uset] using hi (by simp))).uset
    (i + 3) (x >>> 24).toUInt8 (by simpa only [size_uset] using hi (by simp))).uset
    (i + 4) (x >>> 32).toUInt8 (by simpa only [size_uset] using hi (by simp))).uset
    (i + 5) (x >>> 40).toUInt8 (by simpa only [size_uset] using hi (by simp))).uset
    (i + 6) (x >>> 48).toUInt8 (by simpa only [size_uset] using hi (by simp))).uset
    (i + 7) (x >>> 56).toUInt8 (by simpa only [size_uset] using hi (by simp))

/-- Lanes `i, …, i + n - 1` written to their places in `out`. -/
def putLanes (A : State) : (n i : ℕ) → (out : ByteArray) → ByteArray
  | 0, _, out => out
  | n + 1, i, out =>
    if h : 8 * i + 8 ≤ out.size ∧ out.size < 4294967296 then
      putLanes A n (i + 1) (putLane (USize.ofNat (8 * i)) (A.lane i) out (by
        rwa [USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by omega) USize.le_size)]))
    else out

/-- 200 zero bytes, copied to make each output buffer. -/
def zeros : ByteArray := ⟨Array.replicate 200 0⟩

/-- The first `n ≤ 200` bytes of the state. -/
def bytes (A : State) (n : ℕ) : ByteArray :=
  putBytes (n % 8) (8 * (n / 8)) (A.lane (n / 8)) (A.putLanes (n / 8) 0 (zeros.extract 0 n))

/-- `count` whole blocks of `r` lanes and then `rest` bytes, appended to `out`. The state is
permuted between blocks, and not after the last byte. -/
def squeezeBlocks (r rest : ℕ) : (count : ℕ) → State → (out : ByteArray) → ByteArray
  | 0, A, out => out ++ A.bytes rest
  | count + 1, A, out =>
    let out := out ++ A.bytes (8 * r)
    if count = 0 ∧ rest = 0 then out else squeezeBlocks r rest count A.keccakF out

/-- The sponge with a rate of `r` lanes and first padding byte `pad`: `outLen` bytes of output for
the input `b`. -/
@[inline] def sponge (r : ℕ) (pad : UInt8) (b : ByteArray) (outLen : ℕ) : ByteArray :=
  let A := absorb r pad b
  if outLen < 8 * r then A.bytes outLen
  else squeezeBlocks r (outLen % (8 * r)) (outLen / (8 * r)) A (ByteArray.emptyWithCapacity outLen)

end State

/-! ## The hash functions -/

/-- EVM `keccak256` on named lanes. -/
def keccak256Lanes (input : ByteArray) : ByteArray := State.sponge 17 0x01 input 32

/-- FIPS 202 `SHA3-256` on named lanes. -/
def sha3Digest256Lanes (input : ByteArray) : ByteArray := State.sponge 17 0x06 input 32

/-- FIPS 202 `SHA3-224` on named lanes. -/
def sha3Digest224Lanes (input : ByteArray) : ByteArray := State.sponge 18 0x06 input 28

/-- FIPS 202 `SHA3-384` on named lanes. -/
def sha3Digest384Lanes (input : ByteArray) : ByteArray := State.sponge 13 0x06 input 48

/-- FIPS 202 `SHA3-512` on named lanes. -/
def sha3Digest512Lanes (input : ByteArray) : ByteArray := State.sponge 9 0x06 input 64

/-- FIPS 202 SHAKE128 with a whole-byte output length, on named lanes. -/
def shake128Lanes (input : ByteArray) (outLen : ℕ) : ByteArray := State.sponge 21 0x1f input outLen

/-- FIPS 202 SHAKE256 with a whole-byte output length, on named lanes. -/
def shake256Lanes (input : ByteArray) (outLen : ℕ) : ByteArray := State.sponge 17 0x1f input outLen

end VCVio.Algorithms.Keccak
