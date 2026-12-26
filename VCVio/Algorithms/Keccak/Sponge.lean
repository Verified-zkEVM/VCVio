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
one lane of 8 bytes at a time. The final block is padded as it is read, without a padded copy of
the input. The output is written one lane at a time into one buffer.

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

/-- The lane of the 8 bytes of `b` from byte `o` on. One bounds check covers them all when they
lie within `b`. -/
def laneAt (b : ByteArray) (o : ℕ) : UInt64 :=
  if h : o + 8 ≤ b.size then
    ofBytes b[o] b[o + 1] b[o + 2] b[o + 3] b[o + 4] b[o + 5] b[o + 6] b[o + 7]
  else laneOf (byteAt b) o

/-- Lanes `f 0, …, f (r - 1)` XORed into the first `r` lanes. -/
@[inline] def xorLanes (r : ℕ) (f : ℕ → UInt64) (A : State) : State :=
  ⟨if 0 < r then A.a0 ^^^ f 0 else A.a0, if 1 < r then A.a1 ^^^ f 1 else A.a1,
   if 2 < r then A.a2 ^^^ f 2 else A.a2, if 3 < r then A.a3 ^^^ f 3 else A.a3,
   if 4 < r then A.a4 ^^^ f 4 else A.a4, if 5 < r then A.a5 ^^^ f 5 else A.a5,
   if 6 < r then A.a6 ^^^ f 6 else A.a6, if 7 < r then A.a7 ^^^ f 7 else A.a7,
   if 8 < r then A.a8 ^^^ f 8 else A.a8, if 9 < r then A.a9 ^^^ f 9 else A.a9,
   if 10 < r then A.a10 ^^^ f 10 else A.a10, if 11 < r then A.a11 ^^^ f 11 else A.a11,
   if 12 < r then A.a12 ^^^ f 12 else A.a12, if 13 < r then A.a13 ^^^ f 13 else A.a13,
   if 14 < r then A.a14 ^^^ f 14 else A.a14, if 15 < r then A.a15 ^^^ f 15 else A.a15,
   if 16 < r then A.a16 ^^^ f 16 else A.a16, if 17 < r then A.a17 ^^^ f 17 else A.a17,
   if 18 < r then A.a18 ^^^ f 18 else A.a18, if 19 < r then A.a19 ^^^ f 19 else A.a19,
   if 20 < r then A.a20 ^^^ f 20 else A.a20, if 21 < r then A.a21 ^^^ f 21 else A.a21,
   if 22 < r then A.a22 ^^^ f 22 else A.a22, if 23 < r then A.a23 ^^^ f 23 else A.a23,
   if 24 < r then A.a24 ^^^ f 24 else A.a24⟩

/-- `count` whole blocks of `b`, the first at byte `off`, absorbed in order. -/
def absorbBlocks (r : ℕ) (b : ByteArray) : (off count : ℕ) → State → State
  | _, 0, A => A
  | off, count + 1, A =>
    absorbBlocks r b (off + 8 * r) count (A.xorLanes r fun i => laneAt b (off + 8 * i)).keccakF

/-- Byte `j` of the final block, which starts at byte `base` of `b` and has `8 * r` bytes: the
bytes of `b` while there are any, then `pad`, then zeros, with `0x80` ORed into the last byte. -/
def padByte (r : ℕ) (pad : UInt8) (b : ByteArray) (base j : ℕ) : UInt8 :=
  let v := if base + j = b.size then pad else byteAt b (base + j)
  if j + 1 = 8 * r then v ||| 0x80 else v

/-- Lane `i` of the final block, read a byte at a time. -/
def padLaneBytes (r : ℕ) (pad : UInt8) (b : ByteArray) (base i : ℕ) : UInt64 :=
  laneOf (padByte r pad b base) (8 * i)

/-- Lane `i` of the final block. Only the lane in which `b` ends is read a byte at a time. -/
@[inline] def padLane (r : ℕ) (pad : UInt8) (b : ByteArray) (base i : ℕ) : UInt64 :=
  let o := base + 8 * i
  if b.size < o then if i + 1 = r then 0x8000000000000000 else 0
  else if o + 8 ≤ b.size then laneAt b o
  else padLaneBytes r pad b base i

/-- `b` padded with `pad`, and absorbed at a rate of `r` lanes. -/
def absorb (r : ℕ) (pad : UInt8) (b : ByteArray) : State :=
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

/-- The low `n` bytes of `x` appended to `out`, least significant first. -/
def pushBytes : (n : ℕ) → (x : UInt64) → (out : ByteArray) → ByteArray
  | 0, _, out => out
  | n + 1, x, out => pushBytes n (x >>> 8) (out.push x.toUInt8)

/-- The 8 bytes of `x` appended to `out`, least significant first. -/
@[inline] def pushLane (x : UInt64) (out : ByteArray) : ByteArray :=
  (((((((out.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push
    (x >>> 24).toUInt8).push (x >>> 32).toUInt8).push (x >>> 40).toUInt8).push
    (x >>> 48).toUInt8).push (x >>> 56).toUInt8

/-- The first `n` bytes of the lanes from `i` on, appended to `out`. -/
def squeezeFrom (A : State) (i n : ℕ) (out : ByteArray) : ByteArray :=
  if 8 ≤ n then squeezeFrom A (i + 1) (n - 8) (pushLane (A.lane i) out)
  else pushBytes n (A.lane i) out

/-- `count` whole blocks of `r` lanes and then `rest` bytes, appended to `out`. The state is
permuted between blocks, and not after the last byte. -/
def squeezeBlocks (r rest : ℕ) : (count : ℕ) → State → (out : ByteArray) → ByteArray
  | 0, A, out => squeezeFrom A 0 rest out
  | count + 1, A, out =>
    let out := squeezeFrom A 0 (8 * r) out
    if count = 0 ∧ rest = 0 then out else squeezeBlocks r rest count A.keccakF out

/-- The sponge with a rate of `r` lanes and first padding byte `pad`: `outLen` bytes of output for
the input `b`. -/
def sponge (r : ℕ) (pad : UInt8) (b : ByteArray) (outLen : ℕ) : ByteArray :=
  squeezeBlocks r (outLen % (8 * r)) (outLen / (8 * r)) (absorb r pad b)
    (ByteArray.emptyWithCapacity outLen)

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
