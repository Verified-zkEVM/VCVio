/-
Copyright (c) 2026 Vitalik Buterin, Nicolas Consigny, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vitalik Buterin, Nicolas Consigny, Alexander Hicks
-/

module

public import VCVio.Algorithms.Keccak.Lanes
import all VCVio.Algorithms.Keccak.Lanes

/-!
# Pure-Lean Keccak-f[1600], SHAKE, Keccak-256, and SHA-3

An executable, FFI-free Keccak-f[1600] permutation (FIPS 202) and distinct sponge domains for
FIPS SHAKE (`0x1f`), FIPS SHA-3 (`0x06`), and the EVM's original Keccak (`0x01`) domains.
SHAKE128 and SHAKE256 support arbitrary whole-byte output lengths by permuting between squeeze
blocks. `keccak256` remains the hash used by the separate C13 SLH-DSA variant.

`f1600` is stated on an array of lanes. The `@[csimp]` lemma `f1600_eq_f1600Lanes` proves it
equal to `f1600Lanes` (`VCVio.Algorithms.Keccak.Lanes`), so the compiler rewrites each call of
`f1600` in a later definition, including the sponge functions below, into a call of `f1600Lanes`,
which runs the permutation on 25 unboxed lanes.

## References

- FIPS 202 (Keccak / SHA-3); Ethereum `KECCAK256` (original `0x01` padding)
-/

public section


namespace VCVio.Algorithms.Keccak

/-- ρ rotation offsets (lanes ordered `x + 5*y`). -/
@[expose] def rhoLUT : Array ℕ :=
  #[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39,
    41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- π permutation: `(x,y) ↦ (y, 2x+3y mod 5)`, precomputed as `oldIdx ↦ newIdx`. -/
@[expose] def piLUT : Array ℕ :=
  (((List.range 5).map fun y => (List.range 5).map fun x =>
    let nx := y; let ny := (2 * x + 3 * y) % 5; nx + 5 * ny).flatten).toArray

/-- Left-rotate a 64-bit word by `n` bits. -/
@[expose] def rotl64 (x : UInt64) (n : ℕ) : UInt64 :=
  (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)

/-- One Keccak-f[1600] round (θ, ρ, π, χ, ι). -/
@[expose] def round (state : Array UInt64) (rc : UInt64) : Array UInt64 :=
  let C : Array UInt64 := (List.range 5).toArray.map fun x =>
    state[x]! ^^^ state[x + 5]! ^^^ state[x + 10]! ^^^ state[x + 15]! ^^^ state[x + 20]!
  let D : Array UInt64 := (List.range 5).toArray.map fun x =>
    C[(x + 4) % 5]! ^^^ rotl64 C[(x + 1) % 5]! 1
  let s1 : Array UInt64 := (List.range 25).toArray.map fun i => state[i]! ^^^ D[i % 5]!
  let B : Array UInt64 := (List.range 25).foldl
    (fun B' i => B'.set! piLUT[i]! (rotl64 s1[i]! rhoLUT[i]!)) (Array.replicate 25 0)
  let s2 : Array UInt64 := (List.range 25).toArray.map fun i =>
    let x := i % 5; let y := i / 5
    B[i]! ^^^ (~~~B[(x + 1) % 5 + 5 * y]! &&& B[(x + 2) % 5 + 5 * y]!)
  s2.set! 0 (s2[0]! ^^^ rc)

/-- The full 24-round Keccak-f[1600] permutation. -/
@[expose] def f1600 (state : Array UInt64) : Array UInt64 :=
  (List.range 24).foldl (fun s r => round s roundConstants[r]!) state

/-! ## The compiled permutation

`round` and `f1600` read and build arrays of boxed lanes. `State.round` and `State.keccakF`
(`VCVio.Algorithms.Keccak.Lanes`) compute the same functions on 25 unboxed lanes. The `@[csimp]`
lemma `f1600_eq_f1600Lanes` rewrites the calls of `f1600` in every definition compiled after it
into calls of `f1600Lanes`. The compiled code of `f1600` itself still runs the array rounds.
-/

private theorem map_range5 (g : ℕ → UInt64) :
    (List.range 5).toArray.map g = #[g 0, g 1, g 2, g 3, g 4] := by
  simp [List.map_toArray, List.range_succ]

private theorem map_range25 (g : ℕ → UInt64) :
    (List.range 25).toArray.map g = #[g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9, g 10,
      g 11, g 12, g 13, g 14, g 15, g 16, g 17, g 18, g 19, g 20, g 21, g 22, g 23, g 24] := by
  simp [List.map_toArray, List.range_succ]

private theorem piLUT_eq : piLUT = #[0, 10, 20, 5, 15, 16, 1, 11, 21, 6, 7, 17, 2, 12, 22, 23, 8,
    18, 3, 13, 14, 24, 9, 19, 4] := by
  decide

private theorem range25_eq : List.range 25 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 20, 21, 22, 23, 24] := by
  decide

private theorem replicate25_eq : Array.replicate 25 (0 : UInt64) = #[0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  simp [Array.replicate, List.replicate]

/-- The ρ-π writes of `round` place lane `i` at index `piLUT[i]!`. -/
private theorem foldl_set_piLUT (g : ℕ → UInt64) :
    (List.range 25).foldl (fun B i => B.set! piLUT[i]! (g i)) (Array.replicate 25 0) =
      #[g 0, g 6, g 12, g 18, g 24, g 3, g 9, g 10, g 16, g 22, g 1, g 7, g 13, g 19, g 20,
        g 4, g 5, g 11, g 17, g 23, g 2, g 8, g 14, g 15, g 21] := by
  simp only [range25_eq, piLUT_eq, replicate25_eq, List.foldl_cons, List.foldl_nil]
  simp

private theorem default_uint64 : (default : UInt64) = 0 := rfl

/-- A round on an array is `State.round` on the lanes that `State.ofArray` reads from it. Entries
past index 24 are ignored and missing entries read as `0`. -/
theorem round_eq_toArray_round (s : Array UInt64) (rc : UInt64) :
    round s rc = (State.round rc (State.ofArray s)).toArray := by
  simp only [round, map_range5, map_range25, foldl_set_piLUT]
  simp [rhoLUT, rotl64, State.toArray, State.round, State.iota, State.chi, State.pi, State.rho,
    State.theta, State.ofArray, State.rotl, Array.getElem!_eq_getD, default_uint64]

private theorem ofArray_toArray (A : State) : State.ofArray A.toArray = A := by
  cases A
  simp [State.ofArray, State.toArray]

private theorem foldl_round_round (l : List ℕ) (s : Array UInt64) (rc : UInt64) :
    l.foldl (fun s r => round s roundConstants[r]!) (round s rc) =
      (l.foldl (fun A r => State.round roundConstants[r]! A)
        (State.round rc (State.ofArray s))).toArray := by
  induction l generalizing s rc with
  | nil => exact round_eq_toArray_round s rc
  | cons r l ih =>
    simp only [List.foldl_cons, ih, round_eq_toArray_round s rc, ofArray_toArray]

/-- `f1600` is `State.keccakF` on the lanes that `State.ofArray` reads, for an array of any
size. -/
theorem f1600_eq_toArray_keccakF (s : Array UInt64) :
    f1600 s = (State.ofArray s).keccakF.toArray := by
  have range24 : List.range 24 = 0 :: List.range' 1 23 := by decide
  rw [f1600, range24, List.foldl_cons, foldl_round_round]
  simp [State.keccakF, State.rounds8, List.range'_succ]

/-- Calls of `f1600` compile as calls of `f1600Lanes`, which keeps the lanes unboxed. At run time
a missing lane then reads as `0` without the bounds diagnostic of `state[i]!`; the returned array
is the same. -/
@[csimp] theorem f1600_eq_f1600Lanes : @f1600 = @f1600Lanes := by
  funext s
  exact f1600_eq_toArray_keccakF s

/-- Sponge absorb with the given `rate` (bytes) and domain-separation pad byte. -/
@[expose] def absorb (input : ByteArray) (rate : ℕ) (padByte : UInt8) : Array UInt64 := Id.run do
  let padTotal := rate - input.size % rate
  let padBytes : List UInt8 :=
    if padTotal = 1 then [padByte ||| 0x80]
    else padByte :: (List.replicate (padTotal - 2) 0 ++ [0x80])
  let padded := input ++ ByteArray.mk padBytes.toArray
  let mut s : Array UInt64 := Array.replicate 25 0
  for b in [0:padded.size / rate] do
    for i in [0:rate] do
      let bv : UInt64 := (padded[b * rate + i]!).toNat.toUInt64
      s := s.set! (i / 8) (s[i / 8]! ^^^ (bv <<< ((i % 8) * 8).toUInt64))
    s := f1600 s
  return s

/-- Squeeze the first `outLen` bytes from one state block. Callers keep `outLen ≤ rate`. -/
@[expose] def squeeze (s : Array UInt64) (outLen : ℕ) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin outLen =>
    ((s[i.val / 8]! >>> ((i.val % 8) * 8).toUInt64) &&& 0xFF).toUInt8)

@[simp] theorem squeeze_size (s : Array UInt64) (outLen : ℕ) :
    (squeeze s outLen).size = outLen := by
  change (Array.ofFn fun i : Fin outLen =>
    ((s[i.val / 8]! >>> ((i.val % 8) * 8).toUInt64) &&& 0xFF).toUInt8).size = outLen
  exact Array.size_ofFn

/-- Emit `blocks` complete XOF blocks and return the state for the following block. -/
@[expose] def squeezeFullBlocks (initial : Array UInt64) (rate : ℕ) :
    ℕ → Array UInt64 × ByteArray
  | 0 => (initial, ByteArray.empty)
  | blocks + 1 =>
      let prior := squeezeFullBlocks initial rate blocks
      (f1600 prior.1, prior.2 ++ squeeze prior.1 rate)

@[simp] theorem squeezeFullBlocks_size (initial : Array UInt64) (rate blocks : ℕ) :
    (squeezeFullBlocks initial rate blocks).2.size = blocks * rate := by
  induction blocks with
  | zero => simp [squeezeFullBlocks]
  | succ blocks ih => simp [squeezeFullBlocks, ih, Nat.succ_mul]

/-- Multi-block XOF squeeze. Complete rate blocks are followed by the exact residual prefix.
A zero rate is outside the sponge domain and returns the empty byte array. -/
@[expose] def squeezeXof (initial : Array UInt64) (rate outLen : ℕ) : ByteArray :=
  if rate = 0 then
    ByteArray.empty
  else
    let full := squeezeFullBlocks initial rate (outLen / rate)
    full.2 ++ squeeze full.1 (outLen % rate)

@[simp] theorem squeezeXof_size (initial : Array UInt64) (rate outLen : ℕ)
    (hrate : 0 < rate) :
    (squeezeXof initial rate outLen).size = outLen := by
  simp only [squeezeXof, ite_eq_right (Nat.ne_of_gt hrate), ByteArray.size_append,
    squeezeFullBlocks_size, squeeze_size]
  simpa [Nat.mul_comm] using Nat.div_add_mod outLen rate

/-- EVM `keccak256` (rate 136, pad `0x01`), 32-byte digest. -/
@[expose] def keccak256 (input : ByteArray) : ByteArray := squeeze (absorb input 136 0x01) 32

/-- FIPS 202 `SHA3-256` (rate 136, pad `0x06`), 32-byte digest. -/
@[expose] def sha3Digest256 (input : ByteArray) : ByteArray := squeeze (absorb input 136 0x06) 32

/-- FIPS 202 `SHA3-224` (rate 144, pad `0x06`), 28-byte digest. -/
@[expose] def sha3Digest224 (input : ByteArray) : ByteArray := squeeze (absorb input 144 0x06) 28

/-- FIPS 202 `SHA3-384` (rate 104, pad `0x06`), 48-byte digest. -/
@[expose] def sha3Digest384 (input : ByteArray) : ByteArray := squeeze (absorb input 104 0x06) 48

/-- FIPS 202 `SHA3-512` (rate 72, pad `0x06`), 64-byte digest. -/
@[expose] def sha3Digest512 (input : ByteArray) : ByteArray := squeeze (absorb input 72 0x06) 64

/-- FIPS 202 SHAKE128 with a whole-byte output length. -/
@[expose] def shake128 (input : ByteArray) (outLen : ℕ) : ByteArray :=
  squeezeXof (absorb input 168 0x1f) 168 outLen

/-- FIPS 202 SHAKE256 with a whole-byte output length. The `0x1f` delimited suffix is distinct
from both SHA3's `0x06` and Ethereum Keccak's `0x01`. -/
@[expose] def shake256 (input : ByteArray) (outLen : ℕ) : ByteArray :=
  squeezeXof (absorb input 136 0x1f) 136 outLen

@[simp] theorem shake128_size (input : ByteArray) (outLen : ℕ) :
    (shake128 input outLen).size = outLen := by
  simp [shake128]

@[simp] theorem shake256_size (input : ByteArray) (outLen : ℕ) :
    (shake256 input outLen).size = outLen := by
  simp [shake256]

@[simp] theorem sha3Digest224_size (input : ByteArray) : (sha3Digest224 input).size = 28 := by
  simp [sha3Digest224]

@[simp] theorem sha3Digest256_size (input : ByteArray) : (sha3Digest256 input).size = 32 := by
  simp [sha3Digest256]

@[simp] theorem sha3Digest384_size (input : ByteArray) : (sha3Digest384 input).size = 48 := by
  simp [sha3Digest384]

@[simp] theorem sha3Digest512_size (input : ByteArray) : (sha3Digest512 input).size = 64 := by
  simp [sha3Digest512]

end VCVio.Algorithms.Keccak
