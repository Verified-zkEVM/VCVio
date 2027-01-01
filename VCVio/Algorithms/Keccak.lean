/-
Copyright (c) 2026 Vitalik Buterin, Nicolas Consigny, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vitalik Buterin, Nicolas Consigny, Alexander Hicks
-/

module

public import VCVio.Algorithms.Keccak.Sponge
import all VCVio.Algorithms.Keccak.Lanes
import all VCVio.Algorithms.Keccak.Sponge
import all VCVio.Algorithms.Keccak.SpongeLemmas
import Mathlib.Tactic.IntervalCases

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

`absorb` and `squeeze` are stated a byte at a time on the same arrays. `State.sponge`
(`VCVio.Algorithms.Keccak.Sponge`) is the whole sponge on unboxed lanes. The lemmas
`squeeze_absorb_eq_sponge` and `squeezeXof_absorb_eq_sponge` prove it equal to them at every rate
of 1 to 25 whole lanes. One `@[csimp]` lemma for each hash function, such as
`keccak256_eq_keccak256Lanes`, then rewrites its calls in later definitions.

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

/-! ## The compiled sponge

`absorb` and `squeeze` work a byte at a time on arrays of boxed lanes. `State.sponge`
(`VCVio.Algorithms.Keccak.Sponge`) computes the same bytes on 25 unboxed lanes, for a rate of `r`
whole lanes. The `@[csimp]` lemmas below rewrite the calls of the hash functions in every
definition compiled after them into calls of `State.sponge`. The compiled code of the hash
functions themselves, and of `absorb` and `squeeze`, still works a byte at a time.

The proof has two halves. Both sponges absorb the blocks of the padded input, so they reach the
same state. Both then squeeze the same bytes from it. -/

/-! ### Absorbing -/

/-- The padded input of `absorb`. -/
private def padded (input : ByteArray) (rate : ℕ) (pad : UInt8) : ByteArray :=
  let padTotal := rate - input.size % rate
  input ++ ByteArray.mk (if padTotal = 1 then [pad ||| 0x80]
    else pad :: (List.replicate (padTotal - 2) 0 ++ [0x80])).toArray

/-- The inner loop of `absorb`: `n` bytes of `b` from byte `off` on, XORed into the lanes `s`. -/
private def xorBytes (b : ByteArray) (off n : ℕ) (s : Array UInt64) : Array UInt64 :=
  (List.range n).foldl (init := s) fun s i =>
    s.set! (i / 8) (s[i / 8]! ^^^ (b[off + i]!.toNat.toUInt64 <<< ((i % 8) * 8).toUInt64))

/-- The two loops of `absorb`, written as folds. -/
private theorem absorb_eq_foldl (input : ByteArray) (rate : ℕ) (pad : UInt8) :
    absorb input rate pad =
      let P := padded input rate pad
      (List.range (P.size / rate)).foldl (fun s k => f1600 (xorBytes P (k * rate) rate s))
        State.zero.toArray := by
  simp only [absorb, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind,
    List.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, ← List.range_eq_range', xorBytes]
  rfl

/-- XORing `8 * r` bytes is XORing `r` lanes. -/
private theorem xorBytes_eq_foldl (b : ByteArray) (off r : ℕ) (s : Array UInt64) :
    xorBytes b off (8 * r) s = (List.range r).foldl (init := s) fun s i =>
      s.set! i (s[i]! ^^^ State.laneOf (State.byteAt b) (off + 8 * i)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ, List.foldl_append, ← ih, xorBytes, Nat.mul_succ, List.range_add,
      List.foldl_append, ← xorBytes]
    generalize xorBytes b off (8 * r) s = t
    have hr (k : ℕ) (hk : k < 8) : (8 * r + k) / 8 = r ∧ (8 * r + k) % 8 = k := by omega
    by_cases h : r < t.size
    · simp [List.range_succ, State.getElem!_eq_byteAt, State.laneOf, State.ofBytes, hr, h,
        UInt64.xor_assoc, Nat.add_assoc]
    · simp [List.range_succ, hr, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt h)]

/-- On the lanes of a state, XORing the bytes of a block is `State.xorBlock`. -/
private theorem xorBytes_eq_xorBlock (b : ByteArray) (off : ℕ) {r : ℕ} (hr : r ≤ 25)
    (A : State) : xorBytes b off (8 * r) A.toArray = (A.xorBlock r b off).toArray := by
  rw [xorBytes_eq_foldl, State.xorBlock_eq_xorLanes]
  interval_cases r <;> simp [List.range_succ, State.toArray, State.xorLanes]

/-- `absorb` absorbs the blocks of the padded input. -/
private theorem absorb_eq_absorbBlocks (input : ByteArray) (pad : UInt8) {r : ℕ} (hr : r ≤ 25) :
    absorb input (8 * r) pad =
      let P := padded input (8 * r) pad
      (State.absorbBlocks r P 0 (P.size / (8 * r)) State.zero).toArray := by
  rw [absorb_eq_foldl]
  generalize padded input (8 * r) pad = P
  simp only
  induction P.size / (8 * r) with
  | zero => rfl
  | succ count ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      xorBytes_eq_xorBlock _ _ hr, f1600_eq_toArray_keccakF, ofArray_toArray,
      State.absorbBlocks_succ, Nat.zero_add]

/-- The padded input has one block more than the whole blocks of the input. -/
private theorem size_padded_div (input : ByteArray) (pad : UInt8) {rate : ℕ} (h : 0 < rate) :
    (padded input rate pad).size / rate = input.size / rate + 1 := by
  have := Nat.mod_lt input.size h
  have := Nat.div_add_mod' input.size rate
  have hsize (l : List UInt8) : (ByteArray.mk l.toArray).size = l.length := rfl
  exact Nat.div_eq_of_eq_mul_left h (by grind [padded])

/-- The final block of the padded input has the lanes `State.padLane`. -/
private theorem xorBlock_padded (input : ByteArray) (pad : UInt8) {r : ℕ} (h : 0 < r)
    (A : State) :
    let base := input.size / (8 * r) * (8 * r)
    A.xorBlock r (padded input (8 * r) pad) base =
      A.xorLanes r (State.padLane r pad input base) := by
  have := Nat.div_add_mod' input.size (8 * r)
  have := Nat.mod_lt input.size (show 0 < 8 * r by omega)
  intro base
  rw [State.xorBlock_eq_xorLanes]
  congr with i
  rw [State.padLane_eq_laneOf input pad i (by omega)]
  refine State.laneOf_congr fun j hj => ?_
  simp only [padded, State.byteAt_append, State.padByte]
  grind [State.byteAt]

/-- `State.absorb` absorbs the blocks of the padded input. -/
private theorem State.absorb_eq_absorbBlocks (input : ByteArray) (pad : UInt8) {r : ℕ}
    (h : 0 < r) :
    State.absorb r pad input =
      let P := padded input (8 * r) pad
      absorbBlocks r P 0 (P.size / (8 * r)) zero := by
  have := Nat.div_mul_le_self input.size (8 * r)
  simp only
  rw [size_padded_div input pad (by omega), absorbBlocks_succ, Nat.zero_add,
    xorBlock_padded input pad h, absorbBlocks_congr (b' := input)]
  · rfl
  · intro i hi
    rw [padded, byteAt_append, ite_eq_left (by omega)]

/-- The two sponges absorb an input into the same state. -/
private theorem absorb_eq_toArray_absorb (input : ByteArray) (pad : UInt8) {r : ℕ} (h : 0 < r)
    (hr : r ≤ 25) : absorb input (8 * r) pad = (State.absorb r pad input).toArray := by
  rw [absorb_eq_absorbBlocks input pad hr, State.absorb_eq_absorbBlocks input pad h]

/-! ### Squeezing -/

/-- `squeeze` returns `State.bytes`, up to the 200 bytes of a state. -/
private theorem squeeze_toArray (A : State) {n : ℕ} (hn : n ≤ 200) :
    squeeze A.toArray n = A.bytes n := by
  have hlane (i : ℕ) (hi : i < 25) : A.toArray[i]! = A.lane i := by interval_cases i <;> rfl
  have hbyte (x : UInt64) (j : ℕ) (hj : j < 8) :
      ((x >>> (j * 8).toUInt64) &&& 0xFF).toUInt8 = State.laneByte x j := by
    have h255 (y : UInt8) : y &&& 255 = y := UInt8.and_neg_one
    interval_cases j <;> simp [State.laneByte, State.shiftRight_shiftRight, h255]
  rw [State.bytes_eq_ofFn A hn, squeeze]
  congr with k
  rw [hlane (k / 8) (by omega), hbyte _ _ (Nat.mod_lt _ (by decide)), State.byte]

/-- `n + 1` full blocks are one block, then `n` blocks from the permuted state. -/
private theorem squeezeFullBlocks_succ (s : Array UInt64) (rate n : ℕ) :
    squeezeFullBlocks s rate (n + 1) =
      ((squeezeFullBlocks (f1600 s) rate n).1,
        squeeze s rate ++ (squeezeFullBlocks (f1600 s) rate n).2) := by
  induction n with
  | zero => simp [squeezeFullBlocks]
  | succ n ih =>
    rw [squeezeFullBlocks, ih, squeezeFullBlocks]
    simp [ByteArray.append_assoc]

/-- Less than a block of output is one `squeeze`. -/
private theorem squeezeXof_of_lt (s : Array UInt64) {rate n : ℕ} (h : n < rate) :
    squeezeXof s rate n = squeeze s n := by
  simp [squeezeXof, squeezeFullBlocks, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h,
    show rate ≠ 0 by omega]

/-- `rate + n` bytes of output are one block, then `n` bytes from the permuted state. -/
private theorem squeezeXof_add (s : Array UInt64) {rate : ℕ} (h : 0 < rate) (n : ℕ) :
    squeezeXof s rate (rate + n) = squeeze s rate ++ squeezeXof (f1600 s) rate n := by
  simp [squeezeXof, Nat.add_div_left _ h, squeezeFullBlocks_succ, ByteArray.append_assoc,
    show rate ≠ 0 by omega]

/-- `State.squeezeBlocks` appends the output of `squeezeXof`. -/
private theorem squeezeBlocks_eq_squeezeXof {r rest : ℕ} (hr : r ≤ 25) (hrest : rest < 8 * r)
    (count : ℕ) (A : State) (out : ByteArray) :
    State.squeezeBlocks r rest count A out =
      out ++ squeezeXof A.toArray (8 * r) (count * (8 * r) + rest) := by
  induction count generalizing A out with
  | zero =>
    rw [State.squeezeBlocks, Nat.zero_mul, Nat.zero_add, squeezeXof_of_lt _ hrest,
      squeeze_toArray A (by omega)]
  | succ count ih =>
    rw [show (count + 1) * (8 * r) + rest = 8 * r + (count * (8 * r) + rest) by grind,
      squeezeXof_add _ (by omega), squeeze_toArray A (by omega), ← ByteArray.append_assoc,
      f1600_eq_toArray_keccakF, ofArray_toArray, ← ih, State.squeezeBlocks]
    have hempty : A.keccakF.bytes 0 = ByteArray.empty := (squeeze_toArray _ (by decide)).symm
    split <;> simp_all [State.squeezeBlocks]

/-! ### The whole sponge -/

/-- `State.sponge` at a rate of `r` lanes is `absorb` and then `squeezeXof` at a rate of `8 * r`
bytes. -/
theorem squeezeXof_absorb_eq_sponge (input : ByteArray) (pad : UInt8) {r : ℕ} (outLen : ℕ)
    (h0 : 0 < r) (hr : r ≤ 25) :
    squeezeXof (absorb input (8 * r) pad) (8 * r) outLen = State.sponge r pad input outLen := by
  simp only [absorb_eq_toArray_absorb input pad h0 hr, State.sponge]
  split
  · rw [squeezeXof_of_lt _ ‹_›, squeeze_toArray _ (by omega)]
  · rw [squeezeBlocks_eq_squeezeXof hr (Nat.mod_lt _ (by omega)), Nat.div_add_mod']
    exact ByteArray.empty_append.symm

/-- `State.sponge` at a rate of `r` lanes is `absorb` and then one `squeeze`, for an output shorter
than the rate. -/
theorem squeeze_absorb_eq_sponge (input : ByteArray) (pad : UInt8) {r outLen : ℕ}
    (hr : r ≤ 25) (h : outLen < 8 * r) :
    squeeze (absorb input (8 * r) pad) outLen = State.sponge r pad input outLen := by
  rw [← squeezeXof_absorb_eq_sponge input pad outLen (by omega) hr, squeezeXof_of_lt _ h]

/-- Calls of `keccak256` compile as calls of `keccak256Lanes`. -/
@[csimp] theorem keccak256_eq_keccak256Lanes : @keccak256 = @keccak256Lanes :=
  funext fun input => squeeze_absorb_eq_sponge input 0x01 (r := 17) (by decide) (by decide)

/-- Calls of `sha3Digest256` compile as calls of `sha3Digest256Lanes`. -/
@[csimp] theorem sha3Digest256_eq_sha3Digest256Lanes : @sha3Digest256 = @sha3Digest256Lanes :=
  funext fun input => squeeze_absorb_eq_sponge input 0x06 (r := 17) (by decide) (by decide)

/-- Calls of `sha3Digest224` compile as calls of `sha3Digest224Lanes`. -/
@[csimp] theorem sha3Digest224_eq_sha3Digest224Lanes : @sha3Digest224 = @sha3Digest224Lanes :=
  funext fun input => squeeze_absorb_eq_sponge input 0x06 (r := 18) (by decide) (by decide)

/-- Calls of `sha3Digest384` compile as calls of `sha3Digest384Lanes`. -/
@[csimp] theorem sha3Digest384_eq_sha3Digest384Lanes : @sha3Digest384 = @sha3Digest384Lanes :=
  funext fun input => squeeze_absorb_eq_sponge input 0x06 (r := 13) (by decide) (by decide)

/-- Calls of `sha3Digest512` compile as calls of `sha3Digest512Lanes`. -/
@[csimp] theorem sha3Digest512_eq_sha3Digest512Lanes : @sha3Digest512 = @sha3Digest512Lanes :=
  funext fun input => squeeze_absorb_eq_sponge input 0x06 (r := 9) (by decide) (by decide)

/-- Calls of `shake128` compile as calls of `shake128Lanes`. -/
@[csimp] theorem shake128_eq_shake128Lanes : @shake128 = @shake128Lanes :=
  funext fun input => funext fun outLen =>
    squeezeXof_absorb_eq_sponge input 0x1f (r := 21) outLen (by decide) (by decide)

/-- Calls of `shake256` compile as calls of `shake256Lanes`. -/
@[csimp] theorem shake256_eq_shake256Lanes : @shake256 = @shake256Lanes :=
  funext fun input => funext fun outLen =>
    squeezeXof_absorb_eq_sponge input 0x1f (r := 17) outLen (by decide) (by decide)

end VCVio.Algorithms.Keccak
