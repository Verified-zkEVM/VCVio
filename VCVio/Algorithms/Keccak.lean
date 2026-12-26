/-
Copyright (c) 2026 Vitalik Buterin, Nicolas Consigny, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vitalik Buterin, Nicolas Consigny, Alexander Hicks
-/

module

public import VCVio.Algorithms.Keccak.Sponge
import all VCVio.Algorithms.Keccak.Lanes
import all VCVio.Algorithms.Keccak.Sponge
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
of 1 to 25 whole lanes, and one `@[csimp]` lemma for each hash function, such as
`keccak256_eq_keccak256Lanes`, rewrites its calls in later definitions.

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
functions themselves, and of `absorb` and `squeeze`, still works a byte at a time. -/

/-- One step of the byte loop of `absorb`: byte `g i` XORed into lane `i / 8`. -/
private def xorByte (g : ℕ → UInt8) (s : Array UInt64) (i : ℕ) : Array UInt64 :=
  s.set! (i / 8) (s[i / 8]! ^^^ ((g i).toNat.toUInt64 <<< ((i % 8) * 8).toUInt64))

/-- Eight steps of the byte loop update one lane. -/
private theorem foldl_xorByte (g : ℕ → UInt8) (r : ℕ) (s : Array UInt64) :
    (List.range (8 * r)).foldl (xorByte g) s =
      (List.range r).foldl (fun s i => s.set! i (s[i]! ^^^ State.laneOf g (8 * i))) s := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ (n := r), List.foldl_append, ← ih, Nat.mul_succ, List.range_add,
      List.foldl_append]
    generalize (List.range (8 * r)).foldl (xorByte g) s = t
    have hr (k : ℕ) (hk : k < 8) : (8 * r + k) / 8 = r ∧ (8 * r + k) % 8 = k := by omega
    by_cases h : r < t.size
    · simp [List.range_succ, xorByte, State.laneOf, State.ofBytes, hr, h, UInt64.xor_assoc]
    · simp [List.range_succ, xorByte, hr, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt h)]

private theorem foldl_xorLanes (f : ℕ → UInt64) {r : ℕ} (hr : r ≤ 25) (A : State) :
    (List.range r).foldl (fun s i => s.set! i (s[i]! ^^^ f i)) A.toArray =
      (A.xorLanes r fun i => f i).toArray := by
  interval_cases r <;> simp [List.range_succ, State.toArray, State.xorLanes]

/-- One block of `absorb`, whose bytes are `g`, is a block of the lanes of those bytes. -/
private theorem absorb_block {g : ℕ → UInt8} {r : ℕ} {f : Fin r → UInt64} (hr : r ≤ 25)
    (hf : ∀ i : Fin r, State.laneOf g (8 * i) = f i) (A : State) :
    f1600 ((List.range (8 * r)).foldl (xorByte g) A.toArray) =
      (A.xorLanes r f).keccakF.toArray := by
  rw [foldl_xorByte, foldl_xorLanes (fun i => State.laneOf g (8 * i)) hr,
    f1600_eq_toArray_keccakF, ofArray_toArray, funext hf]

private theorem laneOf_congr {g h : ℕ → UInt8} {o o' : ℕ} (hgh : ∀ k < 8, g (o + k) = h (o' + k)) :
    State.laneOf g o = State.laneOf h o' := by
  simp only [State.laneOf, hgh 1 (by decide), hgh 2 (by decide), hgh 3 (by decide),
    hgh 4 (by decide), hgh 5 (by decide), hgh 6 (by decide), hgh 7 (by decide),
    show g o = h o' from hgh 0 (by decide)]

private theorem uget_add {b : ByteArray} {i k : USize}
    (h : i.toNat + 8 ≤ b.size ∧ b.size < 4294967296) (hk : k.toNat < 8)
    (h' : (i + k).toNat < b.size) : b.uget (i + k) h' = State.byteAt b (i.toNat + k.toNat) := by
  rw [← State.toNat_add_of_lt h hk, State.byteAt, dite_eq_left h']
  rfl

private theorem laneU_eq (b : ByteArray) (i : USize)
    (h : i.toNat + 8 ≤ b.size ∧ b.size < 4294967296) :
    State.laneU b i h = State.laneOf (State.byteAt b) i.toNat := by
  have h0 : b.uget i (by omega) = State.byteAt b i.toNat := by
    rw [State.byteAt, dite_eq_left]
    rfl
  simp only [State.laneU, State.laneOf, h0]
  rw [uget_add h (by simp), uget_add h (by simp), uget_add h (by simp), uget_add h (by simp),
    uget_add h (by simp), uget_add h (by simp), uget_add h (by simp)]
  simp

private theorem laneAt_eq (b : ByteArray) (o : ℕ) :
    State.laneAt b o = State.laneOf (State.byteAt b) o := by
  rw [State.laneAt]
  split
  · rw [laneU_eq, USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by omega) USize.le_size)]
  · rfl

private theorem xorBlock_eq (r : ℕ) (b : ByteArray) (off : ℕ) (A : State) :
    A.xorBlock r b off = A.xorLanes r fun i => State.laneAt b (off + 8 * i) := by
  rw [State.xorBlock]
  split
  · refine congrArg (A.xorLanes r) (funext fun i => ?_)
    have hs := USize.le_size
    have hi := i.isLt
    rw [laneU_eq, laneAt_eq, USize.toNat_add, USize.toNat_ofNat_of_lt' (by omega),
      USize.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega) hs)]
  · rfl

/-- `State.padLane` is the lane of the bytes `State.padByte`, when `b` ends in the block. -/
private theorem padLane_eq (b : ByteArray) (pad : UInt8) {r base : ℕ} (i : Fin r)
    (hb : b.size < base + 8 * r) :
    State.padLane r pad b base i = State.laneOf (State.padByte r pad b base) (8 * i) := by
  have hi := i.isLt
  simp only [State.padLane]
  split
  · have hz (k : ℕ) (hk : k < 8) : State.padByte r pad b base (8 * i + k) =
        if 8 * i + k + 1 = 8 * r then 0x80 else 0 := by
      simp only [State.padByte, State.byteAt]
      rw [ite_eq_right (show ¬base + (8 * i + k) = b.size by omega),
        dite_eq_right (show ¬base + (8 * i + k) < b.size by omega)]
      rfl
    have h0 := hz 0 (by decide)
    rw [Nat.add_zero] at h0
    simp only [State.laneOf, h0, hz 1 (by decide), hz 2 (by decide), hz 3 (by decide),
      hz 4 (by decide), hz 5 (by decide), hz 6 (by decide), hz 7 (by decide),
      show ¬8 * i + 1 = 8 * r by omega, show ¬8 * i + 1 + 1 = 8 * r by omega,
      show ¬8 * i + 2 + 1 = 8 * r by omega, show ¬8 * i + 3 + 1 = 8 * r by omega,
      show ¬8 * i + 4 + 1 = 8 * r by omega, show ¬8 * i + 5 + 1 = 8 * r by omega,
      show ¬8 * i + 6 + 1 = 8 * r by omega, ite_false]
    by_cases h : (i : ℕ) + 1 = r
    · rw [ite_eq_left h, ite_eq_left (show 8 * i + 7 + 1 = 8 * r by omega)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (show ¬8 * i + 7 + 1 = 8 * r by omega)]
      rfl
  · split
    · rw [laneAt_eq]
      refine laneOf_congr fun k hk => ?_
      simp only [State.padByte, ← Nat.add_assoc]
      rw [ite_eq_right (show ¬8 * i + k + 1 = 8 * r by omega),
        ite_eq_right (show ¬base + 8 * i + k = b.size by omega)]
    · rfl

/-- The padding that `absorb` appends to an input of `size` bytes. -/
private def padding (size rate : ℕ) (pad : UInt8) : List UInt8 :=
  if rate - size % rate = 1 then [pad ||| 0x80]
  else pad :: (List.replicate (rate - size % rate - 2) 0 ++ [0x80])

private theorem absorb_eq_foldl (input : ByteArray) (rate : ℕ) (pad : UInt8) :
    absorb input rate pad =
      let P := input ++ ByteArray.mk (padding input.size rate pad).toArray
      (List.range (P.size / rate)).foldl
        (fun s b => f1600 ((List.range rate).foldl (xorByte fun i => P[b * rate + i]!) s))
        (Array.replicate 25 0) := by
  simp only [absorb, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    pure_bind, List.forIn_pure_yield_eq_foldl, bind_pure, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, List.range_eq_range']
  rfl

private theorem getD_append_left {l l' : List UInt8} {i : ℕ} (h : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD, List.getElem?_append_left h]

private theorem getD_append_right {l l' : List UInt8} {i : ℕ} (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  simp [List.getD, List.getElem?_append_right h]

private theorem getElem!_append_mk (a : ByteArray) (l : List UInt8) (i : ℕ) :
    (a ++ ByteArray.mk l.toArray)[i]! =
      if i < a.size then State.byteAt a i else l.getD (i - a.size) 0 := by
  have hget (b : ByteArray) (i : ℕ) : b[i]! = b.data.toList.getD i 0 := by
    by_cases h : i < b.size
    · rw [getElem!_pos b i h]
      have h' : i < b.data.size := h
      simp [ByteArray.getElem_eq_getElem_data, List.getD, Array.getElem?_eq_getElem h']
    · rw [getElem!_neg b i h]
      simp [List.getD, Nat.le_of_not_lt h]
      rfl
  rw [hget, ByteArray.data_append, Array.toList_append]
  split
  · rename_i h
    rw [getD_append_left (by simpa using h), ← hget, State.byteAt, dite_eq_left h,
      getElem!_pos a i h]
  · rename_i h
    rw [getD_append_right (by simpa using h)]
    simp

private theorem length_padding (size : ℕ) {rate : ℕ} (hrate : 0 < rate) (pad : UInt8) :
    (padding size rate pad).length = rate - size % rate := by
  have := Nat.mod_lt size hrate
  unfold padding
  split <;> simp <;> omega

/-- Byte `j` of the final block of the padded input is `State.padByte`. -/
private theorem padded_last (input : ByteArray) (pad : UInt8) {r j : ℕ} (hj : j < 8 * r) :
    (input ++ ByteArray.mk (padding input.size (8 * r) pad).toArray)[
        input.size / (8 * r) * (8 * r) + j]! =
      State.padByte r pad input (input.size / (8 * r) * (8 * r)) j := by
  have hdiv := Nat.div_add_mod' input.size (8 * r)
  have hmod := Nat.mod_lt input.size (show 0 < 8 * r by omega)
  rw [getElem!_append_mk]
  generalize input.size / (8 * r) * (8 * r) = base at *
  simp only [State.padByte]
  split
  · rename_i h
    rw [ite_eq_right (show ¬base + j = input.size by omega),
      ite_eq_right (show ¬j + 1 = 8 * r by omega)]
  · rename_i h
    rw [show base + j - input.size = j - input.size % (8 * r) by omega]
    have hbyte : State.byteAt input (base + j) = 0 := by rw [State.byteAt, dite_eq_right h]
    rw [hbyte, padding]
    split
    · rw [ite_eq_left (show base + j = input.size by omega),
        ite_eq_left (show j + 1 = 8 * r by omega),
        show j - input.size % (8 * r) = 0 by omega]
      rfl
    · by_cases he : base + j = input.size
      · rw [ite_eq_left he, ite_eq_right (show ¬j + 1 = 8 * r by omega),
          show j - input.size % (8 * r) = 0 by omega]
        rfl
      · rw [ite_eq_right he, show j - input.size % (8 * r) =
          (j - input.size % (8 * r) - 1) + 1 by omega, List.getD_cons_succ]
        split
        · rw [getD_append_right (by simp; omega), List.length_replicate,
            show j - input.size % (8 * r) - 1 - (8 * r - input.size % (8 * r) - 2) = 0 by omega]
          rfl
        · rw [getD_append_left (by simp; omega)]
          simp [List.getD, List.getElem?_replicate_of_lt
            (show j - input.size % (8 * r) - 1 < 8 * r - input.size % (8 * r) - 2 by omega)]

private theorem absorb_blocks (input P : ByteArray) {r : ℕ} (hr : r ≤ 25) (m : ℕ) :
    ∀ (k : ℕ) (A : State), (∀ i < (k + m) * (8 * r), P[i]! = State.byteAt input i) →
      (List.range' k m).foldl
        (fun s b => f1600 ((List.range (8 * r)).foldl (xorByte fun i => P[b * (8 * r) + i]!) s))
        A.toArray = (State.absorbBlocks r input (k * (8 * r)) m A).toArray := by
  induction m with
  | zero => intro k A _; rfl
  | succ m ih =>
    intro k A hP
    rw [List.range'_succ, List.foldl_cons, absorb_block hr
      (f := fun i => State.laneAt input (k * (8 * r) + 8 * i)), ih (k + 1)]
    · rw [Nat.add_mul k 1, Nat.one_mul, State.absorbBlocks, xorBlock_eq]
    · intro i hi
      exact hP i (by rwa [Nat.add_right_comm, Nat.add_assoc] at hi)
    · intro i
      have hi := i.isLt
      rw [laneAt_eq]
      have hk : (k + 1) * (8 * r) ≤ (k + (m + 1)) * (8 * r) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hk
      exact laneOf_congr fun j hj => by rw [← Nat.add_assoc]; exact hP _ (by omega)

private theorem absorb_eq_toArray_absorb (input : ByteArray) (pad : UInt8) {r : ℕ} (h0 : 0 < r)
    (hr : r ≤ 25) : absorb input (8 * r) pad = (State.absorb r pad input).toArray := by
  have hR : 0 < 8 * r := by omega
  have hdiv := Nat.div_add_mod' input.size (8 * r)
  have hmod := Nat.mod_lt input.size hR
  have hsize : (input ++ ByteArray.mk (padding input.size (8 * r) pad).toArray).size / (8 * r) =
      input.size / (8 * r) + 1 := by
    have : (ByteArray.mk (padding input.size (8 * r) pad).toArray).size =
        8 * r - input.size % (8 * r) := length_padding _ hR _
    rw [ByteArray.size_append, this, show input.size + (8 * r - input.size % (8 * r)) =
      (input.size / (8 * r) + 1) * (8 * r) by
        rw [Nat.add_mul, Nat.one_mul]; omega, Nat.mul_div_cancel _ hR]
  rw [absorb_eq_foldl]
  simp only [hsize, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [show Array.replicate 25 0 = State.zero.toArray from rfl,
    List.range_eq_range' (n := input.size / (8 * r)),
    absorb_blocks input _ hr (input.size / (8 * r)) 0 State.zero fun i hi => ?_,
    absorb_block hr (f := State.padLane r pad input (input.size / (8 * r) * (8 * r)))
      fun i => ?_, Nat.zero_mul]
  · rfl
  · have hi := i.isLt
    rw [padLane_eq input pad i (by omega)]
    exact laneOf_congr fun j hj => padded_last input pad (by omega)
  · rw [Nat.zero_add] at hi
    rw [getElem!_append_mk, ite_eq_left (by omega)]

/-! ### Squeezing -/

private theorem toArray_getElem! (A : State) (i : ℕ) : A.toArray[i]! = A.lane i := by
  rcases Nat.lt_or_ge i 25 with h | h
  · interval_cases i <;> rfl
  · rw [getElem!_neg _ _ (by simpa [State.toArray] using h)]
    unfold State.lane
    split <;> first | omega | rfl

/-- Byte `k` of the lanes of `A`, as `squeeze` reads it. -/
private def laneByte (A : State) (k : ℕ) : UInt8 :=
  ((A.lane (k / 8) >>> ((k % 8) * 8).toUInt64) &&& 0xFF).toUInt8

private theorem squeeze_toList (A : State) (n : ℕ) :
    (squeeze A.toArray n).data.toList = (List.range n).map (laneByte A) := by
  simp only [squeeze, toArray_getElem!, Array.toList_ofFn]
  exact List.ext_getElem (by simp) (by simp [laneByte])

private theorem laneByte_eq (A : State) (i : ℕ) {j : ℕ} (hj : j < 8) :
    laneByte A (8 * i + j) = (A.lane i >>> (j * 8).toUInt64).toUInt8 := by
  have h : (8 * i + j) / 8 = i ∧ (8 * i + j) % 8 = j := by omega
  rw [laneByte, h.1, h.2, UInt64.toUInt8_and, show (0xFF : UInt64).toUInt8 = -1 from rfl,
    UInt8.and_neg_one]

private theorem laneByte_zero (A : State) (i : ℕ) : laneByte A (8 * i) = (A.lane i).toUInt8 := by
  simpa using laneByte_eq A i (j := 0) (by decide)

private theorem shiftRight_shiftRight (x : UInt64) {a b : UInt64}
    (h : a.toNat + b.toNat < 64) : x >>> a >>> b = x >>> (a + b) := by
  apply UInt64.toBitVec_inj.mp
  have ha : a.toNat % 64 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have hb : b.toNat % 64 = b.toNat := Nat.mod_eq_of_lt (by omega)
  have hab : (a.toNat + b.toNat) % 64 = a.toNat + b.toNat := Nat.mod_eq_of_lt h
  simp [ha, hb, hab, BitVec.shiftRight_add]

/-- `out` has `n` bytes, and the first `m` of them are those of the lanes of `A`. -/
private def Filled (A : State) (n m : ℕ) (out : ByteArray) : Prop :=
  out.size = n ∧ ∀ k (h : k < out.size), k < m → out[k] = laneByte A k

private theorem Filled.set {A : State} {n m : ℕ} {out : ByteArray} (hf : Filled A n m out)
    (h : m < out.size) {v : UInt8} (hv : v = laneByte A m) :
    Filled A n (m + 1) (out.set m v h) := by
  have hsize : (out.set m v h).size = out.size := Array.size_set ..
  refine ⟨hsize.trans hf.1, fun k hk hkm => ?_⟩
  have : (out.set m v h)[k] = if m = k then v else out[k] := Array.getElem_set ..
  rw [this]
  split
  · rename_i he
    rw [hv, he]
  · exact hf.2 k (by omega) (by omega)

private theorem Filled.uset {A : State} {n m : ℕ} {out : ByteArray} (hf : Filled A n m out)
    {i : USize} (h : i.toNat < out.size) (hi : i.toNat = m) {v : UInt8} (hv : v = laneByte A m) :
    Filled A n (m + 1) (out.uset i v h) := by
  subst hi
  exact hf.set h hv

private theorem Filled.putLane {A : State} {n i : ℕ} {out : ByteArray}
    (hf : Filled A n (8 * i) out) {o : USize} (ho : o.toNat = 8 * i)
    (h : o.toNat + 8 ≤ out.size ∧ out.size < 4294967296) :
    Filled A n (8 * (i + 1)) (State.putLane o (A.lane i) out h) := by
  have step (j : ℕ) {c : UInt64} {o' : USize} {out' : ByteArray} (hj : j < 8)
      (hf : Filled A n (8 * i + j) out') (h' : o'.toNat < out'.size) (hk : o'.toNat = 8 * i + j)
      (hc : c = (j * 8).toUInt64) :
      Filled A n (8 * i + (j + 1)) (out'.uset o' (A.lane i >>> c).toUInt8 h') :=
    hf.uset h' hk (by rw [hc, laneByte_eq A i hj])
  have hk {k : USize} (hk : k.toNat < 8) : (o + k).toNat = 8 * i + k.toNat := by
    rw [State.toNat_add_of_lt h hk, ho]
  exact step 7 (by decide) (step 6 (by decide) (step 5 (by decide) (step 4 (by decide)
    (step 3 (by decide) (step 2 (by decide) (step 1 (by decide)
      (hf.uset _ ho (laneByte_zero A i).symm)
      _ (hk (by simp) |>.trans (by simp)) rfl) _ (hk (by simp) |>.trans (by simp)) rfl)
      _ (hk (by simp) |>.trans (by simp)) rfl) _ (hk (by simp) |>.trans (by simp)) rfl)
      _ (hk (by simp) |>.trans (by simp)) rfl) _ (hk (by simp) |>.trans (by simp)) rfl)
      _ (hk (by simp) |>.trans (by simp)) rfl

private theorem Filled.putLanes {A : State} {n : ℕ} (hn : n < 4294967296) (m : ℕ) :
    ∀ (i : ℕ) (out : ByteArray), 8 * (i + m) ≤ n → Filled A n (8 * i) out →
      Filled A n (8 * (i + m)) (A.putLanes m i out) := by
  induction m with
  | zero => intro i out _ hf; exact hf
  | succ m ih =>
    intro i out hm hf
    have hs := hf.1
    rw [State.putLanes, dite_eq_left (by omega), ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (i + 1) _ (by omega) (hf.putLane
      (USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by omega) USize.le_size)) _)

private theorem Filled.putBytes {A : State} {n i : ℕ} (m : ℕ) :
    ∀ (j : ℕ) (out : ByteArray), j + m < 8 → 8 * i + (j + m) ≤ n → Filled A n (8 * i + j) out →
      Filled A n (8 * i + (j + m))
        (State.putBytes m (8 * i + j) (A.lane i >>> (j * 8).toUInt64) out) := by
  induction m with
  | zero => intro j out _ _ hf; exact hf
  | succ m ih =>
    intro j out hj hm hf
    have hs := hf.1
    have hshift : A.lane i >>> (j * 8).toUInt64 >>> 8 = A.lane i >>> ((j + 1) * 8).toUInt64 := by
      have hj' : (j * 8).toUInt64.toNat = j * 8 :=
        UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt (by omega))
      rw [shiftRight_shiftRight _ (by rw [hj', show (8 : UInt64).toNat = 8 from rfl]; omega),
        Nat.add_mul]
      exact congrArg _ (UInt64.ofNat_add ..).symm
    rw [State.putBytes, dite_eq_left (by omega), hshift, show j + (m + 1) = j + 1 + m by omega]
    exact ih (j + 1) _ (by omega) (by omega) (hf.set _ (laneByte_eq A i (by omega)).symm)

/-- `State.bytes` is `squeeze` on the lanes of a state, up to the 200 bytes of the state. -/
private theorem bytes_eq (A : State) {n : ℕ} (hn : n ≤ 200) : A.bytes n = squeeze A.toArray n := by
  have hz : (State.zeros.extract 0 n).size = n := by
    rw [ByteArray.size_extract, show State.zeros.size = 200 by simp [State.zeros, ByteArray.size]]
    omega
  have h0 : Filled A n (8 * 0) (State.zeros.extract 0 n) :=
    ⟨hz, fun k _ hk => absurd hk (by omega)⟩
  have h := (h0.putLanes (by omega) (n / 8) 0 _ (by omega)).putBytes (i := 0 + n / 8) (n % 8) 0 _
    (by omega) (by omega)
  simp only [Nat.zero_add, Nat.add_zero, Nat.div_add_mod, Nat.zero_mul] at h
  rw [show A.lane (n / 8) >>> Nat.toUInt64 0 = A.lane (n / 8) by simp] at h
  change Filled A n n (A.bytes n) at h
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [squeeze_toList]
  refine List.ext_getElem (by simpa using h.1) fun k hk _ => ?_
  have hk' : k < (A.bytes n).size := by simpa using hk
  simpa [ByteArray.getElem_eq_getElem_data] using h.2 k hk' (h.1 ▸ hk')

/-- `squeezeFullBlocks` from its first block on. -/
private theorem squeezeFullBlocks_succ (s : Array UInt64) (rate n : ℕ) :
    squeezeFullBlocks s rate (n + 1) =
      ((squeezeFullBlocks (f1600 s) rate n).1,
        squeeze s rate ++ (squeezeFullBlocks (f1600 s) rate n).2) := by
  induction n with
  | zero => simp [squeezeFullBlocks]
  | succ n ih =>
    rw [squeezeFullBlocks, ih, squeezeFullBlocks]
    simp [ByteArray.append_assoc]

private theorem squeezeBlocks_eq {r rest : ℕ} (hr : r ≤ 25) (hrest : rest ≤ 200) (n : ℕ) :
    ∀ (A : State) (out : ByteArray),
    State.squeezeBlocks r rest n A out =
      out ++ ((squeezeFullBlocks A.toArray (8 * r) n).2 ++
        squeeze (squeezeFullBlocks A.toArray (8 * r) n).1 rest) := by
  induction n with
  | zero => intro A out; simp [State.squeezeBlocks, squeezeFullBlocks, bytes_eq A hrest]
  | succ n ih =>
    intro A out
    simp only [State.squeezeBlocks]
    split
    · rename_i h
      rw [h.1, h.2, bytes_eq A (by omega)]
      have hempty (s : Array UInt64) : squeeze s 0 = ByteArray.empty := rfl
      simp [squeezeFullBlocks, hempty]
    · rw [ih, bytes_eq A (by omega), squeezeFullBlocks_succ, f1600_eq_toArray_keccakF,
        ofArray_toArray]
      simp only [ByteArray.append_assoc]

/-- `State.sponge` at a rate of `r` lanes is `absorb` and then `squeezeXof` at a rate of `8 * r`
bytes. -/
theorem squeezeXof_absorb_eq_sponge (input : ByteArray) (pad : UInt8) {r : ℕ} (outLen : ℕ)
    (h0 : 0 < r) (hr : r ≤ 25) :
    squeezeXof (absorb input (8 * r) pad) (8 * r) outLen = State.sponge r pad input outLen := by
  have hmod := Nat.mod_lt outLen (show 0 < 8 * r by omega)
  rw [squeezeXof, ite_eq_right (by omega), absorb_eq_toArray_absorb input pad h0 hr]
  simp only [State.sponge]
  split
  · rename_i h
    rw [bytes_eq _ (by omega), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    exact ByteArray.empty_append
  · rw [squeezeBlocks_eq hr (by omega)]
    exact ByteArray.empty_append.symm

/-- `State.sponge` at a rate of `r` lanes is `absorb` and then one `squeeze`, for an output shorter
than the rate. -/
theorem squeeze_absorb_eq_sponge (input : ByteArray) (pad : UInt8) {r outLen : ℕ}
    (hr : r ≤ 25) (h : outLen < 8 * r) :
    squeeze (absorb input (8 * r) pad) outLen = State.sponge r pad input outLen := by
  rw [← squeezeXof_absorb_eq_sponge input pad outLen (by omega) hr, squeezeXof,
    ite_eq_right (by omega), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  exact ByteArray.empty_append.symm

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
