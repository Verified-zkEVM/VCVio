/-
Copyright (c) 2026 Nicolas Consigny. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny
-/

module

public import VCVio.Algorithms.Keccak.Sponge
import all VCVio.Algorithms.Keccak.Sponge
import Mathlib.Tactic.SplitIfs

/-!
# Byte semantics of the Keccak lane operations

These lemmas relate reads and writes of 64-bit lanes to individual bytes in
little-endian order. They justify the byte-wise interpretation of the sponge
in `VCVio.Algorithms.Keccak`.

## Main statements

* `VCVio.Algorithms.Keccak.State.laneAt_eq_laneOf` expresses a lane read as eight
  byte reads, with zero for each byte beyond the buffer.
* `VCVio.Algorithms.Keccak.State.bytes_eq_ofFn` identifies the first `n` output bytes
  with the corresponding state bytes for `n ≤ 200`.
-/

public section

namespace VCVio.Algorithms.Keccak.State

/-! ## Reading -/

/-- `byteAt` as an array access with a default. -/
theorem byteAt_eq_getD (b : ByteArray) (i : ℕ) : byteAt b i = b.data[i]?.getD 0 := by
  simp only [byteAt, Array.getD_getElem?]
  rfl

private theorem getElem!_eq_byteAt (b : ByteArray) (i : ℕ) : b[i]! = byteAt b i := by
  unfold byteAt
  split
  · exact getElem!_pos b i ‹_›
  · exact getElem!_neg b i ‹_›

private theorem byteAt_append (a : ByteArray) (l : List UInt8) (i : ℕ) :
    byteAt (a ++ ⟨l.toArray⟩) i = if i < a.size then byteAt a i else l.getD (i - a.size) 0 := by
  simp only [byteAt_eq_getD, ByteArray.data_append, Array.getElem?_append]
  split <;> simp_all

/-- Equal bytes make equal lanes. -/
private theorem laneOf_congr {g g' : ℕ → UInt8} {o o' : ℕ}
    (h : ∀ k < 8, g (o + k) = g' (o' + k)) : laneOf g o = laneOf g' o' := by
  have := h 0
  simp_all [laneOf]

/-- An index into a buffer of less than `2 ^ 32` bytes fits in a machine word. -/
private theorem toNat_ofNat_of_le {n i : ℕ} (h : i ≤ n ∧ n < 4294967296) :
    (USize.ofNat i).toNat = i :=
  USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by omega) USize.le_size)

/-- `laneU` reads the lane of the bytes from byte `i` on. -/
theorem laneU_eq_laneOf (b : ByteArray) (i : USize)
    (h : i.toNat + 8 ≤ b.size ∧ b.size < 4294967296) :
    laneU b i h = laneOf (byteAt b) i.toNat := by
  have hget (j : USize) (hj : j.toNat < b.size) : b.uget j hj = byteAt b j.toNat :=
    (dite_eq_left hj).symm
  simp [laneU, laneOf, hget, toNat_add_of_lt h]

/-- `laneAt` reads the lane of the bytes from byte `o` on. -/
theorem laneAt_eq_laneOf (b : ByteArray) (o : ℕ) : laneAt b o = laneOf (byteAt b) o := by
  unfold laneAt
  split
  · rw [laneU_eq_laneOf, toNat_ofNat_of_le (n := b.size) (by omega)]
  · rfl

/-- `xorBlock` XORs the lanes of the bytes from byte `off` on into the state. -/
theorem xorBlock_eq_xorLanes (r : ℕ) (b : ByteArray) (off : ℕ) (A : State) :
    A.xorBlock r b off = A.xorLanes r fun i => laneOf (byteAt b) (off + 8 * i) := by
  unfold xorBlock
  split
  · have hi (i : Fin r) : (USize.ofNat off + USize.ofNat (8 * i)).toNat = off + 8 * i := by
      rw [← USize.ofNat_add, toNat_ofNat_of_le (n := b.size) (by omega)]
    simp only [laneU_eq_laneOf, hi]
  · simp only [laneAt_eq_laneOf]

/-- `padLane` is the lane of the bytes `padByte`, when `b` ends before the final block does. -/
theorem padLane_eq_laneOf (b : ByteArray) (pad : UInt8) {r base : ℕ} (i : Fin r)
    (h : b.size < base + 8 * r) :
    padLane r pad b base i = laneOf (padByte r pad b base) (8 * i) := by
  have h80 : 0x8000000000000000 = laneOf (fun k => if k = 7 then 0x80 else 0) 0 := rfl
  have h00 : 0 = laneOf (fun _ => 0) 0 := rfl
  simp only [padLane, laneAt_eq_laneOf, h80, h00]
  split_ifs <;> first | rfl | exact laneOf_congr (by grind [padByte, byteAt])

/-! ## Absorbing whole blocks -/

/-- Absorbing `count + 1` blocks amounts to absorbing `count` blocks, XORing the last
block into the state and applying the permutation once more. -/
theorem absorbBlocks_succ (r : ℕ) (b : ByteArray) (off count : ℕ) (A : State) :
    absorbBlocks r b off (count + 1) A =
      ((absorbBlocks r b off count A).xorBlock r b (off + count * (8 * r))).keccakF := by
  induction count generalizing off A with
  | zero => simp [absorbBlocks]
  | succ count ih =>
    rw [absorbBlocks, ih, absorbBlocks]
    grind

/-- `absorbBlocks` depends only on the bytes before the end of its last block. -/
theorem absorbBlocks_congr {r : ℕ} {b b' : ByteArray} {off count : ℕ} (A : State)
    (h : ∀ i < off + count * (8 * r), byteAt b i = byteAt b' i) :
    absorbBlocks r b off count A = absorbBlocks r b' off count A := by
  induction count generalizing off A with
  | zero => rfl
  | succ count ih =>
    rw [Nat.succ_mul] at h
    have hlane (i : Fin r) : laneOf (byteAt b) (off + 8 * i) = laneOf (byteAt b') (off + 8 * i) :=
      laneOf_congr fun k hk => h _ (by omega)
    simp only [absorbBlocks, xorBlock_eq_xorLanes, hlane]
    exact ih _ fun i hi => h i (by omega)

/-! ## Writing -/

/-- Byte `j` of a lane, the low byte first (FIPS 202 §B.1). -/
def laneByte (x : UInt64) : ℕ → UInt8
  | 0 => x.toUInt8
  | j + 1 => laneByte (x >>> 8) j

/-- Byte `k` of a state, which is byte `k % 8` of lane `k / 8`. -/
def byte (A : State) (k : ℕ) : UInt8 :=
  laneByte (A.lane (k / 8)) (k % 8)

/-- `out` has `n` bytes, and the first `m` of them are the bytes of `A`. -/
private def Filled (A : State) (n m : ℕ) (out : ByteArray) : Prop :=
  out.size = n ∧ ∀ k < m, byteAt out k = A.byte k

private theorem Filled.set {A : State} {n m : ℕ} {out : ByteArray} (hf : Filled A n m out)
    (h : m < out.size) : Filled A n (m + 1) (out.set m (A.byte m) h) := by
  refine ⟨(Array.size_set ..).trans hf.1, fun k hk => ?_⟩
  have := hf.2 k
  simp only [byteAt_eq_getD, ByteArray.data_set, Array.getElem?_set] at this ⊢
  grind

private theorem laneByte_lane (A : State) (i : ℕ) {j : ℕ} (hj : j < 8) :
    laneByte (A.lane i) j = A.byte (8 * i + j) := by
  simp [byte, Nat.mul_add_div, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

private theorem shiftRight_shiftRight (x : UInt64) {a : UInt64} (h : a.toNat < 56) :
    x >>> a >>> 8 = x >>> (a + 8) := by
  apply UInt64.toNat_inj.mp
  simp [← Nat.shiftRight_add, Nat.mod_eq_of_lt (show a.toNat < 64 by omega),
    Nat.mod_eq_of_lt (show a.toNat + 8 < 64 by omega)]

/-- `putBytes` writes the next `m` bytes of the state, when they are the low bytes of `x`. -/
private theorem Filled.putBytes {A : State} {n m o : ℕ} {x : UInt64} {out : ByteArray}
    (hf : Filled A n o out) (h : o + m ≤ n) (hx : ∀ j < m, laneByte x j = A.byte (o + j)) :
    Filled A n (o + m) (State.putBytes m o x out) := by
  induction m generalizing o x out with
  | zero => exact hf
  | succ m ih =>
    have ho : o < out.size := by rw [hf.1]; omega
    have h0 : x.toUInt8 = A.byte o := hx 0 (by omega)
    rw [State.putBytes, dite_eq_left ho, Nat.add_comm m, ← Nat.add_assoc]
    simp only [h0]
    exact ih (hf.set ho) (by omega) fun j hj => by
      rw [Nat.add_assoc, Nat.add_comm 1]; exact hx (j + 1) (by omega)

/-- `putLane` writes the bytes that `putBytes` does, with one bounds check. -/
private theorem putLane_eq_putBytes (i : USize) (x : UInt64) (out : ByteArray)
    (h : i.toNat + 8 ≤ out.size ∧ out.size < 4294967296) :
    putLane i x out h = putBytes 8 i.toNat x out := by
  have huset (b : ByteArray) (i : USize) (v : UInt8) (h) : b.uset i v h = b.set i.toNat v h := rfl
  have hsize (b : ByteArray) (i : ℕ) (v : UInt8) (h) : (b.set i v h).size = b.size :=
    Array.size_set ..
  have h0 : i.toNat < out.size := by omega
  have hk (k : ℕ) (hk : k < 8) : i.toNat + k < out.size := by omega
  simp [putLane, putBytes, huset, hsize, toNat_add_of_lt h, h0, hk, Nat.add_assoc,
    shiftRight_shiftRight]

/-- `putLanes` writes the next `m` lanes of the state. -/
private theorem Filled.putLanes {A : State} {n m i : ℕ} {out : ByteArray}
    (hf : Filled A n (8 * i) out) (h : 8 * (i + m) ≤ n) (hn : n < 4294967296) :
    Filled A n (8 * (i + m)) (A.putLanes m i out) := by
  induction m generalizing i out with
  | zero => exact hf
  | succ m ih =>
    have := hf.1
    rw [State.putLanes, dite_eq_left (by omega), putLane_eq_putBytes,
      toNat_ofNat_of_le (n := n) (by omega), ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (hf.putBytes (by omega) fun j => laneByte_lane A i) (by omega)

/-- `A.bytes n` is the first `n ≤ 200` bytes of the state. -/
theorem bytes_eq_ofFn (A : State) {n : ℕ} (hn : n ≤ 200) :
    A.bytes n = ⟨Array.ofFn fun k : Fin n => A.byte k⟩ := by
  have h0 : Filled A n (8 * 0) (zeros.extract 0 n) :=
    ⟨by simp [zeros, ByteArray.size]; omega, by simp⟩
  have h : Filled A n n (A.bytes n) := by
    simpa [bytes, Nat.div_add_mod] using
      (h0.putLanes (m := n / 8) (by omega) (by omega)).putBytes (m := n % 8) (by omega)
        fun j hj => laneByte_lane A _ (by omega)
  refine ByteArray.ext_getElem (h.1.trans Array.size_ofFn.symm) fun k hk _ => ?_
  simpa [byteAt, hk, ByteArray.getElem_eq_getElem_data] using h.2 k (h.1 ▸ hk)

/-! ## Lanes and bytes -/

theorem size_bytes (A : State) {n : ℕ} (hn : n ≤ 200) : (A.bytes n).size = n := by
  rw [bytes_eq_ofFn A hn]
  exact Array.size_ofFn

/-- The lane of the 8 bytes of `x` is `x`. -/
theorem laneOf_laneByte (x : UInt64) : laneOf (laneByte x) 0 = x := by
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp [laneOf, ofBytes, laneByte, -UInt64.toUInt64_toUInt8]
  grind

/-- Byte `j < 8` of the lane of `g o, …, g (o + 7)` is `g (o + j)`. -/
theorem laneByte_laneOf (g : ℕ → UInt8) (o : ℕ) {j : ℕ} (hj : j < 8) :
    laneByte (laneOf g o) j = g (o + j) := by
  apply UInt8.toBitVec_inj.mp
  ext i hi
  match j with
  | 0 => simp [laneOf, ofBytes, laneByte]
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [laneOf, ofBytes, laneByte]; grind

/-- Lane `i` of the first `n` bytes of a state is lane `i` of the state. -/
theorem laneOf_byteAt_bytes (A : State) {n i : ℕ} (h : 8 * i + 8 ≤ n) (hn : n ≤ 200) :
    laneOf (byteAt (A.bytes n)) (8 * i) = A.lane i := by
  rw [← laneOf_laneByte (A.lane i)]
  refine laneOf_congr fun k hk => ?_
  rw [laneByte_lane A i (by omega), bytes_eq_ofFn A hn, byteAt_eq_getD]
  simp [show 8 * i + k < n by omega]

/-- The first `n` bytes of a state are the `n` bytes of `b` if their lanes agree. -/
theorem bytes_eq_of_lane_eq {A : State} {b : ByteArray} {n : ℕ} (hb : b.size = n) (hn : n ≤ 200)
    (h : ∀ i, 8 * i < n → A.lane i = laneOf (byteAt b) (8 * i)) : A.bytes n = b := by
  subst hb
  rw [bytes_eq_ofFn A hn]
  refine ByteArray.ext_getElem Array.size_ofFn fun k _ hk => ?_
  simp [byte, h (k / 8) (by omega), laneByte_laneOf _ _ (Nat.mod_lt k (by omega)),
    Nat.div_add_mod, ByteArray.getElem_eq_getElem_data, byteAt, hk]

/-- Lanes of two byte strings, the first of `m` whole lanes. -/
theorem laneOf_byteAt_append {a b : ByteArray} {m : ℕ} (ha : a.size = 8 * m) (i : ℕ) :
    laneOf (byteAt (a ++ b)) (8 * i) =
      if i < m then laneOf (byteAt a) (8 * i) else laneOf (byteAt b) (8 * (i - m)) := by
  have hb (j : ℕ) :
      byteAt (a ++ b) j = if j < a.size then byteAt a j else byteAt b (j - a.size) := by
    simp only [byteAt_eq_getD, ByteArray.data_append, Array.getElem?_append]
    split <;> simp_all
  split <;> exact laneOf_congr fun k hk => by grind

/-- The bytes past the end of a buffer read as zeros. -/
theorem laneOf_byteAt_of_size_le {b : ByteArray} {o : ℕ} (h : b.size ≤ o) :
    laneOf (byteAt b) o = 0 :=
  laneOf_congr (g' := fun _ => 0) (o' := 0) fun k _ => dite_eq_right (by omega)

/-- Lane `i` of the final block after `m < r` whole lanes: the lanes, then `pad`, then zeros, with
the last bit of the block set. -/
theorem laneOf_padByte (b : ByteArray) (pad : UInt8) {r m i : ℕ} (hb : b.size = 8 * m)
    (hm : m < r) (hi : i < r) :
    laneOf (padByte r pad b 0) (8 * i) =
      (if i < m then laneOf (byteAt b) (8 * i) else if i = m then pad.toUInt64 else 0) ^^^
        if i + 1 = r then 0x8000000000000000 else 0 := by
  rcases lt_trichotomy i m with h | rfl | h
  · rw [ite_eq_left h, ite_eq_right (by omega), UInt64.xor_zero]
    exact laneOf_congr fun k hk => by grind [padByte]
  · rw [laneOf_congr (g' := fun k => if k = 0 then pad else if k = 7 ∧ i + 1 = r then 0x80 else 0)
      (o' := 0) (by grind [padByte, byteAt])]
    by_cases h : i + 1 = r <;> simp [laneOf, ofBytes, h]
  · rw [laneOf_congr (g' := fun k => if k = 7 ∧ i + 1 = r then 0x80 else 0) (o' := 0)
      (by grind [padByte, byteAt])]
    by_cases h' : i + 1 = r <;> simp [laneOf, ofBytes, h', h.not_gt, h.ne']

/-- The absorbed state of `m < r` whole lanes, which fit in one block with their padding. -/
theorem absorb_of_size_eq (b : ByteArray) (pad : UInt8) {r m : ℕ} (hb : b.size = 8 * m)
    (hm : m < r) :
    absorb r pad b = (zero.xorLanes r fun i =>
      (if i < m then laneOf (byteAt b) (8 * i) else if i = m then pad.toUInt64 else 0) ^^^
        if i + 1 = r then 0x8000000000000000 else 0).keccakF := by
  have h0 : b.size / (8 * r) = 0 := Nat.div_eq_of_lt (by omega)
  simp only [absorb, h0, absorbBlocks, Nat.zero_mul]
  congr 2
  funext i
  rw [padLane_eq_laneOf b pad i (by omega), laneOf_padByte b pad hb hm i.isLt]

end VCVio.Algorithms.Keccak.State
