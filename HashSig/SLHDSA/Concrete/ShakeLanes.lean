/-
Copyright (c) 2026 Nicolas Consigny. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny
-/

module

public import HashSig.SLHDSA.Concrete.FIPS
public import HashSig.SLHDSA.Primitives.Hom
import all VCVio.Algorithms.Keccak
import all VCVio.Algorithms.Keccak.Sponge
import VCVio.Algorithms.Keccak.SpongeLemmas

/-!
# SLH-DSA with SHAKE on Keccak lanes

Each approved SHAKE set uses nodes of 16, 24 or 32 bytes. These occupy two, three or
four 64-bit lanes. For a hash of one or two nodes, the public seed, address, nodes and
padding fit in a single 136-byte SHAKE256 block. The implementation assembles the block
from lanes and applies Keccak-f[1600] once.

## Main definitions

* `SLHDSA.Concrete.LaneNode` stores a seed or node in four lanes.
* `SLHDSA.Concrete.laneAlgorithms` runs key generation, signing and verification
  on lanes while keeping the byte interface of the SHAKE primitives.

## Main statements

* `SLHDSA.Concrete.LaneNode.bytes_ofBytes` proves that conversion to lanes and back
  preserves every node of at most 32 bytes.
* `SLHDSA.Concrete.laneThash_eq_laneThashBlock` justifies the single-block computation
  for nodes of up to four whole lanes. Other input counts use the general hash.
* `SLHDSA.Concrete.laneAlgorithms_eq` proves that both representations give the same
  results when the node width is at most 32 bytes.

## References

- FIPS 202, §B.1 (bytes and lanes)
- FIPS 205, §11.1 (the SHAKE hash functions)
-/

public section

namespace SLHDSA.Concrete

open VCVio.Algorithms.Keccak
open VCVio.Algorithms.Keccak.State (laneAt laneOf byteAt ofBytes)

/-! ## Nodes as lanes -/

/-- Four lanes, which hold a node or a seed of at most 32 bytes. -/
structure LaneNode where
  /-- Bytes 0 to 7, with byte 0 least significant. -/
  a0 : UInt64
  /-- Bytes 8 to 15. -/
  a1 : UInt64
  /-- Bytes 16 to 23. -/
  a2 : UInt64
  /-- Bytes 24 to 31. -/
  a3 : UInt64
deriving DecidableEq

namespace LaneNode

/-- Lane `i`, or `0` when `4 ≤ i`. -/
@[inline] def lane (x : LaneNode) : ℕ → UInt64
  | 0 => x.a0 | 1 => x.a1 | 2 => x.a2 | 3 => x.a3 | _ => 0

/-- The first `n ≤ 32` bytes of `x`. -/
def byteArray (x : LaneNode) (n : ℕ) : ByteArray :=
  { State.zero with a0 := x.a0, a1 := x.a1, a2 := x.a2, a3 := x.a3 }.bytes n

/-- The first `n ≤ 32` bytes of `x`, as a vector. -/
def bytes (n : ℕ) (x : LaneNode) : Bytes n := byteArrayPrefixOrZero (x.byteArray n) n

/-- The lanes of the first 32 bytes of `b`, with zeros past its end. -/
def ofByteArray (b : ByteArray) : LaneNode :=
  ⟨laneAt b 0, laneAt b 8, laneAt b 16, laneAt b 24⟩

/-- The lanes of the first 32 bytes of `x`, with zeros past its end. -/
def ofBytes {n : ℕ} (x : Bytes n) : LaneNode := ofByteArray (bytesToByteArray x)

/-- The first `s` lanes of a state, then zeros. -/
@[inline] def ofState (s : ℕ) (A : State) : LaneNode :=
  ⟨if 0 < s then A.a0 else 0, if 1 < s then A.a1 else 0, if 2 < s then A.a2 else 0,
    if 3 < s then A.a3 else 0⟩

/-- Lane `i` of the first `n` bytes of `x` is lane `i` of `x`. -/
theorem laneOf_byteArray (x : LaneNode) {n i : ℕ} (hi : 8 * i + 8 ≤ n) (hn : n ≤ 32) :
    laneOf (byteAt (x.byteArray n)) (8 * i) = x.lane i := by
  rw [byteArray, State.laneOf_byteAt_bytes _ hi (by omega)]
  have : i < 4 := by omega
  match i with
  | 0 | 1 | 2 | 3 => rfl

/-- The lanes of the first `8 * s` bytes of a state are its first `s ≤ 4` lanes. -/
theorem ofByteArray_bytes (A : State) {s : ℕ} (hs : s ≤ 4) :
    ofByteArray (A.bytes (8 * s)) = ofState s A := by
  have h (i : ℕ) : laneAt (A.bytes (8 * s)) (8 * i) = if i < s then A.lane i else 0 := by
    rw [State.laneAt_eq_laneOf]
    split
    · exact State.laneOf_byteAt_bytes A (by omega) (by omega)
    · exact State.laneOf_byteAt_of_size_le (by rw [State.size_bytes] <;> omega)
  exact congr (congr (congr (congrArg _ (h 0)) (h 1)) (h 2)) (h 3)

/-- For inputs of at most 32 bytes, converting to lanes and back yields the original array. -/
theorem byteArray_ofBytes {n : ℕ} (hn : n ≤ 32) (x : Bytes n) :
    (ofBytes x).byteArray n = bytesToByteArray x := by
  refine State.bytes_eq_of_lane_eq x.size_toArray (by omega) fun i hi => ?_
  have : i < 4 := by omega
  match i with
  | 0 | 1 | 2 | 3 => exact State.laneAt_eq_laneOf ..

/-- Taking a prefix of the full array length preserves all bytes. -/
theorem bytesToByteArray_prefix {b : ByteArray} {n : ℕ} (h : b.size = n) :
    bytesToByteArray (byteArrayPrefixOrZero b n) = b := by
  subst h
  simp [byteArrayPrefixOrZero, byteArrayPrefixChecked_eq_byteArrayPrefixCheckedArray,
    byteArrayPrefixCheckedArray, bytesToByteArray]

/-- Reading a node into lanes and writing it back changes nothing. -/
theorem bytes_ofBytes {n : ℕ} (hn : n ≤ 32) (x : Bytes n) : (ofBytes x).bytes n = x := by
  have h := bytesToByteArray_prefix (b := bytesToByteArray x) x.size_toArray
  rw [bytes, byteArray_ofBytes hn]
  simpa [bytesToByteArray, ← Vector.toArray_inj] using h

end LaneNode

/-! ## Addresses as lanes -/

/-- The lane of two 32-bit words, each with its high byte first. -/
@[inline] def wordsLane (hi lo : UInt32) : UInt64 :=
  ofBytes (hi >>> 24).toUInt8 (hi >>> 16).toUInt8 (hi >>> 8).toUInt8 hi.toUInt8
    (lo >>> 24).toUInt8 (lo >>> 16).toUInt8 (lo >>> 8).toUInt8 lo.toUInt8

/-- Lane `i < 4` of the 32 bytes of an address. -/
@[inline] def adrsLane (a : Adrs) : ℕ → UInt64
  | 0 => wordsLane a.layer.toUInt32 (a.tree >>> 64).toUInt32
  | 1 => wordsLane (a.tree.toUInt64 >>> 32).toUInt32 a.tree.toUInt64.toUInt32
  | 2 => wordsLane a.type.toUInt32 a.word1.toUInt32
  | _ => wordsLane a.word2.toUInt32 a.word3.toUInt32

/-- Each of the four lanes from the address words agrees with the corresponding eight
bytes of the serialized SHAKE address. -/
theorem laneOf_shakeAddressKey (a : Adrs) {i : ℕ} (hi : i < 4) :
    laneOf (byteAt (shakeAddressKey a.toVector)) (8 * i) = adrsLane a i := by
  have h : shakeAddressKey a.toVector = ⟨a.toWordBytes⟩ := by
    simp [shakeAddressKey, bytesToByteArray, Adrs.toVector, Adrs.toArray_toBytes]
  simp only [h, Adrs.toWordBytes, Adrs.pushWord]
  match i with
  | 0 | 1 | 2 | 3 => simp [laneOf, State.byteAt_eq_getD, adrsLane, wordsLane]

/-! ## The tweakable hash -/

/-- Apply SHAKE256 to the concatenation of the public seed, address and nodes `xs`. -/
def laneThash (p : Params) (pk : LaneNode) (a : Adrs) (xs : List LaneNode) : LaneNode :=
  .ofByteArray <| shake256 (pk.byteArray p.n ++ shakeAddressKey a.toVector ++
    xs.foldl (fun out x => out ++ x.byteArray p.n) .empty) p.n

/-- For nodes of at most 32 bytes, converting the inputs of `shakeThash` to lanes before
hashing gives the same result as converting the output. -/
theorem laneThash_ofBytes {p : Params} (hp : p.n ≤ 32) (pk : Bytes p.n) (a : Adrs)
    (xs : List (Bytes p.n)) :
    laneThash p (.ofBytes pk) a (xs.map .ofBytes) = .ofBytes (shakeThash p pk a.toVector xs) := by
  refine .trans ?_ (congrArg LaneNode.ofByteArray
    (LaneNode.bytesToByteArray_prefix (shake256_size ..))).symm
  simp only [laneThash, concatBytes, List.foldl_map, LaneNode.byteArray_ofBytes hp]

/-- Lane `i` of the padded block `seed ‖ address ‖ message`, for a seed of `s` lanes and a message
of the `v` lanes `msg 0, …, msg (v - 1)`. -/
@[inline] def blockLane (s v : ℕ) (pk : LaneNode) (a : Adrs) (msg : ℕ → UInt64) (i : ℕ) :
    UInt64 :=
  (if i < s then pk.lane i
    else if i < s + 4 then adrsLane a (i - s)
    else if i < s + 4 + v then msg (i - (s + 4))
    else if i = s + 4 + v then 0x1f else 0) ^^^
  if i = 16 then 0x8000000000000000 else 0

/-- The first `s` lanes of the permuted block of lanes `f 0, …, f 16`. -/
@[inline] def hashBlock (s : ℕ) (f : ℕ → UInt64) : LaneNode :=
  .ofState s <| State.keccakF
    ⟨inline (f 0), inline (f 1), inline (f 2), inline (f 3), inline (f 4), inline (f 5),
      inline (f 6), inline (f 7), inline (f 8), inline (f 9), inline (f 10), inline (f 11),
      inline (f 12), inline (f 13), inline (f 14), inline (f 15), inline (f 16),
      0, 0, 0, 0, 0, 0, 0, 0⟩

/-- SHAKE256 of a seed, an address and a message of `v` lanes, when they fit in one block. -/
theorem ofByteArray_shake256 {s v : ℕ} (hs : s ≤ 4) (hv : s + 4 + v < 17) (pk : LaneNode)
    (a : Adrs) {m : ByteArray} {msg : ℕ → UInt64} (hsize : m.size = 8 * v)
    (hmsg : ∀ i < v, laneOf (byteAt m) (8 * i) = msg i) :
    LaneNode.ofByteArray
        (shake256 (pk.byteArray (8 * s) ++ shakeAddressKey a.toVector ++ m) (8 * s)) =
      hashBlock s fun i => blockLane s v pk a msg i := by
  have hpk : (pk.byteArray (8 * s)).size = 8 * s := State.size_bytes _ (by omega)
  have ha : (shakeAddressKey a.toVector).size = 8 * 4 := Vector.size_toArray _
  have hshake (b : ByteArray) : shake256 b (8 * s) = (State.absorb 17 0x1f b).bytes (8 * s) := by
    rw [shake256_eq_shake256Lanes]
    exact ite_eq_left (by omega)
  have hlane (i : ℕ) : (if i < s + 4 + v then
        laneOf (byteAt (pk.byteArray (8 * s) ++ shakeAddressKey a.toVector ++ m)) (8 * i)
      else if i = s + 4 + v then (0x1f : UInt8).toUInt64 else 0) ^^^
        (if i + 1 = 17 then 0x8000000000000000 else 0) = blockLane s v pk a msg i := by
    rw [State.laneOf_byteAt_append (m := s + 4) (by simp [hpk, ha]; omega),
      State.laneOf_byteAt_append hpk]
    simp only [blockLane]
    congr 1
    · split_ifs <;> try first | rfl | omega
      · exact pk.laneOf_byteArray (by omega) (by omega)
      · exact laneOf_shakeAddressKey a (by omega)
      · exact hmsg _ (by omega)
    · simp
  rw [hshake, LaneNode.ofByteArray_bytes _ hs,
    State.absorb_of_size_eq _ _ (m := s + 4 + v) (by simp [hpk, ha, hsize]; omega) hv]
  simp only [hlane]
  simp [State.xorLanes, State.zero, hashBlock, inline]

/-- `laneThash` for nodes of `s` lanes, with the hash of one or two nodes as one block of lanes. -/
@[inline] def laneThashBlock (p : Params) (s : ℕ) (pk : LaneNode) (a : Adrs) :
    List LaneNode → LaneNode
  | [x] => hashBlock s fun i => blockLane s s pk a (fun j => x.lane j) i
  | [l, r] => hashBlock s fun i =>
      blockLane s (2 * s) pk a (fun j => if j < s then l.lane j else r.lane (j - s)) i
  | xs => laneThash p pk a xs

/-- For nodes of `s ≤ 4` whole lanes, the single-block implementation agrees with
`laneThash` on one or two nodes and falls back to it for other input counts. -/
theorem laneThash_eq_laneThashBlock {p : Params} {s : ℕ} (hp : p.n = 8 * s) (hs : s ≤ 4)
    (pk : LaneNode) (a : Adrs) (xs : List LaneNode) :
    laneThash p pk a xs = laneThashBlock p s pk a xs := by
  have hsize (x : LaneNode) : (x.byteArray (8 * s)).size = 8 * s := State.size_bytes _ (by omega)
  unfold laneThashBlock
  split
  · next x =>
    simp only [laneThash, hp, List.foldl, ByteArray.empty_append]
    exact ofByteArray_shake256 hs (by omega) pk a (hsize x) fun i hi =>
      x.laneOf_byteArray (by omega) (by omega)
  · next l r =>
    simp only [laneThash, hp, List.foldl, ByteArray.empty_append]
    refine ofByteArray_shake256 hs (by omega) pk a (by simp [hsize]; omega) fun i hi => ?_
    rw [State.laneOf_byteAt_append (hsize l)]
    split
    · exact l.laneOf_byteArray (by omega) (by omega)
    · exact r.laneOf_byteArray (by omega) (by omega)
  · rfl

/-- `laneThashBlock` at the three node sizes of FIPS 205. -/
@[inline] def laneThashFast (p : Params) (pk : LaneNode) (a : Adrs) (xs : List LaneNode) :
    LaneNode :=
  match p.n with
  | 16 => laneThashBlock p 2 pk a xs
  | 24 => laneThashBlock p 3 pk a xs
  | 32 => laneThashBlock p 4 pk a xs
  | _ => laneThash p pk a xs

/-- Calls of `laneThash` compile as calls of `laneThashFast`. -/
@[csimp] theorem laneThash_eq_laneThashFast : @laneThash = @laneThashFast := by
  funext p pk a xs
  unfold laneThashFast
  split
  · exact laneThash_eq_laneThashBlock ‹_› (by omega) pk a xs
  · exact laneThash_eq_laneThashBlock ‹_› (by omega) pk a xs
  · exact laneThash_eq_laneThashBlock ‹_› (by omega) pk a xs
  · rfl

/-! ## The bundle -/

/-- Store the public seed, secret seed and nodes in lanes. The message functions `PRFmsg`
and `Hmsg` operate on bytes. The message-PRF key also stays in byte form. -/
@[expose, inline] def lanePrimitives (p : Params) : Primitives p where
  PkSeed := LaneNode
  SkSeed := LaneNode
  SkPrf := Bytes p.n
  Y := LaneNode
  AdrsKey := Adrs
  adrsToKey := id
  Thash := laneThash p
  PRF pk sk a := laneThash p pk a [sk]
  PRFmsg k r msg := .ofBytes (shakePRFmsg k (r.bytes p.n) msg)
  Hmsg r pk root msg := shakeHmsg p (r.bytes p.n) (pk.bytes p.n) (root.bytes p.n) msg
  yToBytes := LaneNode.bytes p.n

instance (p : Params) : DecidableEq (lanePrimitives p).Y := inferInstanceAs (DecidableEq LaneNode)

/-- Reading seeds and nodes into lanes, as a map of primitive bundles. -/
@[inline] def laneHom {p : Params} (hp : p.n ≤ 32) :
    (shakePrimitives p).Hom (lanePrimitives p) where
  pkSeed := LaneNode.ofBytes
  skSeed := LaneNode.ofBytes
  skPrf := id
  node := LaneNode.ofBytes
  map_tl pk a xs := (laneThash_ofBytes hp pk a xs).symm
  map_prf pk sk a := by
    refine .trans (congrArg LaneNode.ofBytes ?_) (laneThash_ofBytes hp pk a [sk]).symm
    exact congrArg (fun m => byteArrayPrefixOrZero (shake256 (_ ++ _ ++ m) _) _)
      (ByteArray.empty_append).symm
  map_prfMsg k r msg :=
    congrArg (fun r => LaneNode.ofBytes (shakePRFmsg k r msg)) (LaneNode.bytes_ofBytes hp r).symm
  hmsg_map r pk root msg := by
    have (r pk root : Bytes p.n) :
        shakeHmsg p ((LaneNode.ofBytes r).bytes p.n) ((LaneNode.ofBytes pk).bytes p.n)
          ((LaneNode.ofBytes root).bytes p.n) msg = shakeHmsg p r pk root msg := by
      simp only [LaneNode.bytes_ofBytes hp]
    exact this r pk root
  yToBytes_map x := LaneNode.bytes_ofBytes hp x

/-- The internal algorithms over the SHAKE bundle, run on lanes. -/
def laneAlgorithms (vp : ValidatedParams) (hp : vp.params.n ≤ 32) :
    GeneralScheme.InternalAlgorithms vp (shakePrimitives vp.params) :=
  (laneHom hp).algorithms (LaneNode.bytes vp.params.n)

/-- For node widths up to 32 bytes, running the internal algorithms on lanes preserves
the generated keys, signatures and verification results. -/
theorem laneAlgorithms_eq (vp : ValidatedParams) (hp : vp.params.n ≤ 32) :
    laneAlgorithms vp hp = GeneralScheme.internalAlgorithms vp (shakePrimitives vp.params) :=
  (laneHom hp).algorithms_eq (LaneNode.bytes_ofBytes hp)

end SLHDSA.Concrete
