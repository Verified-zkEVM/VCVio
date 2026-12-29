/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Concrete.FIPS
public import HashSig.SLHDSA.Primitives.Hom

/-!
# Reusing the public seed block of SLH-DSA SHA2

The first SHA-256 block of F and PRF is the same throughout each operation.
The compressed address and a single node occupy at most 54 bytes, leaving room
in the second block for padding and the bit length of the complete input.
-/

public section

namespace SLHDSA.Concrete

open VCVio.Algorithms.Sha2

private theorem compress_congr (st : Array UInt32) (a b : ByteArray) (i j : Nat)
    (h : ∀ t < 64, a[i + t]! = b[j + t]!) : compress st a i = compress st b j := by
  suffices loadSchedule256 a i = loadSchedule256 b j by
    exact congrArg (fun w => feedForward256 st (runRounds256 st (expandSchedule256 w))) this
  have hw (t : Nat) (ht : t < 16) : readWord256 a i t = readWord256 b j t := by
    simp only [readWord256, Nat.add_assoc, h _ (show t * 4 < 64 by omega),
      h _ (show t * 4 + 1 < 64 by omega), h _ (show t * 4 + 2 < 64 by omega),
      h _ (show t * 4 + 3 < 64 by omega)]
  simp only [loadSchedule256, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  simp (disch := decide) only [Std.Legacy.Range.size, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceDiv, List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil, hw]

private theorem append_push (x y : ByteArray) (b : UInt8) :
    x ++ y.push b = (x ++ y).push b := by
  apply ByteArray.ext
  simp only [ByteArray.data_push, ByteArray.data_append, Array.append_push]

private def zeros (m : ByteArray) (ts : List Nat) : ByteArray :=
  ts.foldl (fun w _ => w.push 0) m

private theorem zeros_append (x y : ByteArray) (ts : List Nat) :
    zeros (x ++ y) ts = x ++ zeros y ts := by
  induction ts generalizing y with
  | nil => rfl
  | cons t ts ih => simpa only [zeros, List.foldl_cons, append_push] using ih (y.push 0)

private theorem zeros_eq (m : ByteArray) (ts : List Nat) :
    zeros m ts = m ++ zeroByteArray ts.length := by
  induction ts generalizing m with
  | nil => simp [zeros, zeroByteArray, show ByteArray.mk #[] = ByteArray.empty from rfl]
  | cons t ts ih =>
    change zeros (m.push 0) ts = _
    rw [ih, List.length_cons]
    apply ByteArray.ext
    simp only [ByteArray.data_append, ByteArray.data_push, zeroByteArray]
    rw [Array.replicate_succ', Array.push_eq_append, Array.append_assoc]

private def finalBlock (m : ByteArray) : ByteArray :=
  m.push 0x80 ++ zeroByteArray (55 - m.size) ++ u64be ((64 + m.size).toUInt64 * 8)

private theorem pad_append (x m : ByteArray) (hx : x.size = 64) (hm : m.size ≤ 55) :
    pad (x ++ m) = x ++ finalBlock m := by
  have h : (56 + 64 - (64 + m.size + 1) % 64) % 64 = 55 - m.size := by omega
  simp only [pad, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    ByteArray.size_append, hx, h, Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.sub_zero,
    Nat.div_one]
  change zeros ((x ++ m).push 0x80) _ ++ _ = _
  rw [← append_push, zeros_append, zeros_eq, List.length_range', ByteArray.append_assoc]
  rfl

private theorem finalBlock_size (m : ByteArray) (hm : m.size ≤ 55) : (finalBlock m).size = 64 := by
  have h (x : UInt64) : (u64be x).size = 8 := rfl
  have hz (n : ℕ) : (zeroByteArray n).size = n := Array.size_replicate
  simp only [finalBlock, ByteArray.size_append, h, hz, ByteArray.size_push]
  omega

private def finish (state : Array UInt32) (m : ByteArray) : ByteArray :=
  stateBytes32 (compress state (finalBlock m) 0)

private theorem sha256_append (x m : ByteArray) (hx : x.size = 64) (hm : m.size ≤ 55) :
    sha256 (x ++ m) = finish (compress iv x 0) m := by
  have hb := finalBlock_size m hm
  have hs : (x ++ finalBlock m).size = 128 := by simp [hx, hb]
  have first : compress iv (x ++ finalBlock m) 0 = compress iv x 0 := by
    apply compress_congr
    intro t ht
    rw [Nat.zero_add, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
    exact ByteArray.getElem_append_left (by omega)
  have last (st) : compress st (x ++ finalBlock m) 64 = compress st (finalBlock m) 0 := by
    apply compress_congr
    intro t ht
    rw [Nat.zero_add, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
      ByteArray.getElem_append_right (by omega)]
    simp [hx]
  simp only [sha256, sha256Family, pad_append x m hx hm, hs,
    Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  change (stateBytes32 (compress (compress iv _ 0) (x ++ finalBlock m) 64)).extract 0 32 = _
  rw [first, last]
  unfold finish
  rw [← stateBytes32_size (compress (compress iv x 0) (finalBlock m) 0),
    ByteArray.extract_zero_size]

/-! ## A primitive bundle with one compression per short hash -/

private structure Seed (n : ℕ) where
  bytes : Bytes n
  state : Array UInt32

private def prepare {n : ℕ} (pk : Bytes n) : Seed n :=
  ⟨pk, compress iv (bytesToByteArray pk ++ zeroByteArray (64 - n)) 0⟩

private theorem bytes_size {n : ℕ} (x : Bytes n) : (bytesToByteArray x).size = n :=
  x.size_toArray

private theorem finish_eq {n : ℕ} (hn : n ≤ 32) (pk : Bytes n) (a : Bytes 22)
    (m : ByteArray) (hm : m.size ≤ 32) :
    finish (prepare pk).state (bytesToByteArray a ++ m) =
      sha256 (sha2Prefix256Key pk a ++ m) := by
  have hz : (zeroByteArray (64 - n)).size = 64 - n := Array.size_replicate
  rw [sha2Prefix256Key, ByteArray.append_assoc, sha256_append]
  · rfl
  · rw [ByteArray.size_append, bytes_size, hz]; omega
  · rw [ByteArray.size_append, bytes_size]; omega

private def shortHash {n : ℕ} (pk : Seed n) (a : Bytes 22) (m : ByteArray) : Bytes n :=
  byteArrayPrefixOrZero (finish pk.state (bytesToByteArray a ++ m)) n

private def thash (p : Params) (pk : Seed p.n) (a : Bytes 22) :
    List (Bytes p.n) → Bytes p.n
  | [x] => shortHash pk a (bytesToByteArray x)
  | [x, y] => if p.n = 16 then shortHash pk a (bytesToByteArray x ++ bytesToByteArray y)
    else sha2Thash p pk.bytes a [x, y]
  | xs => sha2Thash p pk.bytes a xs

private def prf {n : ℕ} (pk : Seed n) (sk : Bytes n) (a : Adrs) : Bytes n :=
  match a.compressSha2Checked with
  | .ok key => shortHash pk key (bytesToByteArray sk)
  | .error _ => zeroBytes n

private theorem thash_eq (p : Params) (hp : p.n ≤ 32) (pk : Bytes p.n) (a : Bytes 22)
    (xs : List (Bytes p.n)) : thash p (prepare pk) a xs = sha2Thash p pk a xs := by
  unfold thash
  split
  · next x =>
    have hm : (bytesToByteArray x).size ≤ 32 := by rw [bytes_size]; omega
    simp [shortHash, sha2Thash, concatBytes, finish_eq hp _ _ _ hm]
  · next x y =>
    split
    · have hm : (bytesToByteArray x ++ bytesToByteArray y).size ≤ 32 := by
        rw [ByteArray.size_append, bytes_size, bytes_size]; omega
      simp [shortHash, finish_eq hp _ _ _ hm, sha2Thash, concatBytes, ‹p.n = 16›]
    · rfl
  · rfl

private theorem prf_eq {n : ℕ} (hn : n ≤ 32) (pk sk : Bytes n) (a : Adrs) :
    prf (prepare pk) sk a = checkedNodeOrZero (sha2PRFChecked pk sk a) := by
  have hm : (bytesToByteArray sk).size ≤ 32 := by rw [bytes_size]; omega
  cases hc : a.isCanonical <;> cases hl : Adrs.Fits 1 a.layer <;> cases ht : Adrs.Fits 8 a.tree <;>
    simp [prf, Adrs.compressSha2Checked, hc, hl, ht, shortHash, finish_eq hn _ _ _ hm,
      sha2PRFChecked, Sha2Address.ofAdrs, checkedNodeOrZero, Except.bind, Bind.bind,
      sha2Prefix256, Sha2Address.bytes, byteArrayPrefixOrZero]

private def prepared (p : Params) : Primitives p where
  PkSeed := Seed p.n
  SkSeed := Bytes p.n
  SkPrf := Bytes p.n
  Y := Bytes p.n
  AdrsKey := Bytes 22
  adrsToKey := sha2AdrsKey
  Thash := thash p
  PRF := prf
  PRFmsg := sha2PRFmsg
  Hmsg r pk root := sha2Hmsg p r pk.bytes root
  yToBytes := id

private instance (p : Params) : DecidableEq (prepared p).Y :=
  inferInstanceAs (DecidableEq (Bytes p.n))

private def seedHom {p : Params} (hp : p.n ≤ 32) :
    (sha2Primitives p).Hom (prepared p) where
  pkSeed := prepare
  skSeed := id
  skPrf := id
  node := id
  map_tl pk a xs := by
    have h (k : Bytes p.n) (ys : List (Bytes p.n)) :
        sha2Thash p k (sha2AdrsKey a) ys = thash p (prepare k) (sha2AdrsKey a) (ys.map id) := by
      rw [List.map_id, thash_eq p hp]
    exact h pk xs
  map_prf pk sk a := (prf_eq hp pk sk a).symm
  map_prfMsg _ _ _ := rfl
  hmsg_map _ _ _ _ := rfl
  yToBytes_map _ := rfl

/-- SLH-DSA SHA2 with the SHA-256 public seed block compressed once per operation. -/
def seedAlgorithms (vp : ValidatedParams) (hp : vp.params.n ≤ 32) :
    GeneralScheme.InternalAlgorithms vp (sha2Primitives vp.params) :=
  (seedHom hp).algorithms id

/-- Preparing the seed preserves key generation, signing and verification. -/
theorem seedAlgorithms_eq (vp : ValidatedParams) (hp : vp.params.n ≤ 32) :
    seedAlgorithms vp hp = GeneralScheme.internalAlgorithms vp (sha2Primitives vp.params) :=
  (seedHom hp).algorithms_eq (fun _ => rfl)

end SLHDSA.Concrete
