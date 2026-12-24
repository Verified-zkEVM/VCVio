/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.ByteModel
public import VCVio.Algorithms.KeccakPrefix
public import HashSig.SLHDSA.Security.RomConformance
public import ToMathlib.Data.ByteArray

/-!
# The single-oracle scheme at SHAKE256 is FIPS 205

`shakeRomScheme vp` of `HashSig.SLHDSA.Security.ByteModel` is SLH-DSA over a random oracle on byte
strings with `m`-byte answers. Answering that oracle by SHAKE256 itself, `shakeAnswer vp x`, the
`m`-byte output of `shake256` on `x`, gives FIPS 205's SHAKE internal algorithms: key generation,
signing and verification are `GeneralScheme.keygenInternal`, `signInternal` and `verifyInternal`
at the SHAKE bundle `shakePrimitives` of `HashSig.SLHDSA.Concrete.FIPS`. Every role reads a
prefix of one `m`-byte answer, which is sound because SHAKE256's outputs are prefixes of one
another at every length. `VCVio.Algorithms.KeccakPrefix` proves this property across arbitrary
rate blocks. The `*_of_le` conformance statements require only `n ≤ m`; the bounded-width
entry points remain available for existing consumers. Every FIPS 205 parameter set satisfies it.

## The right-hand side against NIST vectors

The right-hand side `internalAlg vp (shakePrimitives vp.params)` runs the deterministic
`GeneralScheme.keygenInternal`, `signInternal` and `verifyInternal` after its draws. The
executable `slhdsa_byte_model_tests` (`HashSigTest.SLHDSA.ByteModel`) checks these three against
NIST ACVP-Server SLH-DSA sample records (commit `975de31e`) at SLH-DSA-SHAKE-128f, SHAKE-192f and
SHAKE-256f: per set, one key generation, one deterministic (`opt_rand = PK.seed`) and one hedged
internal-interface signing, and one accepting and one rejecting internal-interface verification.
The case IDs and provenance are in `HashSigTest/SLHDSA/ByteModelVectors/NOTICE.md`. The same
executable runs SHA2-128f and SHA2-192f records through the `approvedPrimitives` SHA-2 bundle,
which is not the right-hand side of the statements here.

## Main statements

* `Keccak.take_toList_data_shake256`: for `n ≤ m < 136`, the `n`-byte SHAKE256 output is the
  first `n` bytes of the `m`-byte one.
* `prefixBytes_shakeAnswer_encode_thash`, `shakeAnswer_encode_hmsg`,
  `prefixBytes_shakeAnswer_encode_prfMsg`: the oracle at each FIPS 205 §11.1 layout is the landed
  SHAKE function of that role, `shakeThash`, `shakeHmsg` and `shakePRFmsg`.
* `shakeThash_toVector_singleton`: the tweakable hash at a `PRF` address applied to `SK.seed` is
  `shakePRF`.
* `unifFwdAnswerImpl_shakeAnswer_compose_encImpl`: answering each typed query by SHAKE256 at its
  encoding is answering it by the SHAKE bundle.
* `romScheme_shakeCore_map_romAnswer`: the three-oracle scheme answered by the SHAKE bundle is
  `internalAlg vp (shakePrimitives vp.params)`.
* `shakeRomScheme_map_shakeAnswer`: **conformance** — `shakeRomScheme vp optRand pkSeedDist` with
  its oracle answered by `shakeAnswer vp` is `internalAlg vp (shakePrimitives vp.params) optRand
  pkSeedDist`, for every `opt_rand` source, deterministic and hedged signing included, and every
  public-seed distribution.
* `shakeRomScheme_map_shakeAnswer_validatedParams`: the same at the parameters of every FIPS 205
  parameter set, without side conditions.

## References

* NIST FIPS 205, §9 (Algorithms 18–20), §11.1 (SLH-DSA using SHAKE).
* NIST FIPS 202, §4 (the sponge construction) and §6.2 (SHAKE256).
-/

public section

open OracleComp OracleSpec VCVio.Algorithms

namespace SLHDSA.Concrete

/-! ## Byte-array bridges -/

/-- A byte array is the packing of its byte list. -/
theorem toByteArray_eq_of_toList_data_eq {l : List Byte} {bs : ByteArray}
    (h : bs.data.toList = l) : l.toByteArray = bs := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [List.toList_data_toByteArray, h]

/-- A fixed-width vector packed as a byte array keeps its bytes. -/
@[simp] theorem toList_data_bytesToByteArray {n : ℕ} (v : Bytes n) :
    (bytesToByteArray v).data.toList = v.toList := rfl

private theorem toList_data_foldl_bytesToByteArray {n : ℕ} (xs : List (Bytes n))
    (acc : ByteArray) :
    (xs.foldl (fun out value => out ++ bytesToByteArray value) acc).data.toList =
      acc.data.toList ++ (xs.map Vector.toList).flatten := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, ByteArray.data_append]

/-- `concatBytes` concatenates the bytes of its nodes in order. -/
@[simp] theorem toList_data_concatBytes {n : ℕ} (xs : List (Bytes n)) :
    (concatBytes xs).data.toList = (xs.map Vector.toList).flatten := by
  rw [concatBytes, toList_data_foldl_bytesToByteArray]
  rfl

/-- Reading the first `k` bytes of a byte array of at least `k` bytes. -/
theorem toList_byteArrayPrefixOrZero_of_le {bs : ByteArray} {k : ℕ} (h : k ≤ bs.size) :
    (byteArrayPrefixOrZero bs k).toList = bs.data.toList.take k := by
  have hraw : (bs.extract 0 k).toList = bs.data.toList.take k := by
    rw [ByteArray.toList_eq_toList_data, ByteArray.data_extract, Array.toList_extract]
    simp
  have hlen : (bs.extract 0 k).toList.length = k := by
    rw [hraw, List.length_take, Array.length_toList, ByteArray.size_data]
    omega
  unfold byteArrayPrefixOrZero byteArrayPrefixChecked
  simp only [decodeExact, hlen, ↓reduceDIte]
  simpa using hraw

namespace Keccak

open VCVio.Algorithms.Keccak

/-- One squeezed block, as a byte list. -/
theorem toList_data_squeeze (s : Array UInt64) (k : ℕ) :
    (squeeze s k).data.toList = List.ofFn fun i : Fin k =>
      ((s[i.val / 8]! >>> ((i.val % 8) * 8).toUInt64) &&& 0xFF).toUInt8 := by
  simp [squeeze]

/-- Below the rate the XOF squeeze is a single block squeeze. -/
theorem toList_data_squeezeXof_of_lt (s : Array UInt64) {k : ℕ} (hk : k < 136) :
    (squeezeXof s 136 k).data.toList = (squeeze s k).data.toList := by
  simp [squeezeXof, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, squeezeFullBlocks]

/-- **Prefix consistency of SHAKE256 below the rate**: for `n ≤ m < 136`, the `n`-byte output is
the first `n` bytes of the `m`-byte output. -/
theorem take_toList_data_shake256 {x : ByteArray} {n m : ℕ} (hnm : n ≤ m) (hm : m < 136) :
    (shake256 x m).data.toList.take n = (shake256 x n).data.toList := by
  simp only [shake256]
  rw [toList_data_squeezeXof_of_lt _ hm, toList_data_squeezeXof_of_lt _ (lt_of_le_of_lt hnm hm),
    toList_data_squeeze, toList_data_squeeze]
  apply List.ext_getElem
  · simp [hnm]
  · intro i h₁ h₂
    simp

end Keccak

/-- A fixed-width read of a SHAKE256 output of exactly that width is the whole output. -/
theorem toList_byteArrayPrefixOrZero_shake256 (x : ByteArray) (k : ℕ) :
    (byteArrayPrefixOrZero (Keccak.shake256 x k) k).toList = (Keccak.shake256 x k).data.toList := by
  rw [toList_byteArrayPrefixOrZero_of_le (by simp), List.take_of_length_le]
  simp

/-- The tweakable hash at a `PRF` address applied to the secret seed is `PRF`: FIPS 205 lays out
both as `PK.seed ‖ ADRS ‖ SK.seed`. -/
theorem shakeThash_toVector_singleton (p : Params) (pkSeed skSeed : Bytes p.n) (a : Adrs) :
    shakeThash p pkSeed a.toVector [skSeed] = shakePRF pkSeed skSeed a := by
  have : bytesToByteArray pkSeed ++ shakeAddressKey a.toVector ++ concatBytes [skSeed] =
      bytesToByteArray pkSeed ++ shakeAddress a ++ bytesToByteArray skSeed := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [ByteArray.data_append, shakeAddressKey, shakeAddress, Adrs.toVector]
  simp only [shakeThash, shakePRF, this]

end SLHDSA.Concrete

namespace SLHDSA.FipsParameterSet

/-- Every FIPS 205 parameter set has its node width at most its digest width. -/
theorem n_le_m (set : FipsParameterSet) :
    set.validatedParams.params.n ≤ set.validatedParams.params.m := by
  cases set <;> decide

/-- Every FIPS 205 parameter set has a node width of at least `16` bytes. -/
theorem sixteen_le_n (set : FipsParameterSet) : 16 ≤ set.validatedParams.params.n := by
  cases set <;> decide

/-- Every FIPS 205 parameter set has its node width at most `32` bytes. -/
theorem n_le_32 (set : FipsParameterSet) : set.validatedParams.params.n ≤ 32 := by
  cases set <;> decide

/-- Every FIPS 205 parameter set has its digest width below the SHAKE256 rate of `136` bytes. -/
theorem m_lt_136 (set : FipsParameterSet) :
    set.validatedParams.params.m < 136 := by
  cases set <;> decide

end SLHDSA.FipsParameterSet

namespace SLHDSA.Security

open Concrete

variable (vp : ValidatedParams)

/-- **SHAKE256 as the byte-string oracle**: the answer at `x` is the `m`-byte output
`SHAKE256(x, 8m)`. -/
@[expose, simps -isSimp] def shakeAnswer : QueryImpl (shakeSpec vp) Id where
  toFun x :=
    byteArrayPrefixOrZero (Keccak.shake256 x.toByteArray vp.params.m) vp.params.m

variable {vp}

/-- The SHAKE256 answer lists the bytes of the `m`-byte output. -/
theorem toList_shakeAnswer (x : List Byte) :
    (shakeAnswer vp x).toList = (Keccak.shake256 x.toByteArray vp.params.m).data.toList :=
  toList_byteArrayPrefixOrZero_shake256 _ _

/-- For arbitrary `n ≤ m`, including multiple SHAKE rate blocks, the first `n` bytes of
the oracle answer are the `n`-byte SHAKE output. -/
theorem toList_prefixBytes_shakeAnswer_of_le (hnm : vp.params.n ≤ vp.params.m)
    (x : List Byte) :
    (prefixBytes vp.params.n (shakeAnswer vp x)).toList =
      (Keccak.shake256 x.toByteArray vp.params.n).data.toList := by
  rw [toList_prefixBytes_of_le hnm, toList_shakeAnswer]
  exact VCVio.Algorithms.Keccak.take_toList_shake256 _ hnm

/-- For `n ≤ m < 136`, the first `n` bytes of the SHAKE256 answer are the `n`-byte output. -/
theorem toList_prefixBytes_shakeAnswer (hnm : vp.params.n ≤ vp.params.m)
    (_hm : vp.params.m < 136) (x : List Byte) :
    (prefixBytes vp.params.n (shakeAnswer vp x)).toList =
      (Keccak.shake256 x.toByteArray vp.params.n).data.toList :=
  toList_prefixBytes_shakeAnswer_of_le hnm x

/-! ## The oracle at each layout -/

private theorem prefixBytes_shakeAnswer_thash (hnm : vp.params.n ≤ vp.params.m)
    (pkSeed : Bytes vp.params.n) (adrsKey : Bytes 32)
    (xs : List (Bytes vp.params.n)) :
    prefixBytes vp.params.n
        (shakeAnswer vp (pkSeed.toList ++ adrsKey.toList ++ (xs.map Vector.toList).flatten)) =
      shakeThash vp.params pkSeed adrsKey xs := by
  apply Vector.toList_inj.mp
  rw [toList_prefixBytes_shakeAnswer_of_le hnm, shakeThash, toList_byteArrayPrefixOrZero_shake256,
    toByteArray_eq_of_toList_data_eq
      (l := pkSeed.toList ++ adrsKey.toList ++ (xs.map Vector.toList).flatten)]
  simp [ByteArray.data_append, shakeAddressKey]

private theorem shakeAnswer_hmsg (r pkSeed pkRoot : Bytes vp.params.n) (msg : List Byte) :
    shakeAnswer vp (r.toList ++ pkSeed.toList ++ pkRoot.toList ++ msg) =
      shakeHmsg vp.params r pkSeed pkRoot msg := by
  rw [shakeAnswer_apply, shakeHmsg,
    toByteArray_eq_of_toList_data_eq (l := r.toList ++ pkSeed.toList ++ pkRoot.toList ++ msg)]
  simp [ByteArray.data_append]

private theorem prefixBytes_shakeAnswer_prfMsg (hnm : vp.params.n ≤ vp.params.m)
    (skPrf optRand : Bytes vp.params.n) (msg : List Byte) :
    prefixBytes vp.params.n (shakeAnswer vp (skPrf.toList ++ optRand.toList ++ msg)) =
      shakePRFmsg skPrf optRand msg := by
  apply Vector.toList_inj.mp
  rw [toList_prefixBytes_shakeAnswer_of_le hnm, shakePRFmsg, toList_byteArrayPrefixOrZero_shake256,
    toByteArray_eq_of_toList_data_eq (l := skPrf.toList ++ optRand.toList ++ msg)]
  simp [ByteArray.data_append]

/-- Per-role SHAKE prefix conformance at arbitrary output widths. -/
theorem prefixBytes_shakeAnswer_encode_thash_of_le (hnm : vp.params.n ≤ vp.params.m)
    (pkSeed : (shakeCore vp).PkSeed) (adrsKey : (shakeCore vp).AdrsKey)
    (xs : List (shakeCore vp).Y) :
    prefixBytes vp.params.n (shakeAnswer vp (encode vp (.inl (.thash pkSeed adrsKey xs)))) =
      shakeThash vp.params pkSeed adrsKey xs :=
  prefixBytes_shakeAnswer_thash hnm pkSeed adrsKey xs

/-- SHAKE conformance at output widths below one rate block. -/
theorem prefixBytes_shakeAnswer_encode_thash (hnm : vp.params.n ≤ vp.params.m)
    (_hm : vp.params.m < 136) (pkSeed : (shakeCore vp).PkSeed) (adrsKey : (shakeCore vp).AdrsKey)
    (xs : List (shakeCore vp).Y) :
    prefixBytes vp.params.n (shakeAnswer vp (encode vp (.inl (.thash pkSeed adrsKey xs)))) =
      shakeThash vp.params pkSeed adrsKey xs :=
  prefixBytes_shakeAnswer_thash hnm pkSeed adrsKey xs

/-- The oracle at the `H_msg` layout is FIPS 205's SHAKE `H_msg`. -/
theorem shakeAnswer_encode_hmsg (r : (shakeCore vp).Y) (pkSeed : (shakeCore vp).PkSeed)
    (pkRoot : (shakeCore vp).Y) (msg : List Byte) :
    shakeAnswer vp (encode vp (.inl (.hmsg r pkSeed pkRoot msg))) =
      shakeHmsg vp.params r pkSeed pkRoot msg :=
  shakeAnswer_hmsg r pkSeed pkRoot msg

/-- Per-role SHAKE prefix conformance at arbitrary output widths. -/
theorem prefixBytes_shakeAnswer_encode_prfMsg_of_le (hnm : vp.params.n ≤ vp.params.m)
    (q : PrfMsgQuery (shakeCore vp).SkPrf (shakeCore vp).Y) :
    prefixBytes vp.params.n (shakeAnswer vp (encode vp (.inr q))) =
      shakePRFmsg (n := vp.params.n) q.skPrf q.optRand q.msg :=
  prefixBytes_shakeAnswer_prfMsg hnm q.skPrf q.optRand q.msg

/-- SHAKE conformance at output widths below one rate block. -/
theorem prefixBytes_shakeAnswer_encode_prfMsg (hnm : vp.params.n ≤ vp.params.m)
    (_hm : vp.params.m < 136) (q : PrfMsgQuery (shakeCore vp).SkPrf (shakeCore vp).Y) :
    prefixBytes vp.params.n (shakeAnswer vp (encode vp (.inr q))) =
      shakePRFmsg (n := vp.params.n) q.skPrf q.optRand q.msg :=
  prefixBytes_shakeAnswer_prfMsg hnm q.skPrf q.optRand q.msg

/-! ## Scheme conformance -/

/-- **The three-oracle scheme at the SHAKE bundle is FIPS 205**: answering the tweakable hash,
`H_msg` and `PRF_msg` of `romScheme` by the landed SHAKE functions gives FIPS 205's SHAKE internal
algorithms. -/
theorem romScheme_shakeCore_map_romAnswer
    (optRand : PublicKeyCore (shakeCore vp) → ProbComp (shakeCore vp).Y)
    (pkSeedDist : ProbComp (shakeCore vp).PkSeed) :
    (romScheme (shakeCore vp) (Equiv.refl _) optRand pkSeedDist).map
        (simulateQ' (unifFwdAnswerImpl (romAnswer (shakePrimitives vp.params)))) =
      internalAlg vp (shakePrimitives vp.params) optRand pkSeedDist :=
  romScheme_map_romAnswer (shakePrimitives vp.params) (Equiv.refl _)
    (fun pkSeed skSeed a _ => shakeThash_toVector_singleton vp.params pkSeed skSeed a)
    optRand pkSeedDist

/-- Single-SHAKE conformance for arbitrary output widths with `n ≤ m`. -/
theorem unifFwdAnswerImpl_shakeAnswer_compose_encImpl_of_le (hnm : vp.params.n ≤ vp.params.m) :
    unifFwdAnswerImpl (shakeAnswer vp) ∘ₛ encImpl vp =
      unifFwdAnswerImpl (romAnswer (shakePrimitives vp.params)) := by
  ext t : 1
  rcases t with n | (q | q)
  · simp [encImpl, unifFwdAnswerImpl, QueryImpl.simulateQ_add_liftM_query_left]
  · cases q with
    | thash pkSeed adrsKey xs =>
        simp only [QueryImpl.apply_compose, encImpl, encHashImpl, unifFwdAnswerImpl,
          QueryImpl.add_apply_inr]
        change prefixBytes vp.params.n <$> (pure _ : ProbComp _) = (pure _ : ProbComp _)
        rw [map_pure]
        exact congrArg pure (prefixBytes_shakeAnswer_encode_thash_of_le hnm pkSeed adrsKey xs)
    | hmsg r pkSeed pkRoot msg =>
        simp only [QueryImpl.apply_compose, encImpl, encHashImpl, unifFwdAnswerImpl,
          QueryImpl.add_apply_inr]
        change (pure _ : ProbComp _) = (pure _ : ProbComp _)
        exact congrArg pure (shakeAnswer_encode_hmsg r pkSeed pkRoot msg)
  · simp only [QueryImpl.apply_compose, encImpl, encHashImpl, unifFwdAnswerImpl,
      QueryImpl.add_apply_inr]
    change prefixBytes vp.params.n <$> (pure _ : ProbComp _) = (pure _ : ProbComp _)
    rw [map_pure]
    exact congrArg pure (prefixBytes_shakeAnswer_encode_prfMsg_of_le hnm q)

/-- SHAKE conformance at output widths below one rate block. -/
theorem unifFwdAnswerImpl_shakeAnswer_compose_encImpl (hnm : vp.params.n ≤ vp.params.m)
    (_hm : vp.params.m < 136) :
    unifFwdAnswerImpl (shakeAnswer vp) ∘ₛ encImpl vp =
      unifFwdAnswerImpl (romAnswer (shakePrimitives vp.params)) :=
  unifFwdAnswerImpl_shakeAnswer_compose_encImpl_of_le hnm

/-- Single-SHAKE conformance for arbitrary output widths with `n ≤ m`. -/
theorem shakeRomScheme_map_shakeAnswer_of_le (hnm : vp.params.n ≤ vp.params.m)
    (optRand : PublicKeyCore (shakeCore vp) → ProbComp (shakeCore vp).Y)
    (pkSeedDist : ProbComp (shakeCore vp).PkSeed) :
    (shakeRomScheme vp optRand pkSeedDist).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer vp))) =
      internalAlg vp (shakePrimitives vp.params) optRand pkSeedDist := by
  rw [← romScheme_shakeCore_map_romAnswer,
    ← unifFwdAnswerImpl_shakeAnswer_compose_encImpl_of_le hnm]
  apply SignatureAlg.ext
  · simp [shakeRomScheme]
  · funext pk sk msg
    simp [shakeRomScheme]
  · funext pk msg sig
    simp [shakeRomScheme]

/-- SHAKE conformance at output widths below one rate block. -/
theorem shakeRomScheme_map_shakeAnswer (hnm : vp.params.n ≤ vp.params.m)
    (_hm : vp.params.m < 136)
    (optRand : PublicKeyCore (shakeCore vp) → ProbComp (shakeCore vp).Y)
    (pkSeedDist : ProbComp (shakeCore vp).PkSeed) :
    (shakeRomScheme vp optRand pkSeedDist).map (simulateQ' (unifFwdAnswerImpl (shakeAnswer vp))) =
      internalAlg vp (shakePrimitives vp.params) optRand pkSeedDist :=
  shakeRomScheme_map_shakeAnswer_of_le hnm optRand pkSeedDist

/-- **Conformance at the FIPS 205 parameter sets.** At the parameters of every approved parameter
set, SLH-DSA over one random oracle on byte strings, with that oracle answered by SHAKE256, is
FIPS 205's SHAKE internal key generation, signing and verification. The statement depends on
`set` only through `set.validatedParams`, and each SHA-2 set has the same parameters as its SHAKE
twin, so at a SHA-2 set it is the statement at that twin: the SHAKE parameter sets are what it
covers. -/
theorem shakeRomScheme_map_shakeAnswer_validatedParams (set : FipsParameterSet)
    (optRand : PublicKeyCore (shakeCore set.validatedParams) →
      ProbComp (shakeCore set.validatedParams).Y)
    (pkSeedDist : ProbComp (shakeCore set.validatedParams).PkSeed) :
    (shakeRomScheme set.validatedParams optRand pkSeedDist).map
        (simulateQ' (unifFwdAnswerImpl (shakeAnswer set.validatedParams))) =
      internalAlg set.validatedParams (shakePrimitives set.validatedParams.params) optRand
        pkSeedDist :=
  shakeRomScheme_map_shakeAnswer set.n_le_m set.m_lt_136 optRand pkSeedDist

end SLHDSA.Security
