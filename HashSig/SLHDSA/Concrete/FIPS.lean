/-
Copyright (c) 2026 Nicolas Consigny, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny, Alexander Hicks
-/

module
public import HashSig.SLHDSA.Primitives
public import VCVio.Algorithms.Sha2
public import VCVio.Algorithms.Keccak
import ToMathlib.Data.ByteArray

/-!
# FIPS 205 SHA2 and SHAKE primitive instantiations

This module implements the six functions `F`, `H`, `T_l`, `PRF`, `PRF_msg`, and `H_msg` for
all twelve approved SLH-DSA parameter sets. SHA2 category 1 uses SHA-256 throughout; SHA2
categories 3 and 5 retain SHA-256 for `F` and `PRF`, and use SHA-512 for `H`, `T_l`, `H_msg`,
and `PRF_msg`. Every SHAKE-family function uses the distinct FIPS SHAKE256 XOF.

SHA2 address compression is exposed through `Sha2Address`, a proof-carrying result of the
rejecting `Adrs.compressSha2Checked` boundary. The checked primitive entry points return errors for
noncanonical or too-wide addresses. The total `Primitives` bundle maps that out-of-domain case to
the all-zero node because the generic construction interface is total, and keys the tweakable hash
of such an address by `sha2FallbackKey`, which is zero except for a tag of the address type in the
type byte; on the stated FIPS address domain it is definitionally the checked grammar.

## References

- NIST FIPS 205, Sections 11.1, 11.2.1, and 11.2.2
- NIST FIPS 180-4 (SHA-256 and SHA-512)
- NIST FIPS 202 (SHAKE256)
- FIPS 198-1 (HMAC) and RFC 8017 Appendix B.2.1 (MGF1)
-/

@[expose] public section


namespace SLHDSA.Concrete

open SLHDSA
open VCVio.Algorithms.Sha2
open VCVio.Algorithms.Keccak

/-! ## Fixed-width byte helpers -/

/-- Convert a fixed-width byte vector without padding or truncation. -/
def bytesToByteArray {n : ℕ} (bytes : Bytes n) : ByteArray := ByteArray.mk bytes.toArray

/-- Take the first `n` bytes and reject a source that is too short. -/
def byteArrayPrefixChecked (bytes : ByteArray) (n : ℕ) : Except CodecError (Bytes n) :=
  decodeExact n (bytes.extract 0 n).toList

/-- `byteArrayPrefixChecked` without the intermediate list, and without a copy when `bytes` has
exactly `n` bytes. -/
def byteArrayPrefixCheckedArray (bytes : ByteArray) (n : ℕ) : Except CodecError (Bytes n) :=
  let bytes := if bytes.size = n then bytes else bytes.extract 0 n
  if h : bytes.size = n then .ok ⟨bytes.data, h⟩ else .error (.invalidLength n bytes.size)

/-- Calls of `byteArrayPrefixChecked` compile as calls of `byteArrayPrefixCheckedArray`. -/
@[csimp] theorem byteArrayPrefixChecked_eq_byteArrayPrefixCheckedArray :
    @byteArrayPrefixChecked = @byteArrayPrefixCheckedArray := by
  funext bytes n
  have h : (if bytes.size = n then bytes else bytes.extract 0 n) = bytes.extract 0 n := by
    split
    · simp [← ‹bytes.size = n›]
    · rfl
  simp only [byteArrayPrefixChecked, byteArrayPrefixCheckedArray, decodeExact, h,
    ByteArray.toList_eq_toList_data, Array.length_toList, Array.toArray_toList]
  rfl

/-- The all-zero fixed-width byte vector. -/
def zeroBytes (n : ℕ) : Bytes n := Vector.replicate n 0

/-- Total, fail-closed projection for abstract interfaces that require a total result. A source
shorter than the requested width maps to the all-zero vector. -/
def byteArrayPrefixOrZero (bytes : ByteArray) (n : ℕ) : Bytes n :=
  match byteArrayPrefixChecked bytes n with
  | .ok value => value
  | .error _ => zeroBytes n

/-- Concatenate fixed-width nodes in list order. -/
def concatBytes {n : ℕ} (values : List (Bytes n)) : ByteArray :=
  values.foldl (fun out value => out ++ bytesToByteArray value) ByteArray.empty

/-- Exactly `n` zero bytes. -/
def zeroByteArray (n : ℕ) : ByteArray := ByteArray.mk (Array.replicate n 0)

/-! ## Checked SHA2 address compression -/

/-- A SHA2 address together with the exact successful result of canonical, narrow 22-byte
compression. A value of this type cannot be constructed for an address rejected by the checked
adapter. -/
structure Sha2Address where
  /-- The underlying address, which the remaining fields require to be canonical, with a
  one-byte layer and an eight-byte tree. -/
  value : Adrs
  canonical : value.isCanonical = true
  layerFits : Adrs.Fits 1 value.layer = true
  treeFits : Adrs.Fits 8 value.tree = true

namespace Sha2Address

/-- Enforce canonicality and the one-byte layer/eight-byte tree bounds before SHA2 hashing. -/
def ofAdrs (address : Adrs) : Except CodecError Sha2Address :=
  if hcanonical : address.isCanonical = true then
    if hlayer : Adrs.Fits 1 address.layer = true then
      if htree : Adrs.Fits 8 address.tree = true then
        .ok ⟨address, hcanonical, hlayer, htree⟩
      else
        .error (.outOfRange 8 address.tree)
    else
      .error (.outOfRange 1 address.layer)
  else
    .error .noncanonicalAddress

/-- The exact 22-byte compressed representation carried by a checked address. -/
def bytes (address : Sha2Address) : Bytes 22 :=
  ⟨address.value.compressSha2.toArray, by simp⟩

/-- The proof-carrying adapter agrees exactly with the checked compression operation. -/
theorem compressSha2Checked_eq (address : Sha2Address) :
    address.value.compressSha2Checked = .ok address.bytes := by
  simp [Adrs.compressSha2Checked, address.canonical, address.layerFits, address.treeFits, bytes]

/-- The proof-carrying adapter's bytes are the canonical compressed serialization. -/
@[simp] theorem bytes_toList (address : Sha2Address) :
    address.bytes.toList = address.value.compressSha2 := by
  simp [bytes]

end Sha2Address

/-! ## SHA2 family -/

/-- FIPS's SHA2 prefix for `F` and `PRF`, which always use the SHA-256 block width. -/
def sha2Prefix256Key {n : ℕ} (pkSeed : Bytes n) (address : Bytes 22) : ByteArray :=
  bytesToByteArray pkSeed ++ zeroByteArray (64 - n) ++ bytesToByteArray address

/-- SHA-256 prefix from a proof-carrying structural address. -/
def sha2Prefix256 {n : ℕ} (pkSeed : Bytes n) (address : Sha2Address) : ByteArray :=
  sha2Prefix256Key pkSeed address.bytes

/-- FIPS's SHA2 prefix for category-3/5 `H` and `T_l`, using the SHA-512 block width. -/
def sha2Prefix512Key {n : ℕ} (pkSeed : Bytes n) (address : Bytes 22) : ByteArray :=
  bytesToByteArray pkSeed ++ zeroByteArray (128 - n) ++ bytesToByteArray address

/-- SHA-512 prefix from a proof-carrying structural address. -/
def sha2Prefix512 {n : ℕ} (pkSeed : Bytes n) (address : Sha2Address) : ByteArray :=
  sha2Prefix512Key pkSeed address.bytes

/-- Exact checked SHA2 `F` grammar. -/
def sha2FChecked {n : ℕ} (pkSeed : Bytes n) (address : Adrs) (message : Bytes n) :
    Except CodecError (Bytes n) := do
  let checked ← Sha2Address.ofAdrs address
  byteArrayPrefixChecked
    (sha256 (sha2Prefix256 pkSeed checked ++ bytesToByteArray message)) n

/-- Exact checked SHA2 `PRF` grammar. -/
def sha2PRFChecked {n : ℕ} (pkSeed skSeed : Bytes n) (address : Adrs) :
    Except CodecError (Bytes n) := do
  let checked ← Sha2Address.ofAdrs address
  byteArrayPrefixChecked
    (sha256 (sha2Prefix256 pkSeed checked ++ bytesToByteArray skSeed)) n

/-- Exact checked SHA2 `H` grammar, selecting SHA-256 only for `n = 16`. -/
def sha2HChecked {n : ℕ} (pkSeed : Bytes n) (address : Adrs) (left right : Bytes n) :
    Except CodecError (Bytes n) := do
  let checked ← Sha2Address.ofAdrs address
  let message := bytesToByteArray left ++ bytesToByteArray right
  if n = 16 then
    byteArrayPrefixChecked (sha256 (sha2Prefix256 pkSeed checked ++ message)) n
  else
    byteArrayPrefixChecked (sha512 (sha2Prefix512 pkSeed checked ++ message)) n

/-- Exact checked SHA2 `T_l` grammar, selecting SHA-256 only for `n = 16`. -/
def sha2TlChecked {n : ℕ} (pkSeed : Bytes n) (address : Adrs) (message : List (Bytes n)) :
    Except CodecError (Bytes n) := do
  let checked ← Sha2Address.ofAdrs address
  if n = 16 then
    byteArrayPrefixChecked (sha256 (sha2Prefix256 pkSeed checked ++ concatBytes message)) n
  else
    byteArrayPrefixChecked (sha512 (sha2Prefix512 pkSeed checked ++ concatBytes message)) n

/-- SHA2 `PRF_msg`: HMAC-SHA-256 at `n = 16`, HMAC-SHA-512 otherwise. -/
def sha2PRFmsg {n : ℕ} (skPrf optRand : Bytes n) (message : List Byte) : Bytes n :=
  let input := bytesToByteArray optRand ++ ByteArray.mk message.toArray
  if n = 16 then
    byteArrayPrefixOrZero (hmacSha256 (bytesToByteArray skPrf) input) n
  else
    byteArrayPrefixOrZero (hmacSha512 (bytesToByteArray skPrf) input) n

/-- SHA2 `H_msg`: MGF1-SHA-256 at `n = 16`, MGF1-SHA-512 otherwise. -/
def sha2Hmsg (p : Params) (randomizer pkSeed pkRoot : Bytes p.n)
    (message : List Byte) : Bytes p.m :=
  let input := bytesToByteArray randomizer ++ bytesToByteArray pkSeed ++
    bytesToByteArray pkRoot ++ ByteArray.mk message.toArray
  if p.n = 16 then
    let inner := sha256 input
    byteArrayPrefixOrZero (mgf1Sha256 (bytesToByteArray randomizer ++
      bytesToByteArray pkSeed ++ inner) p.m) p.m
  else
    let inner := sha512 input
    byteArrayPrefixOrZero (mgf1Sha512 (bytesToByteArray randomizer ++
      bytesToByteArray pkSeed ++ inner) p.m) p.m

/-- Convert the checked SHA2 operation to the total primitive interface. Invalid
addresses cannot be FIPS inputs and map to the all-zero node rather than being silently
truncated. The all-zero node is itself a possible honest digest, so this fallback aliases a
legitimate value rather than flagging one; arguments about the error branch must exclude it
through the checked entry points, not by inspecting the output. -/
def checkedNodeOrZero {n : ℕ} (result : Except CodecError (Bytes n)) : Bytes n :=
  match result with
  | .ok value => value
  | .error _ => zeroBytes n

/-- The SHA2 address key of an address outside the checked `ADRSc` domain: the all-zero 22-byte
string except at offset `9`, the type byte of `ADRSc`, which is `7` for an address type at most `4`
and `8` otherwise.  Neither `7` nor `8` is a FIPS 205 address type code, so this is the key of no
checked-domain address (`sha2AdrsKey_ne_sha2FallbackKey`), and it keeps the hash-target types (at
most `4`) apart from the secret-key types (`5` and `6`), which makes the SHA2 bundles key-separated
at every address (`keySeparated_sha2Primitives`). -/
def sha2FallbackKey (type : ℕ) : Bytes 22 :=
  (zeroBytes 22).set 9 (if type ≤ 4 then 7 else 8)

/-- Canonical SHA2 address key for the total abstract interface. On the checked domain it is the
compressed address `ADRSc`; outside it, where FIPS 205 never evaluates `ADRSc`, it is the
type-tagged `sha2FallbackKey`.

The fallback still sends distinct out-of-domain addresses of one type class to one key, so
injectivity arguments must carry the `isCanonical`/`Fits` domain hypotheses of
`sha2AdrsKey_injective_of_domain`. -/
def sha2AdrsKey (address : Adrs) : Bytes 22 :=
  match address.compressSha2Checked with
  | .ok value => value
  | .error _ => sha2FallbackKey address.type

/-- Wherever the checked compression succeeds, the key is the value it returns. -/
theorem sha2AdrsKey_eq_of_compressSha2Checked_eq_ok {address : Adrs} {value : Bytes 22}
    (h : address.compressSha2Checked = .ok value) : sha2AdrsKey address = value := by
  simp [sha2AdrsKey, h]

/-- Wherever the checked compression rejects, the key is the type-tagged fallback. -/
theorem sha2AdrsKey_eq_sha2FallbackKey_of_compressSha2Checked_eq_error {address : Adrs}
    {error : CodecError} (h : address.compressSha2Checked = .error error) :
    sha2AdrsKey address = sha2FallbackKey address.type := by
  simp [sha2AdrsKey, h]

/-- On the checked SHA-2 address domain, the total primitive key is exactly `ADRSc`; the fallback
is unreachable. -/
theorem sha2AdrsKey_eq_compressed (address : Adrs)
    (hcanonical : address.isCanonical = true)
    (hlayer : Adrs.Fits 1 address.layer = true)
    (htree : Adrs.Fits 8 address.tree = true) :
    sha2AdrsKey address = ⟨address.compressSha2.toArray, by simp⟩ := by
  simp [sha2AdrsKey, Adrs.compressSha2Checked, hcanonical, hlayer, htree]

/-- The total SHA-2 primitive address key is injective between two checked-domain addresses.
`ADRSc` compresses the full four-byte ADRS type field into one byte, and canonicality supplies both
that bound and the three four-byte word bounds, so the checked domain is exactly the three
conditions of `Sha2Address`. -/
theorem sha2AdrsKey_injective_of_domain {a b : Adrs}
    (haCanonical : a.isCanonical = true) (haLayer : Adrs.Fits 1 a.layer = true)
    (haTree : Adrs.Fits 8 a.tree = true)
    (hbCanonical : b.isCanonical = true) (hbLayer : Adrs.Fits 1 b.layer = true)
    (hbTree : Adrs.Fits 8 b.tree = true)
    (hkey : sha2AdrsKey a = sha2AdrsKey b) : a = b := by
  have haType := Adrs.fits_one_type_of_isCanonical haCanonical
  have hbType := Adrs.fits_one_type_of_isCanonical hbCanonical
  rcases Adrs.fits_of_isCanonical a haCanonical with
    ⟨_, _, _, haWord1, haWord2, haWord3⟩
  rcases Adrs.fits_of_isCanonical b hbCanonical with
    ⟨_, _, _, hbWord1, hbWord2, hbWord3⟩
  rw [sha2AdrsKey_eq_compressed a haCanonical haLayer haTree,
    sha2AdrsKey_eq_compressed b hbCanonical hbLayer hbTree] at hkey
  apply Adrs.compressSha2_injective_of_fits haLayer haTree haType haWord1 haWord2 haWord3
    hbLayer hbTree hbType hbWord1 hbWord2 hbWord3
  exact congrArg Vector.toList hkey

/-- The single variable-arity SHA2 tweakable-hash collection. FIPS 205 uses SHA-256 for the
singleton `F` view in every category; larger arities use SHA-256 at `n = 16` and SHA-512 at
`n = 24, 32`.

Caution: a singleton application of the `Tl` field at `n = 24, 32` therefore computes `F`'s
SHA-256 / `64 − n` padding formula, not the SHA-512 / `128 − n` form §11.2.2 prescribes for
`T_1`. The scheme never takes that branch — every FIPS `Tl` call has arity `len ≥ 35` or
`k ≥ 14`, and `H` always has arity 2 — so singleton `Tl` at those widths is outside this
bundle's FIPS contract. -/
def sha2Thash (p : Params) (pkSeed : Bytes p.n) (address : Bytes 22)
    (messages : List (Bytes p.n)) : Bytes p.n :=
  let payload := concatBytes messages
  if messages.length = 1 then
    byteArrayPrefixOrZero (sha256 (sha2Prefix256Key pkSeed address ++ payload)) p.n
  else if p.n = 16 then
    byteArrayPrefixOrZero (sha256 (sha2Prefix256Key pkSeed address ++ payload)) p.n
  else
    byteArrayPrefixOrZero (sha512 (sha2Prefix512Key pkSeed address ++ payload)) p.n

/-- The SHA2 primitive bundle at byte width `p.n`. FIPS-approved callers select it through
`approvedPrimitives`; checked-domain theorems establish that reachable construction addresses do
not take the out-of-domain fallbacks. -/
def sha2Primitives (p : Params) : Primitives p where
  PkSeed := Bytes p.n
  SkSeed := Bytes p.n
  SkPrf := Bytes p.n
  Y := Bytes p.n
  AdrsKey := Bytes 22
  adrsToKey := sha2AdrsKey
  Thash := sha2Thash p
  PRF := fun pkSeed skSeed address => checkedNodeOrZero (sha2PRFChecked pkSeed skSeed address)
  PRFmsg := sha2PRFmsg
  Hmsg := sha2Hmsg p
  yToBytes := id

/-! ## SHAKE family -/

/-- Full 32-byte ADRS serialization used by every SHAKE primitive. -/
def shakeAddress (address : Adrs) : ByteArray := ByteArray.mk address.toBytes.toArray

/-- Encode the SHAKE address directly from its 32-bit words. -/
def shakeAddressWords (address : Adrs) : ByteArray := ByteArray.mk address.toWordBytes

/-- Calls of `shakeAddress` compile as calls of `shakeAddressWords`. -/
@[csimp] theorem shakeAddress_eq_shakeAddressWords : @shakeAddress = @shakeAddressWords := by
  funext address
  rw [shakeAddress, shakeAddressWords, Adrs.toArray_toBytes]

/-- SHAKE address payload from the canonical fixed-width key. -/
def shakeAddressKey (address : Bytes 32) : ByteArray := bytesToByteArray address

/-- SHAKE-family `F`. -/
def shakeF {n : ℕ} (pkSeed : Bytes n) (address : Adrs) (message : Bytes n) : Bytes n :=
  byteArrayPrefixOrZero (shake256 (bytesToByteArray pkSeed ++ shakeAddress address ++
    bytesToByteArray message) n) n

/-- SHAKE-family `H`. -/
def shakeH {n : ℕ} (pkSeed : Bytes n) (address : Adrs) (left right : Bytes n) : Bytes n :=
  byteArrayPrefixOrZero (shake256 (bytesToByteArray pkSeed ++ shakeAddress address ++
    bytesToByteArray left ++ bytesToByteArray right) n) n

/-- SHAKE-family `T_l`. -/
def shakeTl {n : ℕ} (pkSeed : Bytes n) (address : Adrs) (message : List (Bytes n)) : Bytes n :=
  byteArrayPrefixOrZero (shake256 (bytesToByteArray pkSeed ++ shakeAddress address ++
    concatBytes message) n) n

/-- SHAKE-family `PRF`. -/
def shakePRF {n : ℕ} (pkSeed skSeed : Bytes n) (address : Adrs) : Bytes n :=
  byteArrayPrefixOrZero (shake256 (bytesToByteArray pkSeed ++ shakeAddress address ++
    bytesToByteArray skSeed) n) n

/-- SHAKE-family `PRF_msg`. -/
def shakePRFmsg {n : ℕ} (skPrf optRand : Bytes n) (message : List Byte) : Bytes n :=
  byteArrayPrefixOrZero (shake256 (bytesToByteArray skPrf ++ bytesToByteArray optRand ++
    ByteArray.mk message.toArray) n) n

/-- SHAKE-family `H_msg`. -/
def shakeHmsg (p : Params) (randomizer pkSeed pkRoot : Bytes p.n)
    (message : List Byte) : Bytes p.m :=
  byteArrayPrefixOrZero (shake256 (bytesToByteArray randomizer ++ bytesToByteArray pkSeed ++
    bytesToByteArray pkRoot ++ ByteArray.mk message.toArray) p.m) p.m

/-- The single variable-arity SHAKE256 tweakable-hash collection. -/
def shakeThash (p : Params) (pkSeed : Bytes p.n) (address : Bytes 32)
    (messages : List (Bytes p.n)) : Bytes p.n :=
  byteArrayPrefixOrZero (shake256 (bytesToByteArray pkSeed ++ shakeAddressKey address ++
    concatBytes messages) p.n) p.n

/-- The SHAKE256 primitive bundle at byte width `p.n`. -/
def shakePrimitives (p : Params) : Primitives p where
  PkSeed := Bytes p.n
  SkSeed := Bytes p.n
  SkPrf := Bytes p.n
  Y := Bytes p.n
  AdrsKey := Bytes 32
  adrsToKey := Adrs.toVector
  Thash := shakeThash p
  PRF := shakePRF
  PRFmsg := shakePRFmsg
  Hmsg := shakeHmsg p
  yToBytes := id

/-! ### Carrier instances of the SHAKE bundle

Every carrier of `shakePrimitives p` is a byte vector, but instance synthesis does not unfold the
structure projections, so the instances are supplied explicitly. -/

instance (p : Params) : SampleableType (shakePrimitives p).PkSeed :=
  inferInstanceAs (SampleableType (Bytes p.n))
instance (p : Params) : SampleableType (shakePrimitives p).SkSeed :=
  inferInstanceAs (SampleableType (Bytes p.n))
instance (p : Params) : SampleableType (shakePrimitives p).SkPrf :=
  inferInstanceAs (SampleableType (Bytes p.n))
instance (p : Params) : SampleableType (shakePrimitives p).Y :=
  inferInstanceAs (SampleableType (Bytes p.n))
instance (p : Params) : DecidableEq (shakePrimitives p).PkSeed :=
  inferInstanceAs (DecidableEq (Bytes p.n))
instance (p : Params) : DecidableEq (shakePrimitives p).SkPrf :=
  inferInstanceAs (DecidableEq (Bytes p.n))
instance (p : Params) : DecidableEq (shakePrimitives p).Y :=
  inferInstanceAs (DecidableEq (Bytes p.n))
instance (p : Params) : DecidableEq (shakePrimitives p).AdrsKey :=
  inferInstanceAs (DecidableEq (Bytes 32))

/-! ### Carrier instances of the FIPS SHA-2 bundle

Every carrier of `sha2Primitives p` is a byte vector, its oracle key the twenty-two byte `ADRSc`,
and as for the SHAKE bundle the instances are supplied explicitly. -/

instance (p : Params) : SampleableType (sha2Primitives p).PkSeed :=
  inferInstanceAs (SampleableType (Bytes p.n))
instance (p : Params) : SampleableType (sha2Primitives p).SkSeed :=
  inferInstanceAs (SampleableType (Bytes p.n))
instance (p : Params) : SampleableType (sha2Primitives p).SkPrf :=
  inferInstanceAs (SampleableType (Bytes p.n))
instance (p : Params) : SampleableType (sha2Primitives p).Y :=
  inferInstanceAs (SampleableType (Bytes p.n))
instance (p : Params) : DecidableEq (sha2Primitives p).PkSeed :=
  inferInstanceAs (DecidableEq (Bytes p.n))
instance (p : Params) : DecidableEq (sha2Primitives p).SkPrf :=
  inferInstanceAs (DecidableEq (Bytes p.n))
instance (p : Params) : DecidableEq (sha2Primitives p).Y :=
  inferInstanceAs (DecidableEq (Bytes p.n))
instance (p : Params) : DecidableEq (sha2Primitives p).AdrsKey :=
  inferInstanceAs (DecidableEq (Bytes 22))

/-! ### Node counts -/

/-- The node type of the SHAKE bundle has `256 ^ n` elements. -/
theorem natCard_shakePrimitives_y (p : Params) :
    Nat.card (shakePrimitives p).core.Y = 256 ^ p.n := by
  change Nat.card (Vector UInt8 p.n) = 256 ^ p.n
  rw [Nat.card_congr (arrayVectorEquivFin UInt8 p.n), Nat.card_fun, Nat.card_eq_fintype_card,
    ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  norm_num

/-- The node type of the FIPS SHA-2 bundle has `256 ^ n` elements. -/
theorem natCard_sha2Primitives_y (p : Params) :
    Nat.card (sha2Primitives p).core.Y = 256 ^ p.n :=
  natCard_shakePrimitives_y p

/-! ## All approved profiles and byte coherence -/

/-- Select the exact FIPS primitive family for one of the twelve approved parameter names. -/
def approvedPrimitives (set : FipsParameterSet) : Primitives set.params :=
  match set.hashFamily with
  | .sha2 => sha2Primitives set.params
  | .shake => shakePrimitives set.params

instance (set : FipsParameterSet) : DecidableEq (approvedPrimitives set).Y := by
  cases set <;> exact inferInstanceAs (DecidableEq (Bytes _))

/-- Fixed-width byte nodes satisfy the abstract representation-coherence boundary. -/
theorem sha2Primitives_byteLaws (p : Params) : (sha2Primitives p).core.ByteLaws :=
  ⟨fun _ _ h => h⟩

/-- Fixed-width byte nodes satisfy the abstract representation-coherence boundary. -/
theorem shakePrimitives_byteLaws (p : Params) : (shakePrimitives p).core.ByteLaws :=
  ⟨fun _ _ h => h⟩

/-- Every approved SHA2/SHAKE bundle satisfies byte coherence. -/
theorem approvedPrimitives_byteLaws (set : FipsParameterSet) :
    (approvedPrimitives set).core.ByteLaws := by
  cases set <;> exact ⟨fun _ _ h => h⟩

/-! ## Deterministic-variant randomizer pinning

FIPS 205 Algorithm 19 line 2 fixes the deterministic signing variants' hedging input to
`opt_rand = PK.seed`.  The abstract primitive interface deliberately keeps `PkSeed` and `Y`
independent, so the normative pin is expressed here, where both carriers of every approved
family are concrete `n`-byte vectors and the conversion is the identity. -/

/-- FIPS 205 Algorithm 19 line 2 for the SHA2 family: the deterministic variant's `opt_rand`
is exactly `PK.seed`.  Both carriers are `Bytes p.n`, so the conversion is the identity. -/
def sha2RandomizerOfPkSeed (p : Params) :
    (sha2Primitives p).PkSeed → (sha2Primitives p).Y := id

/-- FIPS 205 Algorithm 19 line 2 for the SHAKE family: the deterministic variant's `opt_rand`
is exactly `PK.seed`.  Both carriers are `Bytes p.n`, so the conversion is the identity. -/
def shakeRandomizerOfPkSeed (p : Params) :
    (shakePrimitives p).PkSeed → (shakePrimitives p).Y := id

/-- The SHA2 pinned randomizer's byte encoding is exactly the public-seed bytes. -/
@[simp] theorem yToBytes_sha2RandomizerOfPkSeed (p : Params)
    (seed : (sha2Primitives p).PkSeed) :
    (sha2Primitives p).yToBytes (sha2RandomizerOfPkSeed p seed) = seed := rfl

/-- The SHAKE pinned randomizer's byte encoding is exactly the public-seed bytes. -/
@[simp] theorem yToBytes_shakeRandomizerOfPkSeed (p : Params)
    (seed : (shakePrimitives p).PkSeed) :
    (shakePrimitives p).yToBytes (shakeRandomizerOfPkSeed p seed) = seed := rfl

/-- Set-level FIPS 205 Algorithm 19 line 2 dispatch: the canonical `opt_rand = PK.seed`
conversion for each of the twelve approved parameter sets, in the exact primitive family
selected by `approvedPrimitives`.  FIPS-conforming deterministic signing must pass this
conversion (or use an entry point that already does). -/
def approvedRandomizerOfPkSeed :
    (set : FipsParameterSet) → (approvedPrimitives set).PkSeed → (approvedPrimitives set).Y
  | .SLHDSA_SHA2_128s | .SLHDSA_SHA2_128f | .SLHDSA_SHA2_192s | .SLHDSA_SHA2_192f
  | .SLHDSA_SHA2_256s | .SLHDSA_SHA2_256f => sha2RandomizerOfPkSeed _
  | .SLHDSA_SHAKE_128s | .SLHDSA_SHAKE_128f | .SLHDSA_SHAKE_192s | .SLHDSA_SHAKE_192f
  | .SLHDSA_SHAKE_256s | .SLHDSA_SHAKE_256f => shakeRandomizerOfPkSeed _

/-- Set-level binding of FIPS 205 Algorithm 19 line 2: for every approved parameter set the
pinned deterministic randomizer *is* the public seed.  The equality is heterogeneous because
the seed and node carriers coincide only after the family dispatch reduces; the per-family
`@[simp]` byte-encoding lemmas state the homogeneous form. -/
theorem approvedRandomizerOfPkSeed_heq (set : FipsParameterSet)
    (seed : (approvedPrimitives set).PkSeed) :
    HEq (approvedRandomizerOfPkSeed set seed) seed := by
  cases set <;> rfl

end SLHDSA.Concrete
