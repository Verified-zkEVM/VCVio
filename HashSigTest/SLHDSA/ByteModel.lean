/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Security.ByteConformance
public import HashSig.SLHDSA.Concrete.Prehash
public import HashSig.SLHDSA.Concrete.Codec
public import HashSig.SLHDSA.External.Wire
public import Lean.Data.Json.Parser

/-!
# SLH-DSA over a single SHAKE256 oracle and NIST ACVP records, checked

`HashSig.SLHDSA.Security.ByteModel` states SLH-DSA over one random oracle on byte strings, and
`HashSig.SLHDSA.Security.ByteConformance` identifies it, with the oracle answered by SHAKE256,
with FIPS 205's SHAKE internal algorithms. This file checks both at concrete parameter sets. Its
executable also runs NIST ACVP internal-interface records against the approved SHAKE and SHA-2
primitive bundles. `scripts/run-slh-dsa-acvp.py` supplies all three interfaces from the
digest-checked NIST corpus to `--corpus SET COUNT`, one JSON record per line.

* **Conformance at the shipped sets, both signing modes.** At SLH-DSA-SHAKE-128s with
  deterministic signing (`opt_rand = PK.seed`) and at SLH-DSA-SHAKE-256f with hedged signing
  (`opt_rand` uniform), the single-oracle scheme answered by SHAKE256 is `internalAlg` at the
  SHAKE bundle; key generation, signing and verification are restated one by one.
* **The per-role equations evaluate**, in the `slhdsa_byte_model_tests` executable. At 128s the
  `n`-byte prefix of the SHAKE256 answer at the tweakable-hash and `PRF_msg` layouts, and the
  whole answer at the `H_msg` layout (with `R ≠ PK.root`), equal the landed `shakeThash`,
  `shakePRFmsg` and `shakeHmsg` on concrete inputs; the same answer at a layout with `PK.seed` and
  `ADRS` swapped, or with `R` and `PK.root` swapped, does not (negative controls). Prefix
  consistency evaluates at the 256s widths `n = 32`, `m = 47`.
* **Approved SHAKE and SHA-2 implementations against NIST vectors.** The same executable runs
  five internal-interface ACVP records per set at SHAKE-128f, SHAKE-192f, SHAKE-256f, SHA2-128f
  and SHA2-192f, through `approvedPrimitives` and `approvedWireCodec`, so the SHA-2 sets run the
  FIPS 205 §11.2 bundle `sha2Primitives`. Each fixture checks both generated keys, exact
  deterministic and hedged signature bytes, and one accepting and one rejecting verification of a
  full-length signature. Each record is checked through both compiled forms of the internal
  algorithms (`compiledForms`). A perturbed `SK.seed` is a negative control for key generation. The
  record IDs and source digests are in `ByteModelVectors/`. Only the SHAKE cases exercise the
  concrete side of the single-oracle conformance theorem. A fixture must declare
  `schema_version` 1, and each byte field must be an even number of hexadecimal digits: anything
  else stops the executable with an error naming the file, record and field, and the executable
  checks those rejections on malformed values.
* **The oracle does not separate roles.** A tweakable-hash string and a `PRF_msg` string can be the
  same bytes, so the two queries are one oracle point (`encode_thash_eq_encode_prfMsg`): the model
  is a single function, as FIPS 205's SHAKE instantiation is, unlike the three-oracle model of
  `HashSig.SLHDSA.Security.Target`.
* **Layout shapes**: the `F`, `H_msg` and `PRF_msg` strings at 128s have `64`, `48 + |M|` and
  `32 + |M|` bytes; every encoded query at a FIPS 205 parameter set has at least `2n` bytes; zero
  padding of `bytesOfList`.
-/

public section

open OracleComp OracleSpec SignatureAlg VCVio.Algorithms

namespace SLHDSA.ByteModelTest

open Concrete Security

/-- SLH-DSA-SHAKE-128s. -/
abbrev vp128s : ValidatedParams := FipsParameterSet.validatedParams .SLHDSA_SHAKE_128s

/-- SLH-DSA-SHAKE-256f. -/
abbrev vp256f : ValidatedParams := FipsParameterSet.validatedParams .SLHDSA_SHAKE_256f

/-- Deterministic signing (FIPS 205 Algorithm 19 line 2): `opt_rand = PK.seed`. -/
def deterministicRandomizer (vp : ValidatedParams) :
    PublicKeyCore (shakeCore vp) → ProbComp (shakeCore vp).Y :=
  fun pk => pure (shakeRandomizerOfPkSeed vp.params pk.pkSeed)

/-- Hedged signing: `opt_rand` uniform. -/
noncomputable def hedgedRandomizer (vp : ValidatedParams) :
    PublicKeyCore (shakeCore vp) → ProbComp (shakeCore vp).Y :=
  fun _ => $ᵗ (shakeCore vp).Y

/-! ## Conformance at the shipped sets -/

/-- Deterministic SLH-DSA-SHAKE-128s over the single oracle, answered by SHAKE256, is FIPS 205. -/
example :
    (shakeRomScheme vp128s (deterministicRandomizer vp128s) ($ᵗ (shakeCore vp128s).PkSeed)).map
        (simulateQ' (unifFwdAnswerImpl (shakeAnswer vp128s))) =
      internalAlg vp128s (shakePrimitives vp128s.params) (deterministicRandomizer vp128s)
        ($ᵗ (shakeCore vp128s).PkSeed) :=
  shakeRomScheme_map_shakeAnswer_validatedParams .SLHDSA_SHAKE_128s _ _

/-- Hedged SLH-DSA-SHAKE-256f over the single oracle, answered by SHAKE256, is FIPS 205. -/
example :
    (shakeRomScheme vp256f (hedgedRandomizer vp256f) ($ᵗ (shakeCore vp256f).PkSeed)).map
        (simulateQ' (unifFwdAnswerImpl (shakeAnswer vp256f))) =
      internalAlg vp256f (shakePrimitives vp256f.params) (hedgedRandomizer vp256f)
        ($ᵗ (shakeCore vp256f).PkSeed) :=
  shakeRomScheme_map_shakeAnswer_validatedParams .SLHDSA_SHAKE_256f _ _

section Components

variable (pkSeedDist : ProbComp (shakeCore vp128s).PkSeed)

private theorem conformance128s :
    (shakeRomScheme vp128s (deterministicRandomizer vp128s) pkSeedDist).map
        (simulateQ' (unifFwdAnswerImpl (shakeAnswer vp128s))) =
      internalAlg vp128s (shakePrimitives vp128s.params) (deterministicRandomizer vp128s)
        pkSeedDist :=
  shakeRomScheme_map_shakeAnswer_validatedParams .SLHDSA_SHAKE_128s _ _

/-- Key generation answered by SHAKE256 is `slh_keygen_internal` at freshly drawn seeds. -/
example :
    simulateQ (unifFwdAnswerImpl (shakeAnswer vp128s))
        (shakeRomScheme vp128s (deterministicRandomizer vp128s) pkSeedDist).keygen =
      (do
        let pkSeed ← pkSeedDist
        let skSeed ← $ᵗ (shakePrimitives vp128s.params).SkSeed
        let skPrf ← $ᵗ (shakePrimitives vp128s.params).SkPrf
        pure (GeneralScheme.keygenInternal vp128s (shakePrimitives vp128s.params) skSeed skPrf
          pkSeed)) :=
  congrArg SignatureAlg.keygen (conformance128s pkSeedDist)

/-- Deterministic signing answered by SHAKE256 is `slh_sign_internal` at `opt_rand = PK.seed`. -/
example (pk : PublicKeyCore (shakeCore vp128s)) (sk : SecretKeyCore (shakeCore vp128s))
    (msg : List Byte) :
    simulateQ (unifFwdAnswerImpl (shakeAnswer vp128s))
        ((shakeRomScheme vp128s (deterministicRandomizer vp128s) pkSeedDist).sign pk sk msg) =
      pure (GeneralScheme.signInternal vp128s (shakePrimitives vp128s.params) msg sk
        pk.pkSeed) := by
  refine (congrArg (fun A => A.sign pk sk msg) (conformance128s pkSeedDist)).trans ?_
  simp only [internalAlg, deterministicRandomizer, shakeRandomizerOfPkSeed, id]
  rfl

/-- Verification answered by SHAKE256 is `slh_verify_internal`. -/
example (pk : PublicKeyCore (shakeCore vp128s)) (msg : List Byte)
    (sig : GeneralScheme.SignatureCore vp128s (shakeCore vp128s)) :
    simulateQ (unifFwdAnswerImpl (shakeAnswer vp128s))
        ((shakeRomScheme vp128s (deterministicRandomizer vp128s) pkSeedDist).verify pk msg sig) =
      pure (GeneralScheme.verifyInternal vp128s (shakePrimitives vp128s.params) msg sig pk) :=
  congrArg (fun A => A.verify pk msg sig) (conformance128s pkSeedDist)

end Components

/-! ## The per-role equations, evaluated -/

/-- A fixed 16-byte value. -/
def seed16 : Bytes 16 := Vector.ofFn fun i => (i.val * 7 + 3).toUInt8

/-- A second fixed 16-byte value. -/
def node16 : Bytes 16 := Vector.ofFn fun i => (i.val * 13 + 1).toUInt8

/-- A third fixed 16-byte value. -/
def root16 : Bytes 16 := Vector.ofFn fun i => (i.val * 5 + 11).toUInt8

/-- A WOTS+ hash address. -/
def adrs : Adrs := ((Adrs.zero.setLayerAddress 2).setTreeAddress 5).setTypeAndClear .wotsHash

def ensure (label : String) (condition : Bool) : IO Unit :=
  unless condition do
    throw (IO.userError s!"byte-model check failed: {label}")

/-- The SHAKE256 answer at each layout, read at the role's width, against the landed SHAKE
function of that role, with a layout-order negative control and prefix consistency. -/
def checkRoles : IO Unit := do
  ensure "F at 128s is shakeThash"
    (prefixBytes 16 (shakeAnswer vp128s (encode vp128s (.inl (.thash seed16 adrs.toVector
      [node16])))) == shakeThash vp128s.params seed16 adrs.toVector [node16])
  ensure "H_msg at 128s is shakeHmsg"
    (shakeHmsg vp128s.params node16 seed16 node16 [1, 2, 3] ==
      shakeAnswer vp128s (encode vp128s (.inl (.hmsg node16 seed16 node16 [1, 2, 3]))))
  ensure "H_msg at 128s is shakeHmsg, R ≠ PK.root"
    (shakeHmsg vp128s.params node16 seed16 root16 [1, 2, 3] ==
      shakeAnswer vp128s (encode vp128s (.inl (.hmsg node16 seed16 root16 [1, 2, 3]))))
  ensure "R and PK.root swapped is not H_msg"
    (shakeHmsg vp128s.params node16 seed16 root16 [1, 2, 3] !=
      shakeAnswer vp128s (encode vp128s (.inl (.hmsg root16 seed16 node16 [1, 2, 3]))))
  ensure "PRF_msg at 128s is shakePRFmsg"
    (prefixBytes 16 (shakeAnswer vp128s (encode vp128s (.inr ⟨node16, seed16, [9, 8]⟩))) ==
      shakePRFmsg node16 seed16 [9, 8])
  ensure "ADRS before PK.seed is not F"
    (prefixBytes 16 (shakeAnswer vp128s (adrs.toBytes ++ seed16.toList ++ node16.toList)) !=
      shakeThash vp128s.params seed16 adrs.toVector [node16])
  ensure "PRF is the tweakable hash at the PRF address"
    (shakeThash vp128s.params seed16 (adrs.setTypeAndClear .wotsPrf).toVector [node16] ==
      shakePRF seed16 node16 (adrs.setTypeAndClear .wotsPrf))
  ensure "SHAKE256 prefix consistency at n = 32, m = 47"
    ((Keccak.shake256 (seed16.toList ++ adrs.toBytes).toByteArray 47).data.toList.take 32 ==
      (Keccak.shake256 (seed16.toList ++ adrs.toBytes).toByteArray 32).data.toList)
  ensure "zero padding" (bytesOfList 4 [1, 2] == #v[1, 2, 0, 0])
  ensure "truncation" (bytesOfList 2 [1, 2, 3] == #v[1, 2])

/-- Prefix consistency at zero length and across exact and partial SHAKE rate boundaries. -/
def checkMultiBlockPrefixes : IO Unit := do
  let input : ByteArray := ByteArray.mk #[0, 1, 2, 3]
  for (short, long) in [(0, 0), (0, 137), (135, 136), (136, 137), (137, 272), (272, 300)] do
    ensure s!"SHAKE256 prefix {short}/{long}"
      ((Keccak.shake256 input long).data.toList.take short ==
        (Keccak.shake256 input short).data.toList)
    ensure s!"SHAKE128 prefix {short}/{long}"
      ((Keccak.shake128 input long).data.toList.take short ==
        (Keccak.shake128 input short).data.toList)

/-! ## NIST ACVP internal-interface vectors -/

/-- The value of a hexadecimal digit, or `none` for any other character. -/
def hexDigit? (c : Char) : Option ℕ :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The bytes of a list of hexadecimal digit values, two digits per byte, high digit first. -/
def bytesOfHexDigits : List ℕ → List Byte
  | high :: low :: rest => (high * 16 + low).toUInt8 :: bytesOfHexDigits rest
  | _ => []

/-- The bytes of a hexadecimal string. A string with an odd number of characters, or with a
character that is not a hexadecimal digit, is an error. -/
def parseHex (hex : String) : Except String (List Byte) := do
  let chars := hex.toList
  unless chars.length % 2 == 0 do
    throw s!"odd number of hexadecimal digits ({chars.length})"
  let digits ← chars.mapM fun c => match hexDigit? c with
    | some digit => pure digit
    | none => throw s!"{c.quote} is not a hexadecimal digit"
  pure (bytesOfHexDigits digits)

/-- The field `key` of the fixture record `label`. A missing field and a value of the wrong type
are errors naming the record and field. -/
def field (α : Type) [Lean.FromJson α] (label : String) (record : Lean.Json) (key : String) :
    IO α :=
  match record.getObjVal? key with
  | .error _ => throw (IO.userError s!"ACVP fixture {label}: field {key} is missing")
  | .ok json => match Lean.fromJson? json with
    | .ok value => pure value
    | .error error => throw (IO.userError s!"ACVP fixture {label}: field {key}: {error}")

/-- The hexadecimal field `key` of the fixture record `label`, as bytes. -/
def hexField (label : String) (record : Lean.Json) (key : String) : IO (List Byte) := do
  match parseHex (← field String label record key) with
  | .ok bytes => pure bytes
  | .error error => throw (IO.userError s!"ACVP fixture {label}: field {key}: {error}")

/-- Whether `action` throws exactly the error `message`. -/
def throwsExactly {α : Type} (action : IO α) (message : String) : IO Bool := do
  try
    discard action
    pure false
  catch error =>
    pure (toString error == message)

/-- The hexadecimal decoder reads both letter cases, rejects an odd number of digits and any
character that is not a hexadecimal digit, and `hexField` reports a malformed value with its
record and field. -/
def checkHexDecoder : IO Unit := do
  ensure "hex decodes both letter cases"
    ((parseHex "00ff7Fa0").toOption == some [0, 255, 127, 160])
  ensure "hex decodes the empty string" ((parseHex "").toOption == some [])
  for hex in ["0", "abc", "00ff7Fa0f", "0Z", "Z0", "ff00zz", "0x00", " 00", "00 ", "+1", "０0",
      "g0"] do
    ensure s!"hex rejects {hex.quote}" !(parseHex hex).isOk
  let record := Lean.Json.mkObj [("tcId", 1), ("skSeed", "00f"), ("signature", "00Z0")]
  ensure "hexField names the record and field of an odd-length value"
    (← throwsExactly (hexField "vectors-test.json keyGen tcId 1" record "skSeed")
      "ACVP fixture vectors-test.json keyGen tcId 1: field skSeed: \
        odd number of hexadecimal digits (3)")
  ensure "hexField names the record and field of a non-hexadecimal value"
    (← throwsExactly (hexField "vectors-test.json sigGen tcId 1" record "signature")
      "ACVP fixture vectors-test.json sigGen tcId 1: field signature: \
        'Z' is not a hexadecimal digit")
  ensure "hexField names a missing field"
    (← throwsExactly (hexField "vectors-test.json keyGen tcId 1" record "pk")
      "ACVP fixture vectors-test.json keyGen tcId 1: field pk is missing")
  ensure "hexField rejects a number"
    (← throwsExactly (hexField "vectors-test.json keyGen tcId 1" record "tcId")
      "ACVP fixture vectors-test.json keyGen tcId 1: field tcId: String expected")

/-- The fixture schema version the executable reads. -/
def acvpSchemaVersion : ℕ := 1

/-- The fixture `file` declares `schema_version` `acvpSchemaVersion`. -/
def checkSchemaVersion (file : String) (root : Lean.Json) : IO Unit := do
  let version ← field ℕ file root "schema_version"
  unless version == acvpSchemaVersion do
    throw (IO.userError
      s!"ACVP fixture {file}: field schema_version: {version}, supported {acvpSchemaVersion}")

/-- `checkSchemaVersion` accepts version 1 and rejects another number, a string, a boolean, a
decimal fraction and a missing field, naming the fixture and field. -/
def checkSchemaVersionRejections : IO Unit := do
  let root (version : Lean.Json) := Lean.Json.mkObj [("schema_version", version)]
  checkSchemaVersion "vectors-test.json" (root 1)
  ensure "schema_version 2 is rejected"
    (← throwsExactly (checkSchemaVersion "vectors-test.json" (root 2))
      "ACVP fixture vectors-test.json: field schema_version: 2, supported 1")
  let invalid : List Lean.Json :=
    ["future-wire-format", true, .num { mantissa := 10, exponent := 1 }]
  for version in invalid do
    ensure s!"schema_version {version.compress} is rejected"
      (← throwsExactly (checkSchemaVersion "vectors-test.json" (root version))
        "ACVP fixture vectors-test.json: field schema_version: Natural number expected")
  ensure "a missing schema_version is reported by name"
    (← throwsExactly (checkSchemaVersion "vectors-test.json" (Lean.Json.mkObj []))
      "ACVP fixture vectors-test.json: field schema_version is missing")

/-- The internal algorithms at an approved parameter set in their two compiled forms: over byte
vectors, and as `approvedAlgorithms`. -/
def compiledForms (set : FipsParameterSet) : List (String ×
    GeneralScheme.InternalAlgorithms set.validatedParams (approvedPrimitives set)) :=
  [("byte vectors", GeneralScheme.internalAlgorithms _ _),
    ("approvedAlgorithms", approvedAlgorithms set)]

/-- ACVP keyGen: `slh_keygen_internal` at the record's seeds gives its public and secret keys. -/
def checkKeyGen (set : FipsParameterSet)
    (algorithms : GeneralScheme.InternalAlgorithms set.validatedParams (approvedPrimitives set))
    (file : String) (record : Lean.Json) : IO Unit := do
  let n := set.params.n
  let codec := approvedWireCodec set
  let tcId ← field ℕ s!"{file} keyGen" record "tcId"
  let label := s!"{file} keyGen tcId {tcId}"
  let skSeed ← hexField label record "skSeed"
  let skPrf ← hexField label record "skPrf"
  let pkSeed ← hexField label record "pkSeed"
  ensure s!"{label}: seed widths"
    (skSeed.length == n && skPrf.length == n && pkSeed.length == n)
  let keygen := fun seed =>
    algorithms.keygen (codec.skSeed.equiv.symm (bytesOfList n seed))
      (codec.skPrf.equiv.symm (bytesOfList n skPrf))
      (codec.pkSeed.equiv.symm (bytesOfList n pkSeed))
  let (pk, sk) := keygen skSeed
  let expectedPk ← hexField label record "pk"
  ensure s!"{label}: pk" (encodeApprovedPublicKey set pk == expectedPk)
  ensure s!"{label}: sk" (encodeApprovedSecretKey set sk == (← hexField label record "sk"))
  let (pk', _) := keygen (skSeed.modifyHead (· ^^^ 1))
  ensure s!"{label}: perturbed SK.seed is rejected"
    (encodeApprovedPublicKey set pk' != expectedPk)

/-- The ACVP groups distinguish three message interfaces. -/
inductive Interface where
  | internal
  | pureMode (context : List Byte)
  | preHash (context : List Byte) (algorithm : Prehash.Algorithm)

private def readInterface (label : String) (record : Lean.Json) : IO Interface := do
  match ← field String label record "interface" with
  | "internal" => return .internal
  | "pure" => return .pureMode (← hexField label record "context")
  | "preHash" =>
    let name ← field String label record "hashAlg"
    let some alg := Prehash.Algorithm.ofName? name
      | throw (IO.userError s!"{label}: unknown prehash {name}")
    return .preHash (← hexField label record "context") alg
  | other => throw (IO.userError s!"{label}: unknown interface {other}")

/-- The corpus also tests combinations below the registry's strength threshold. For those
records, check rejection at the approved boundary and compare the NIST result separately
using descriptor framing. This exception is local to the test driver. -/
private def descriptorMessage (label : String) (alg : Prehash.Algorithm)
    (context message : List Byte) : IO (List Byte) := do
  match External.encodePrehashMessageWithDescriptor alg.descriptor context message with
  | .ok bytes => return bytes
  | .error e => throw (IO.userError s!"{label}: {repr e}")

/-- ACVP sigGen checks the full signature, with `PK.seed` or the supplied randomizer. -/
def checkSigGen (set : FipsParameterSet)
    (algorithms : GeneralScheme.InternalAlgorithms set.validatedParams (approvedPrimitives set))
    (file : String) (interface : Interface) (record : Lean.Json) : IO Unit := do
  let tcId ← field ℕ s!"{file} sigGen" record "tcId"
  let label := s!"{file} sigGen tcId {tcId}"
  let sk ← match decodeApprovedSecretKey set (← hexField label record "sk") with
    | .ok sk => pure sk
    | .error _ => throw (IO.userError s!"{label}: secret key does not decode")
  let addrnd ← if ← field Bool label record "deterministic" then
      pure (approvedRandomizerOfPkSeed set sk.pkSeed)
    else do
      let bytes ← hexField label record "additionalRandomness"
      ensure s!"{label}: randomness width" (bytes.length == set.params.n)
      pure ((approvedWireCodec set).y.equiv.symm (bytesOfList set.params.n bytes))
  let msg ← hexField label record "message"
  let result ← match interface with
    | .internal => pure (.ok (algorithms.sign msg sk addrnd))
    | .pureMode ctx => pure (signPureWithRandomizerApproved set msg ctx sk addrnd)
    | .preHash ctx alg => do
      let checked := Prehash.signWithRandomizerApproved set alg msg ctx sk addrnd
      if alg.validFor set.params then pure checked
      else
        unless checked matches .error (.prehashTooWeak ..) do
          throw (IO.userError s!"{label}: expected rejection of weak prehash")
        pure (.ok (algorithms.sign (← descriptorMessage label alg ctx msg) sk addrnd))
  let .ok sig := result | throw (IO.userError s!"{label}: signing failed")
  ensure s!"{label}: signature"
    (encodeApprovedSignature set sig == (← hexField label record "signature"))

/-- ACVP sigVer includes both short and long signatures as well as full-width cases. -/
def checkSigVer (set : FipsParameterSet)
    (algorithms : GeneralScheme.InternalAlgorithms set.validatedParams (approvedPrimitives set))
    (file : String) (interface : Interface) (record : Lean.Json) : IO Unit := do
  let tcId ← field ℕ s!"{file} sigVer" record "tcId"
  let label := s!"{file} sigVer tcId {tcId}"
  let pk ← hexField label record "pk"
  let message ← hexField label record "message"
  let signature ← hexField label record "signature"
  let testPassed ← field Bool label record "testPassed"
  if let .internal := interface then
    ensure s!"{label}: verdict on the bytes"
      (External.verifyInternalWire set.validatedParams (approvedPrimitives set)
        (approvedWireCodec set) pk message signature == testPassed)
  let .ok key := decodeApprovedPublicKey set pk
    | throw (IO.userError s!"{label}: public key does not decode")
  let .ok sig := decodeApprovedSignature set signature
    | return ← ensure s!"{label}: malformed signature"
        (!testPassed && signature.length != set.params.signatureBytes)
  let actual ← match interface with
    | .internal => pure (algorithms.verify message sig key)
    | .pureMode ctx => pure (verifyPureApproved set message sig ctx key)
    | .preHash ctx alg => do
      let checked := Prehash.verifyApproved set alg message sig ctx key
      if alg.validFor set.params then pure checked
      else
        ensure s!"{label}: weak prehash rejected" (!checked)
        pure (algorithms.verify (← descriptorMessage label alg ctx message) sig key)
  ensure s!"{label}: verdict" (actual == testPassed)

/-- Stream one parameter set, so the full upstream signature corpus need not reside in Lean. -/
def checkCorpus (name : String) (expected : ℕ) : IO Unit := do
  let some set := FipsParameterSet.all.find? (·.name == name)
    | throw (IO.userError s!"unknown parameter set {name}")
  let algorithms := approvedAlgorithms set
  let input ← IO.getStdin
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok record := Lean.Json.parse line | throw (IO.userError s!"{name}: invalid JSON")
    let interface ← readInterface name record
    match ← field String name record "mode" with
    | "keyGen" => checkKeyGen set algorithms name record
    | "sigGen" => checkSigGen set algorithms name interface record
    | "sigVer" => checkSigVer set algorithms name interface record
    | other => throw (IO.userError s!"{name}: unknown mode {other}")
    count := count + 1
  ensure s!"{name}: expected {expected} records, got {count}" (count > 0 && count == expected)

/-- The directory of the pinned ACVP fixtures, relative to the repository root. -/
def acvpFixtureDir : System.FilePath := "HashSigTest/SLHDSA/ByteModelVectors"

/-- The pinned ACVP fixtures: parameter set, file in `acvpFixtureDir`, and the key-generation,
signing (deterministic, hedged) and verification (accepted, rejected) test-case IDs. -/
def acvpFixtures : List (FipsParameterSet × String × Array ℕ × Array ℕ × Array ℕ) := [
  (.SLHDSA_SHAKE_128f, "vectors.json", #[31], #[137, 448], #[223, 219]),
  (.SLHDSA_SHAKE_192f, "vectors-192f.json", #[71], #[148, 461], #[232, 225]),
  (.SLHDSA_SHAKE_256f, "vectors-256f.json", #[111], #[154, 462], #[239, 241]),
  (.SLHDSA_SHA2_128f, "vectors-sha2-128f.json", #[21], #[115, 433], #[174, 169]),
  (.SLHDSA_SHA2_192f, "vectors-sha2-192f.json", #[61], #[122, 437], #[183, 184])]

/-- The `.json` files in `acvpFixtureDir`. -/
def acvpFixtureFiles : IO (Array String) := do
  let entries ← acvpFixtureDir.readDir
  pure (entries.map (·.fileName) |>.filter (·.endsWith ".json"))

/-- Checks the pinned ACVP records of one fixture at an approved parameter set and returns how
many records it checked. -/
def checkAcvp (set : FipsParameterSet) (filename : String)
    (keyIds signIds verifyIds : Array ℕ) : IO ℕ := do
  let source ← IO.FS.readFile (acvpFixtureDir / filename)
  let root ← match Lean.Json.parse source with
    | .ok root => pure root
    | .error error => throw (IO.userError s!"ACVP fixture {filename} rejected: {error}")
  checkSchemaVersion filename root
  ensure "ACVP fixture parameter set" ((← field String filename root "parameterSet") == set.name)
  let keyGen ← field (Array Lean.Json) filename root "keyGen"
  let sigGen ← field (Array Lean.Json) filename root "sigGen"
  let sigVer ← field (Array Lean.Json) filename root "sigVer"
  ensure "ACVP fixture keyGen cases"
    ((← keyGen.mapM (field ℕ s!"{filename} keyGen" · "tcId")) == keyIds)
  ensure "ACVP fixture sigGen cases"
    ((← sigGen.mapM (field ℕ s!"{filename} sigGen" · "tcId")) == signIds)
  ensure "ACVP fixture sigGen modes"
    ((← sigGen.mapM (field Bool s!"{filename} sigGen" · "deterministic")) == #[true, false])
  ensure "ACVP fixture sigVer cases"
    ((← sigVer.mapM (field ℕ s!"{filename} sigVer" · "tcId")) == verifyIds)
  ensure "ACVP fixture sigVer verdicts"
    ((← sigVer.mapM (field Bool s!"{filename} sigVer" · "testPassed")) == #[true, false])
  for (form, algorithms) in compiledForms set do
    let label := s!"{filename} ({form})"
    keyGen.forM (checkKeyGen set algorithms label)
    sigGen.forM (checkSigGen set algorithms label .internal)
    sigVer.forM (checkSigVer set algorithms label .internal)
  let count := keyGen.size + sigGen.size + sigVer.size
  IO.println s!"{set.name}: {count} ACVP records PASS"
  pure count

/-! ## The oracle does not separate roles -/

/-- At 128s, every tweakable-hash string `PK.seed ‖ ADRS ‖ M_1 ‖ … ‖ M_ℓ` is also the `PRF_msg`
string with `SK.prf = PK.seed`, `opt_rand` the first half of `ADRS` and the message the rest. -/
theorem encode_thash_eq_encode_prfMsg (pkSeed : Bytes vp128s.params.n) (adrsKey : Bytes 32)
    (xs : List (Bytes vp128s.params.n)) :
    encode vp128s (.inl (.thash pkSeed adrsKey xs)) =
      encode vp128s (.inr ⟨pkSeed, bytesOfList vp128s.params.n adrsKey.toList,
        adrsKey.toList.drop vp128s.params.n ++ (xs.map Vector.toList).flatten⟩) := by
  refine (encode_thash vp128s pkSeed adrsKey xs).trans ?_
  change _ = pkSeed.toList ++ (bytesOfList vp128s.params.n adrsKey.toList).toList ++
    (adrsKey.toList.drop vp128s.params.n ++ (xs.map Vector.toList).flatten)
  rw [toList_bytesOfList_of_le (by rw [Vector.length_toList]; decide), List.append_assoc,
    List.append_assoc, ← List.append_assoc (List.take _ _), List.take_append_drop]
  rfl

/-! ## Layout shapes -/

example : (encode vp128s (.inl (.thash seed16 adrs.toVector [node16]))).length = 64 :=
  (length_encode_thash vp128s seed16 adrs.toVector [node16]).trans rfl

example (msg : List Byte) :
    (encode vp128s (.inl (.hmsg node16 seed16 node16 msg))).length = 48 + msg.length :=
  (length_encode_hmsg vp128s node16 seed16 node16 msg).trans rfl

example (msg : List Byte) :
    (encode vp128s (.inr ⟨node16, seed16, msg⟩)).length = 32 + msg.length :=
  (length_encode_prfMsg vp128s ⟨node16, seed16, msg⟩).trans rfl

example : ∀ set ∈ FipsParameterSet.all,
    set.validatedParams.params.n ≤ set.validatedParams.params.m ∧
      set.validatedParams.params.m < 136 ∧ set.validatedParams.params.n ≤ 32 :=
  fun set _ => ⟨set.n_le_m, set.m_lt_136, set.n_le_32⟩

/-- At every FIPS 205 parameter set every encoded query has at least `2n` bytes. -/
example (set : FipsParameterSet) (t : (hashSpec (shakeCore set.validatedParams)).Domain) :
    2 * set.validatedParams.params.n ≤ (encode set.validatedParams t).length :=
  two_mul_le_length_encode _ set.n_le_32 t

def main : IO Unit := do
  checkRoles
  checkMultiBlockPrefixes
  checkHexDecoder
  checkSchemaVersionRejections
  let files ← acvpFixtureFiles
  ensure "every ACVP fixture file has exactly one entry in acvpFixtures"
    (files.size == acvpFixtures.length &&
      files.all fun file => (acvpFixtures.filter (·.2.1 == file)).length == 1)
  let counts ← acvpFixtures.mapM fun (set, file, keyIds, signIds, verifyIds) =>
    checkAcvp set file keyIds signIds verifyIds
  IO.println s!"SLH-DSA byte-model tests: PASS \
    (SHAKE256 at the F, H_msg and PRF_msg layouts, PRF, prefix consistency, \
    {counts.sum} ACVP records at SHAKE-128f/192f/256f and SHA2-128f/192f: key generation, \
    deterministic and hedged signing, accepting and rejecting verification)"

end SLHDSA.ByteModelTest

def main : List String → IO Unit
  | [] => SLHDSA.ByteModelTest.main
  | ["--corpus", name, count] => SLHDSA.ByteModelTest.checkCorpus name (count.toNat?.getD 0)
  | _ => throw (IO.userError "usage: slhdsa_byte_model_tests [--corpus SET COUNT]")
