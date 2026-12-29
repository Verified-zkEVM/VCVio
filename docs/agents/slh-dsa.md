# Inspecting the FIPS 205 SLH-DSA formalization

Start with the operation you want to inspect. The code separates the FIPS algorithms, their instantiation with hash functions, and security experiments that replace hashing with an ideal oracle. A signature that verifies after honest signing is a correctness result. A bound on an adversary producing a fresh verifying pair requires a security theorem and its resource hypotheses. [NIST FIPS 205, final](https://doi.org/10.6028/NIST.FIPS.205)

## From the standard to Lean

The names below are search terms in their linked source files. They identify definitions or characterizations of the algorithms. The conformance lemmas establish specific identities, lengths, positions or byte layouts. There is no single theorem of conformance to the complete standard.

| FIPS 205 item | Lean entry and what to inspect |
| --- | --- |
| Table 2 and Algorithm 1 | `Params.len2` computes the checksum width by the logarithm formula in Equation 5.3. `FipsParameterSet` selects the twelve named sets, and `derived_widths_eq_expected` and `wots_widths` check the derived widths. [Parameter arithmetic](../../HashSig/SLHDSA/Params.lean) · [Named sets](../../HashSig/SLHDSA/FipsParams.lean) |
| Addresses and Algorithms 2–4 | `toInt`, `toByte` and `base2b` implement the big-endian conversions. Follow the address setters and serialization separately from the message-digest split into FORS bits, tree index and leaf index. [Encoding](../../HashSig/SLHDSA/Encoding.lean) · [Addresses](../../HashSig/SLHDSA/Address.lean) · [Digest positions](../../HashSig/SLHDSA/Position.lean) |
| WOTS+, Algorithms 5–8 | `chain` iterates the addressed hash. `wotsPkGen` computes chain tops. `wotsSign` and `wotsPkFromSig` use the message and checksum digits. The checksum also limits how many chain steps a verifier can take. [WOTS+](../../HashSig/SLHDSA/Wots.lean) · [Checksum encoding](../../HashSig/SLHDSA/WotsEncoding.lean) · [Checksum arithmetic](../../HashSig/SLHDSA/WotsChecksum.lean) |
| XMSS, Algorithms 9–11 | `xmssNode`, `xmssSign` and `xmssPkFromSig` construct a tree, extract the authentication path and recover its root. [XMSS](../../HashSig/SLHDSA/Xmss.lean) · [Authentication-path correspondence](../../HashSig/SLHDSA/XmssConformance.lean) |
| Hypertree, Algorithms 12–13 | `GeneralHypertree.sign` and `GeneralHypertree.verify` iterate XMSS over the parameter's layer count. [General hypertree](../../HashSig/SLHDSA/HypertreeGeneral.lean) · [Layer correspondence](../../HashSig/SLHDSA/HypertreeConformance.lean) |
| FORS, Algorithms 14–17 | `forsSkGenCore` derives leaf secrets. `forsLeaf` computes a leaf. `forsRootWith` applies the recursive `PerfectMerkleTree.merkleRootM` at tree height `a`, with an addressed hash combining each pair of children. `forsSign` authenticates selected leaves and `forsPkFromSig` recovers the public key. The conformance file relates the digest-selected indices to the authenticated subtrees. [FORS](../../HashSig/SLHDSA/Fors.lean) · [Index correspondence](../../HashSig/SLHDSA/ForsConformance.lean) |
| Internal SLH-DSA, Algorithms 18–20 | `GeneralScheme.keygenInternal`, `signInternal` and `verifyInternal` interpret the arbitrary-depth construction with supplied primitives. `verifyInternal_signInternal` proves correctness on keys produced by that construction. [Internal algorithms](../../HashSig/SLHDSA/GeneralScheme.lean) · [Query costs](../../HashSig/SLHDSA/GeneralSchemeQueryBound.lean) |
| Key generation and pure signing/verification, Algorithms 21, 22, 24 | `External.keygen` samples the three seeds. `keygenWithSeeds` accepts them as inputs. `signPureWithRandomizer` and `verifyPure` apply external framing. `verifyPureWire` runs `verifyPure` on an encoded public key and signature, and rejects either one if its length is wrong. The context limit is 255 bytes. Deterministic signing sets the FIPS 205 pseudocode input *opt_rand* to the public seed. The message PRF then computes the signature field `R` from the secret PRF key, this input and the framed message. [External interface](../../HashSig/SLHDSA/External.lean) · [Byte-level verification](../../HashSig/SLHDSA/External/Wire.lean) · [Approved wrappers](../../HashSig/SLHDSA/Concrete/Prehash.lean) |
| HashSLH-DSA, Algorithms 23, 25 | The descriptor-based interface exposes the digest and OID. The concrete layer selects the algorithm, checks the digest strength and provides the deterministic wrapper `signDeterministicApproved`. [Descriptor semantics](../../HashSig/SLHDSA/External.lean) · [Prehash instantiation](../../HashSig/SLHDSA/Concrete/Prehash.lean) |
| Section 11 and wire formats | Select an approved SHA2 or SHAKE primitive bundle and its matching canonical codec. These files connect typed keys and signatures to their byte representations. Shared hash implementations live under VCVio. [FIPS primitives](../../HashSig/SLHDSA/Concrete/FIPS.lean) · [Approved codecs](../../HashSig/SLHDSA/Concrete/Codec.lean) · [Shared hash algorithms](../../VCVio/Algorithms) |
| Algorithms 18–20 as compiled code | `Concrete.approvedAlgorithms` is the three internal algorithms over an approved primitive bundle. It compiles to Keccak lane nodes at the SHAKE sets and reuses the public seed block at the SHA2 sets. `approvedAlgorithms_eq_approvedAlgorithmsLanes` proves the two equal on every input. `lake exe slhdsa_bench` times them. [Approved algorithms](../../HashSig/SLHDSA/Concrete/Approved.lean) · [Nodes as lanes](../../HashSig/SLHDSA/Concrete/ShakeLanes.lean) · [Maps of bundles](../../HashSig/SLHDSA/Primitives/Hom.lean) |

## Running the approved algorithms

For a named parameter set, use `Concrete.approvedAlgorithms set` for the internal interface.
[Concrete.Prehash](../../HashSig/SLHDSA/Concrete/Prehash.lean) also exposes the external
interface with that implementation.

| Operation | Pure | Prehash |
| --- | --- | --- |
| Seeded key generation, secret key first | `Concrete.keygenWithSeedsApproved` | Same |
| Deterministic signing | `Concrete.signPureDeterministicApproved` | `Concrete.Prehash.signDeterministicApproved` |
| Signing with supplied randomness | `Concrete.signPureWithRandomizerApproved` | `Concrete.Prehash.signWithRandomizerApproved` |
| Verification | `Concrete.verifyPureApproved` | `Concrete.Prehash.verifyApproved` |

Each entry has an `_eq` theorem relating it to the generic external algorithm. The compiler
substitutes whole function names. It can select the SHAKE lane implementation at
`approvedAlgorithms` because that function takes the parameter set. A call to the generic
`External.verifyPure` with a primitive bundle still uses that bundle. The
[external tests](../../HashSigTest/SLHDSA/External.lean) check the compiled Lean IR for these
calls. The proofs concern outputs, and the IR checks concern call targets. Neither establishes
constant-time execution or erasure of secrets.

To measure the cost of interpreting the oracle program, running it directly on byte vectors
and specializing it to the approved set, use the following commands on the same CPU.
The Lean benchmark reports elapsed means and checks the first key pair and signature across
the three paths. OpenSSL's speed test uses its own inputs.
[Measured timings and implementation choices](../design/slh-dsa-performance.md)

```sh
lake exe slhdsa_bench --compare SLH-DSA-SHAKE-128f
openssl speed -elapsed SLH-DSA-SHAKE-128f
```

### Choosing an execution mode

The approved entry points use serial code. At SHA2 sets the [prepared seed](../../HashSig/SLHDSA/Concrete/Sha2Seed.lean)
holds the state after hashing the 64-byte public seed block. It is local to an operation.

For parallel key generation and signing import
[`HashSig.SLHDSA.Concrete.Parallel`](../../HashSig/SLHDSA/Concrete/Parallel.lean)
and use `SLHDSA.Concrete.parallelAlgorithms set`. For four-way SHAKE WOTS+ leaves,
import the optional [`HashSigWide`](../../HashSigWide.lean) library and use
`SLHDSA.Concrete.wideAlgorithms false set` or `wideAlgorithms true set` to also run tasks.
SHA2 retains the corresponding serial or parallel implementation. These are internal
algorithms, so their signing input must already have the appropriate FIPS 205 framing.
Verification follows the serial path in every mode.

```sh
LEAN_NUM_THREADS=6 lake exe slhdsa_bench --parallel SLH-DSA-SHA2-128f
lake -R -KslhWide=slp exe slhdsa_bench --wide
LEAN_NUM_THREADS=6 lake -R -KslhWide=native exe slhdsa_bench --wide-parallel
lake -R build slhdsa_bench
```

The optional flags affect only `HashSigWide`. The `slp` setting tunes LLVM's vectorizer.
The `native` setting additionally targets the build CPU and prefers 256-bit vectors.
Use it only with a compatible compiler and CPU. The last command reloads Lake's
configuration and restores ordinary compiler flags. Benchmark on the deployment CPU
before choosing a mode. Each comparison checks the first encoded keys and signature.

### Full ACVP replay

The [vector workflow](../../.github/workflows/slh-dsa-vectors.yml) runs the full pinned corpus
weekly and on manual dispatch. To replay it locally, use a directory outside the repository.
Add `--set SLH-DSA-SHAKE-128s` to the last command for a single parameter set.

```sh
lake build slhdsa_byte_model_tests
python3 scripts/fetch-slh-dsa-acvp-corpus.py /tmp/slhdsa-acvp
python3 scripts/run-slh-dsa-acvp.py /tmp/slhdsa-acvp --jobs 4
```

The [driver](../../scripts/run-slh-dsa-acvp.py) verifies the six source digests before pairing
prompts with results by group and case ID. Each of the twelve sets has 10 key generations,
52 signatures and 42 verification cases, including short and long signatures. Some NIST
prehash cases use a digest shorter than `2n` bytes. For these the test requires rejection
by the checked API, then checks the ACVP result separately with descriptor-based framing.
The strength check remains in force for callers of the approved API.

## Choosing a security theorem

Each row names what the caller knows and the entry point. After the table, a list for each entry point says what the caller bounds. It also says how verification and the honest work of key generation and the signer enter the estimate. No budget counts the hashes of key generation or of the signer, but each bound has terms for events of these honest computations.

| What the caller knows | Entry point |
| --- | --- |
| A validated SHAKE parameter set, pure mode at a fixed valid context, and structural bounds on the adversary's hash and signing queries | `wireStrongAdvantage_le_securityBound_validatedParams` or its hedged counterpart |
| Deterministic SHAKE-128s, independent uniform key seeds, one shared 30-byte random oracle, per-request contexts, and an almost-sure work bound | `slhDsa_sufCma_le` |
| Deterministic SHAKE-128s, fixed valid context, structural caps and the signing lifetime | `wireStrongAdvantage_le_jointWorkBound` |
| Deterministic, pure-mode SHAKE-128s with coherent hash access, classical signing, and separate syntactic query caps | Use `slhDsa_qrom_sufCma_27` for the concrete benchmark and `slhDsa_qrom_sufCma_le_closed` for the formula in the two caps. [Quantum theorems](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeability.lean) |

`wireStrongAdvantage_le_securityBound_validatedParams` and its hedged counterpart ([Wire theorems](../../HashSig/SLHDSA/Security/Wire.lean) · [Bound terms](../../HashSig/SLHDSA/Security/ByteBound.lean) · [Bounds and coefficients](../design/slh-dsa-classical-rom-bound.md)):

- When concrete SHAKE answers the hash oracle, the verifier in this game is `External.verifyPureWire` (`wireShakeScheme_map_shakeAnswer_verify`).
- The structural analysis first separates the tweakable hash, message hash and message PRF. It accounts for these roles sharing byte inputs when it passes to a single SHAKE oracle.
- The caller bounds two caps, at most `qh` hash queries and at most `qs` signing requests. Each cap holds on every path of the adversary's program and at every public key. The caps count the adversary's hash queries and signing requests.
- The bound separately includes `verifyInternalQueryBound`, the parameter set's upper bound on the internal verifier's queries, 3,824 at SHAKE-128s.
- The signer enters through `qs`. In the coverage term, the digests of the `qs` signatures cover the message-hash values of the adversary and the verifier.
- With `|Y| = 256^n`, the first theorem, for any *opt_rand* source and so for deterministic signing, adds `(qs + 1) / |Y|` for an honest message-PRF string that is also the string of another query: `qs / |Y|` for the signer's message-hash strings and `1 / |Y|` for `SK.prf = PK.seed`. Its hedged counterpart, for uniform *opt_rand*, adds `1 / |Y| + qs (qh + qs + 1) / |Y|^2` instead.
- A last term, at most `|A_hon| / 2^256`, is for a weak public key from key generation, with `|A_hon|` a bound on the number of honest addresses.

`slhDsa_sufCma_le` ([Actual-work theorems](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/StrongUnforgeability.lean) · [Terminal accounting](../../HashSig/SLHDSA/SHAKE128s/Proof/ActualWork/Work/Terminal.lean)):

- The caller bounds one budget `q` that holds with probability one over the runs of the game. It counts each signing attempt once, rejected attempts included. It also counts each of the adversary's own hash queries, cache hits included, and each hash that the final verification actually makes.
- Key generation and signing use the same oracle, but their hashes are excluded from the sum. The proof pays for the signer's message-hash digests from the signing attempts that `q` counts on the same run.
- A second hypothesis, also with probability one, limits signing to `2^64` attempts, and the bound is at most `q / 2^127`. For `569 ≤ q < 2^127`, the bound also has a fixed weak-key term, `34 · |A_hon| / 2^256`.
- Below 569, a separate zero-success theorem needs only the budget.

`wireStrongAdvantage_le_jointWorkBound` ([Combined theorem](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/WireStrongUnforgeability.lean) · [Verifier query bound](../../HashSig/SLHDSA/SHAKE128s/Bridge/Wire/QueryBudget.lean)):

- The theorem takes the smaller of the two estimates on the same advantage.
- The caller bounds the structural caps, with `qs` at most `2^64`. The caps count the adversary's hash queries and signing requests.
- The theorem applies the actual-work bound at the budget `qh + qs + 3824`. The 3,824 is `verifyInternalQueryBound` at SHAKE-128s, a proved upper bound on the queries of the internal verifier. The budget includes it whatever number of queries the verification makes.
- Key generation and the signer enter both estimates as for the two entry points above.

The shared native construction and forgery classification feed two quantitative arguments. The structural route charges events against separate caps. The actual-work route keeps the terminal result, cache, signing log and costs together and bounds events using the work paid on that execution. The paper's 240-bit presentation receives the native result by transport. These two arguments concern pure-mode signatures and classical random-oracle queries. HashSLH-DSA prehash framing has correctness and test coverage. A forgery bound for the external prehash interface remains open. [Joint-work proof guide](../design/slh-dsa-shake128s-suf-cma.md) · [Paper interface](../../HashSig/SLHDSA/SHAKE128s/Proof/WorkFinal.lean)

### Recording oracle answers

For a recorder with extra state, `mem_support_run_simulateQ_of_query_map_eq` drops the
recording by checking the projection on a single query. To show that a recorder only
appends to its log, apply `simulateQ_run_preservesInv` to the initial prefix.

## SHAKE-128s in the quantum random-oracle model

The game allows coherent queries to the same oracle that serves honest key generation, signing,
and verification. The adversary retains its quantum workspace across classical signing requests.
The game records a win when the submitted signature verifies and the signer has never returned
those signature bytes for that request. `QuantumGame.advantage` gives the probability of a win.
[Quantum game](../../HashSig/SLHDSA/SHAKE128s/Quantum/Game.lean) ·
[Winning event](../../HashSig/SLHDSA/SHAKE128s/Statement/Game/Data.lean)

The security theorem requires `Program.Within` for every public key. The predicate checks both
caps on every continuation. `Fits` checks the byte length of each classical direct hash input
on every possible branch. `QuantumGame.boundedEmbedding` places every classical adversary in the
game, with the same winning probability and the window
`QuantumGame.classicalWindow`, and carries the adversary's hash and signing
caps over to `Program.Within`. For classical adversaries `slhDsa_sufCma_le` gives the stronger
bound.
The proof guide connects the game to the table comparisons, forgery classification, and FORS
coverage bound.
[Proof guide](../design/slh-dsa-qrom-suf-cma.md)

## SHA-2 parameter sets

For all six FIPS 205 SHA-2 sets, `Concrete.approvedPrimitives` selects `Concrete.sha2Primitives`. F and PRF always use SHA-256. At the arities used by the scheme, H and T_ℓ use SHA-256 for 16-byte nodes and SHA-512 for 24- and 32-byte nodes. The same width-dependent choice applies to HMAC in PRF_msg and to the inner hash and MGF1 in H_msg. The generic correctness theorem `GeneralScheme.verifyInternal_signInternal` proves that honest signatures verify under generated keys for every choice of seeds, message and randomizer. [FIPS primitives](../../HashSig/SLHDSA/Concrete/FIPS.lean) · [Internal correctness](../../HashSig/SLHDSA/GeneralScheme.lean)

| Evidence | What it covers |
| --- | --- |
| Hash functions | `algorithm_tests` runs NIST examples for SHA-256, SHA-512 and HMAC. Its MGF1 regression cases come from the RFC 8017 counter construction. [Vector provenance](../../VCVioTest/Algorithms/HashVectors/NOTICE.md) |
| Section 11 functions | For each approved SHA-2 set, `slhdsa_primitive_tests` checks a fingerprint of the six function outputs on fixed inputs. The expected values come from an independent Python implementation of the Section 11 formulas. [Fingerprints and derivation](../../HashSigTest/SLHDSA/PrimitiveVectors/vectors.json) |
| NIST ACVP records | `slhdsa_byte_model_tests` runs five internal-interface records each at SHA2-128f, where all six functions use SHA-256, and at SHA2-192f, where F and PRF use SHA-256 and H, T_ℓ, PRF_msg and H_msg use SHA-512. The records run through `approvedPrimitives` and `approvedWireCodec`, once with the internal algorithms on byte vectors and once with the compiled `approvedAlgorithms`. Each set checks the public and secret keys from one key generation, the exact signature bytes of one deterministic and one hedged signing, and the verdicts of `External.verifyInternalWire` on one accepted and one rejected full-length signature. The full replay also checks SHA2-256f, the three slow sets and external pure and prehash records for all six sets. [ACVP driver](../../HashSigTest/SLHDSA/ByteModel.lean) · [Fixtures and provenance](../../HashSigTest/SLHDSA/ByteModelVectors/NOTICE.md) |
| External interface | At SLH-DSA-SHA2-128f and SLH-DSA-SHAKE-128f, `slhdsa_external_tests` generates a key pair and round-trips deterministic pure and prehash signatures. It also checks rejection on tampering, a wrong message and an overlong context. The encoded pure signature also verifies under the encoded key, and a trailing byte on either one is rejected. These are self-consistency checks, not NIST records. [External-interface tests](../../HashSigTest/SLHDSA/External.lean) |
| Wire format | At SHA2-128f, `slhdsa_data_codec_tests` verifies an encoded and decoded signature, rejects an extra byte at decoding, and rejects a same-length corruption at verification. [Wire tests](../../HashSigTest/SLHDSA/DataCodecTests.lean) |
| Security model | The test library bounds forgery under separate hash and signing caps using the SHA-2 address and key types. It models the tweakable hash, H_msg and PRF_msg as independent random oracles. A byte-level reduction for the concrete SHA-2 construction remains open. The single-oracle theorems in `Security/ByteBound` and `Security/Wire` use SHAKE even when given dimensions shared with a SHA-2 set. [strongUnforgeableAdvantage_sha2_le](../../HashSigTest/SLHDSA/CoverageBound.lean) · [Wire theorems](../../HashSig/SLHDSA/Security/Wire.lean) |

The reduced SHA2-128-24 profile lies outside FIPS 205 Table 2. Its `slhdsa_kat` checks a reference signature using the separate `Concrete.shaPrimitives` bundle. `LimitedProfile` records the parameters and target caps for the FIPS SHA-2 family at those dimensions. The structural SHA-2 forgery bound above uses three independent random oracles. A bound for the shared byte-level SHA-2 construction remains open. [Reduced bundle](../../HashSig/SLHDSA/Concrete/Instance.lean) · [Reference vector](../../HashSigTest/SLHDSA/Sha2KAT.lean) · [Profile data](../../HashSig/SLHDSA/Security/LimitedProfile.lean)

The archived standard-model certificate accepts component adversaries supplied by the caller. For every forger the reduced-profile fixture constructs such a certificate with a bound of at least one. A nontrivial standard-model bound requires reductions from the forger to the component games and bounds on their advantages. [Archived certificate](https://github.com/Verified-zkEVM/VCVio/blob/779c38122cf85b638983eb1c5b6770a5d42c512a/HashSig/SLHDSA/Security/Composition.lean#L423) · [Reduced-profile fixture](https://github.com/Verified-zkEVM/VCVio/blob/779c38122cf85b638983eb1c5b6770a5d42c512a/HashSigTest/SLHDSA/LimitedProfile.lean#L811)

## Reading the source tree

- Begin in `GeneralScheme` for the standard. `Scheme` and `Hypertree` also expose a depth-one construction with a proved compatibility relation. [Depth-one compatibility](../../HashSig/SLHDSA/DepthOneCompatibility.lean)
- `Security` contains the structural reduction, component witnesses, concrete estimates and the byte-wire transport. `Security/Profile` provides a parameter- and mode-specific interface. `Graph` and `SecretProvider` support experiments which record hash inputs or change the source of secret values. [Profile interface](../../HashSig/SLHDSA/Security/Profile.lean) · [Profile and provider examples](../../Examples/SLHDSA)
- In `SHAKE128s`, start at `Statement/Theorems` for a result, `Statement/Game` for the success event and counts, and `Bridge` for representation and budget transport. `Proof/ActualWork` contains the execution accounting and probability argument. [Game](../../HashSig/SLHDSA/SHAKE128s/Statement/Game.lean) · [Proof families](../../HashSig/SLHDSA/SHAKE128s/Proof/ActualWork)
- To adapt a component or a security result, start from the roadmap's table of customizations. Its rows cover request framing, a cost observation, a context or answer adapter, a scalar cost policy, the parameter set and signing mode, a FORS secret provider, and graph programming and sampling. For each change, the table names the API, usually an example, and the conditions to keep before choosing a numerical theorem. `WeightedPolicy` charges each signing attempt one and each adversary or verifier hash one plus its input length. It compares that policy event by event with the joint-work policy. `ContextRejection` keeps the reply and charge of a rejected signing attempt at the signing-view boundary. `ContextObservation` attaches a fixed context and converts public answers while the replies, verifier result, cost, query log and cache stay together. [Adaptation table](../design/slh-dsa-status-and-roadmap.md#reusing-slh-dsa-components-and-security-results) · [Weighted policy](../../Examples/SLHDSA/WeightedPolicy.lean) · [Its certificates](../../Examples/SLHDSA/WeightedPolicy/Certificates.lean) · [Context rejection](../../Examples/SLHDSA/ContextRejection.lean) · [Context observation](../../Examples/SLHDSA/ContextObservation.lean)
- `C13` is a separate Keccak-based variant with WOTS+C and FORS+C. Its parameter choices and known-answer test belong to that construction. [C13 parameters](../../HashSig/SLHDSA/C13/Params.lean) · [C13 regression](../../HashSigTest/SLHDSA/C13KAT.lean)

### Sampling an answer tape

`DigestTape.padding` and `AnswerTape.iidTapeList` use `OracleComp.replicate`.
`OracleComp.map_ofFn_mOfFn_const` identifies the same draws collected as a tuple and read
back in order. The distribution of an independent uniform tuple follows from
`AnswerTape.evalDistEq_answerTape_uniformSample`. The expected cost of reading a prefix
uses the sum of the probabilities of reaching each position.

## Reproducing the evidence

`lake build HashSig` checks the proof library. `lake exe slhdsa_byte_model_tests` runs 25 pinned NIST ACVP internal-interface records and prints the count for each parameter set. Each of SHAKE-128f, SHAKE-192f, SHAKE-256f, SHA2-128f and SHA2-192f has five cases covering key generation, deterministic and hedged signing, and accepting and rejecting verification. These records cover selected inputs. The general correctness and security claims above have their own quantified Lean statements. The corpus records for SHA2-256f, the six slow sets and the external pure and prehash interfaces are not run. [Vector driver](../../HashSigTest/SLHDSA/ByteModel.lean) · [Fixtures and provenance](../../HashSigTest/SLHDSA/ByteModelVectors)

`scripts/check-slh-dsa-byte-vectors.py` takes the `gen-val/json-files` directory of a local ACVP-Server checkout at the pinned revision. `scripts/fetch-slh-dsa-acvp-corpus.py` downloads the six files it reads into such a directory. The checker checks every fixture against that corpus: the source digests, each record against the upstream case it names, and the selection rule. It also checks that each fixture has a NOTICE row and an entry in the executable's fixture table. The executable fails unless that table lists every fixture file exactly once. Both reject malformed fixtures: both require `"schema_version": 1` and reject a byte field that is not an even number of hexadecimal digits, and the checker also requires strict UTF-8 JSON, upper-case hexadecimal as upstream writes it, a FIPS 205 parameter set and each field's exact JSON type, so `1` is not `true` and `21.0` is not `21`. The executable names the fixture, record and field it rejects. Without the corpus, `scripts/test-slh-dsa-byte-vectors.py` runs every other check of the checker on every committed fixture and its NOTICE and driver entries, and on malformed variants, in CI and in `scripts/validate.sh`. Those tests do not compare record bytes with NIST's. A fixture whose rejected signature has an altered byte passes them, and the executable still rejects that signature. When a fixture, the NOTICE, the executable's driver or either script changes, the SLH-DSA Vector Provenance workflow fetches the corpus and runs the full check. `scripts/validate.sh --acvp` runs the same check locally. [Provenance check](../../scripts/check-slh-dsa-byte-vectors.py) · [Workflow](../../.github/workflows/slh-dsa-vectors.yml)

Run `lake build HashSigTest.ModuleAPI.QuantumStrongUnforgeability` to check the exact types of all
three public quantum bounds through `import HashSig`.
[Quantum API regression](../../HashSigTest/ModuleAPI/QuantumStrongUnforgeability.lean)

`lake test` includes the counted-game and wire-bridge executables, the exact coefficient-table comparison and the security contract checks. The examples illustrate how a downstream user can adapt a signing profile, FORS secret provider or cost policy. [Test driver](../../lakefile.lean) · [Examples](../../Examples/SLHDSA) · [Project history and outstanding work](../design/slh-dsa-status-and-roadmap.md)
