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
| Key generation and pure signing/verification, Algorithms 21, 22, 24 | `External.keygen` samples the three seeds. `keygenWithSeeds` accepts them as inputs. `signPureWithRandomizer` and `verifyPure` apply external framing. The context limit is 255 bytes. Deterministic signing sets the FIPS 205 pseudocode input *opt_rand* to the public seed. The message PRF then computes the signature field `R` from the secret PRF key, this input and the framed message. [External interface](../../HashSig/SLHDSA/External.lean) · [Approved wrappers](../../HashSig/SLHDSA/Concrete/Prehash.lean) |
| HashSLH-DSA, Algorithms 23, 25 | The descriptor-based interface exposes the digest and OID. The concrete layer selects the algorithm, checks the digest strength and provides the deterministic wrapper `signDeterministicApproved`. [Descriptor semantics](../../HashSig/SLHDSA/External.lean) · [Prehash instantiation](../../HashSig/SLHDSA/Concrete/Prehash.lean) |
| Section 11 and wire formats | Select an approved SHA2 or SHAKE primitive bundle and its matching canonical codec. These files connect typed keys and signatures to their byte representations. Shared hash implementations live under VCVio. [FIPS primitives](../../HashSig/SLHDSA/Concrete/FIPS.lean) · [Approved codecs](../../HashSig/SLHDSA/Concrete/Codec.lean) · [Shared hash algorithms](../../VCVio/Algorithms) |

## Choosing a security theorem

| What the caller knows | Entry point |
| --- | --- |
| A validated SHAKE parameter set, pure mode at a fixed valid context, and structural bounds on the adversary's hash and signing queries | Use `wireStrongAdvantage_le_securityBound_validatedParams` or its hedged counterpart. The structural analysis first separates the tweakable hash, message hash and message PRF. It accounts for these roles sharing byte inputs when it passes to a single SHAKE oracle. [Wire theorems](../../HashSig/SLHDSA/Security/Wire.lean) · [Bounds and coefficients](../design/slh-dsa-classical-rom-bound.md) |
| Deterministic SHAKE-128s, independent uniform key seeds, one shared 30-byte random oracle, per-request contexts, and an almost-sure work bound | Use `slhDsa_sufCma_le`. The cap adds signing attempts, direct adversary hashes and actual final-verifier hashes on each execution. Key generation and signing use the same oracle, but their hashes are excluded from the sum. The theorem assumes a signing lifetime of at most 2⁶⁴ attempts. Below 569, a separate zero-success theorem needs only the cap. [Actual-work theorems](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/StrongUnforgeability.lean) |
| Deterministic SHAKE-128s, fixed valid context, structural caps and the signing lifetime | `wireStrongAdvantage_le_jointWorkBound` takes the smaller of the two estimates on the same advantage. Its work allowance includes up to 3,824 final-verifier hashes. [Combined theorem](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/WireStrongUnforgeability.lean) |

The shared native construction and forgery classification feed two quantitative arguments. The structural route charges events against separate caps. The actual-work route keeps the terminal result, cache, signing log and costs together and bounds events using the work paid on that execution. The paper's 240-bit presentation receives the native result by transport. These bounds concern pure-mode signatures and classical random-oracle queries. HashSLH-DSA prehash framing has correctness and test coverage. A forgery bound for the external prehash interface remains open. [Joint-work proof guide](../design/slh-dsa-shake128s-suf-cma.md) · [Paper interface](../../HashSig/SLHDSA/SHAKE128s/Proof/WorkFinal.lean)

## SHAKE-128s quantum signature game

`QuantumGame.advantage` gives the strong-forgery probability for the deterministic
pure-mode game with coherent hash queries and classical signing requests.
[Game definition](../../HashSig/SLHDSA/SHAKE128s/Quantum/Game.lean) ·
[Model and review checklist](../design/slh-dsa-qrom-suf-cma.md)

## SHA-2 parameter sets

For all six FIPS 205 SHA-2 sets, `Concrete.approvedPrimitives` selects `Concrete.sha2Primitives`. F and PRF always use SHA-256. At the arities used by the scheme, H and T_ℓ use SHA-256 for 16-byte nodes and SHA-512 for 24- and 32-byte nodes. The same width-dependent choice applies to HMAC in PRF_msg and to the inner hash and MGF1 in H_msg. The generic correctness theorem `GeneralScheme.verifyInternal_signInternal` proves that honest signatures verify under generated keys for every choice of seeds, message and randomizer. [FIPS primitives](../../HashSig/SLHDSA/Concrete/FIPS.lean) · [Internal correctness](../../HashSig/SLHDSA/GeneralScheme.lean)

| Evidence | What it covers |
| --- | --- |
| Hash functions | `algorithm_tests` runs NIST examples for SHA-256, SHA-512 and HMAC. Its MGF1 regression cases come from the RFC 8017 counter construction. [Vector provenance](../../VCVioTest/Algorithms/HashVectors/NOTICE.md) |
| Section 11 functions | For each approved SHA-2 set, `slhdsa_primitive_tests` checks a fingerprint of the six function outputs on fixed inputs. The expected values come from an independent Python implementation of the Section 11 formulas. [Fingerprints and derivation](../../HashSigTest/SLHDSA/PrimitiveVectors/vectors.json) |
| Whole scheme | At SLH-DSA-SHA2-128f, `slhdsa_external_tests` generates a key pair and round-trips deterministic pure and prehash signatures. It also checks rejection on tampering, a wrong message and an overlong context. The repository runs no full-scheme NIST ACVP records for the six approved SHA-2 sets. [External-interface tests](../../HashSigTest/SLHDSA/External.lean) · [ACVP driver](../../HashSigTest/SLHDSA/ByteModel.lean) |
| Wire format | At SHA2-128f, `slhdsa_data_codec_tests` verifies an encoded and decoded signature, rejects an extra byte at decoding, and rejects a same-length corruption at verification. [Wire tests](../../HashSigTest/SLHDSA/DataCodecTests.lean) |
| Security model | The test library bounds forgery under separate hash and signing caps using the SHA-2 address and key types. It models the tweakable hash, H_msg and PRF_msg as independent random oracles. A byte-level reduction for the concrete SHA-2 construction remains open. The single-oracle theorems in `Security/ByteBound` and `Security/Wire` use SHAKE even when given dimensions shared with a SHA-2 set. [strongUnforgeableAdvantage_sha2_le](../../HashSigTest/SLHDSA/CoverageBound.lean) · [Wire theorems](../../HashSig/SLHDSA/Security/Wire.lean) |

The reduced SHA2-128-24 profile lies outside FIPS 205 Table 2. Its `slhdsa_kat` checks a reference signature using the separate `Concrete.shaPrimitives` bundle. Its security corollary requires a certificate for the component advantages. The supplied fixture yields a bound of at least one, which gives no quantitative restriction on forgery probability. [Reduced bundle](../../HashSig/SLHDSA/Concrete/Instance.lean) · [Reference vector](../../HashSigTest/SLHDSA/Sha2KAT.lean) · [Profile corollary](../../HashSig/SLHDSA/Security/LimitedProfile.lean)

## Reading the source tree

- Begin in `GeneralScheme` for the standard. `Scheme` and `Hypertree` also expose a depth-one construction with a proved compatibility relation. [Depth-one compatibility](../../HashSig/SLHDSA/DepthOneCompatibility.lean)
- `Security` contains the structural reduction, component witnesses, concrete estimates and the byte-wire transport. `Security/Profile` provides a parameter- and mode-specific interface. `Graph` and `SecretProvider` support experiments which record hash inputs or change the source of secret values. [Profile interface](../../HashSig/SLHDSA/Security/Profile.lean) · [Profile and provider examples](../../Examples/SLHDSA)
- In `SHAKE128s`, start at `Statement/Theorems` for a result, `Statement/Game` for the success event and counts, and `Bridge` for representation and budget transport. `Proof/ActualWork` contains the execution accounting and probability argument. [Game](../../HashSig/SLHDSA/SHAKE128s/Statement/Game.lean) · [Proof families](../../HashSig/SLHDSA/SHAKE128s/Proof/ActualWork)
- `C13` is a separate Keccak-based variant with WOTS+C and FORS+C. Its parameter choices and known-answer test belong to that construction. [C13 parameters](../../HashSig/SLHDSA/C13/Params.lean) · [C13 regression](../../HashSigTest/SLHDSA/C13KAT.lean)

## Reproducing the evidence

`lake build HashSig` checks the proof library. `lake exe slhdsa_byte_model_tests` runs fifteen pinned NIST ACVP internal-interface records across SHAKE-128f, SHAKE-192f and SHAKE-256f, including deterministic and hedged signing and both accepted and rejected signatures. These records cover selected inputs. The general correctness and security claims above have their own quantified Lean statements. [Vector driver](../../HashSigTest/SLHDSA/ByteModel.lean) · [Fixtures and provenance](../../HashSigTest/SLHDSA/ByteModelVectors)

`lake test` includes the counted-game and wire-bridge executables, the exact coefficient-table comparison and the security contract checks. The examples illustrate how a downstream user can adapt a signing profile, FORS secret provider or cost policy. [Test driver](../../lakefile.lean) · [Examples](../../Examples/SLHDSA) · [Project history and outstanding work](../design/slh-dsa-status-and-roadmap.md)
