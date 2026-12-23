# SLH-DSA formalization: status and roadmap

For the implementation of FIPS 205 Algorithms 1–25, conformance proofs and executable tests,
start with the [SLH-DSA guide](../agents/slh-dsa.md). The [general ROM bounds](slh-dsa-classical-rom-bound.md)
and [SHAKE-128s proof guide](slh-dsa-shake128s-suf-cma.md) give the public security statements
and their resource assumptions. This roadmap records the development against the original
[FIPS 205 generalization plan](slh-dsa-fips205-generalization.md).

A capability is listed as DONE only when its source and validation are on `main`. Open pull
requests are named as such. The standard-model composition, which bounds EUF-CMA by the
advantages of component hash-function adversaries, is not on `main`. Its component adversaries are
supplied by the caller rather than constructed from the forger, so a certificate with a bound of at
least one exists for every forger, and it is kept as research work on the branch
`slhdsa/standard-model`. A useful standard-model bound requires explicit reductions from the forger
to the component games and bounds on the resulting adversaries' advantages. `main` keeps the scheme
experiments, the exact forgery-game partitions, the witness translations, the canonical games and
the SP 800-230 profile data that composition is built on. [Archived certificate](https://github.com/Verified-zkEVM/VCVio/blob/779c38122cf85b638983eb1c5b6770a5d42c512a/HashSig/SLHDSA/Security/Composition.lean#L423) · [Certificate with bound at least one](https://github.com/Verified-zkEVM/VCVio/blob/779c38122cf85b638983eb1c5b6770a5d42c512a/HashSigTest/SLHDSA/Composition.lean#L1045)

PR #766 adds an unconditional SUF-CMA bound, and with it EUF-CMA at the same bound, in the
classical random-oracle model
([below](#classical-random-oracle-bound-merged-766)). It merged as
`55c29f083ccde8850b4a0dc5a7d5d13ff5cc1dc8` on 2026-10-24. The specialized SHAKE-128s
development merged the next day in `9b4e1a0307414994c5fe7b136d4c52cdd39333fa`.
On 2026-11-27, #1009 merged the native FIPS byte-game proof and its transport to the paper
transcription at `040dbc64`. [Specialized integration #912](https://github.com/Verified-zkEVM/VCVio/pull/912)
· [Consolidated proof #1009](https://github.com/Verified-zkEVM/VCVio/pull/1009)

## Where the work lives

| Area | Modules | Validation |
|---|---|---|
| Parameters, positions, addresses, primitive interfaces | `HashSig/SLHDSA/Params.lean`, `FipsParams.lean`, `Position.lean`, `Address.lean`, `Encoding.lean`, `EncodingLemmas.lean`, `Primitives.lean` | `HashSigTest/SLHDSA/Params.lean`, `Position.lean` |
| Components (WOTS+, XMSS, FORS) | `Wots.lean`, `WotsChecksum.lean`, `WotsEncoding.lean`, `Xmss.lean`, `Fors.lean`, `*Conformance.lean`, `Concrete/{Wots,Xmss,Fors,Hypertree}.lean` (checked SHA-2 address domains) | `slhdsa_wots_tests`, `slhdsa_xmss_tests`, `slhdsa_fors_tests`, `HashSigTest/SLHDSA/{Wots,WotsEncoding,Xmss,Fors}.lean` |
| General hypertree and scheme | `HypertreeGeneral.lean` (+ `QueryBound.lean`), `GeneralScheme.lean`, `GeneralSchemeQueryBound.lean`, `DepthOneCompatibility.lean` | `slhdsa_hypertree_tests`, `HashSigTest/SLHDSA/HypertreeGeneral.lean`, `GeneralScheme.lean` |
| Depth-one compatibility scheme | `Hypertree.lean`, `Scheme.lean`, `RandomOracle.lean`, `Oracle.lean` | `HashSigTest/SLHDSA/Hypertree.lean`, `Oracle.lean`, `Scheme.lean` |
| Wire codecs | `Codec.lean`, `Concrete/Codec.lean` | `slhdsa_data_codec_tests` |
| Concrete primitives (12 FIPS sets) | `VCVio/Algorithms/Sha2.lean`, `VCVio/Algorithms/Keccak.lean`, `Concrete/FIPS.lean`, `Concrete/Instance.lean`, `Concrete/Prehash.lean` | `algorithm_tests` (+ `VCVioTest/Algorithms/HashVectors/`), `slhdsa_primitive_tests` (+ `PrimitiveVectors/`). The separate `slhdsa_kat` exercises the reduced SHA2-128-24 instance. |
| C13 variant (WOTS+C/FORS+C, keccak256, `d = 2`) | `C13/{Params,Primitives,WotsC,ForsC,Xmss,Hypertree,Scheme,Concrete}.lean` | `slhdsa_c13_kat` |
| External interfaces (Alg. 21–25) | `External.lean` | `slhdsa_external_tests` |
| Security packaging | `Security.lean` (primitive families as `TweakableHash`/`PRFScheme`), `MerkleExtractor.lean` | — |
| Security lane, slices 1–5 (on `main`) | `Security/TargetCounts.lean`, `Security/ReachableTargets.lean` (#630); `Security/EncodedTargets.lean` (#631); `WotsInjectivity.lean` (#665); `Security/TraceTargets.lean` (#666); the consolidated second-round review fixes for those four, including `VCVio/OracleComp/QueryTracking/{QueryBound,LoggingOracle}.lean`'s `AllQueriesSatisfy` (#680, `0a1ff722`); `Security/ComponentTraces.lean` (#682, `630301f3`) | `slhdsa_target_ledger_tests`, `slhdsa_encoded_ledger_tests`, `slhdsa_trace_target_tests`, `slhdsa_component_trace_tests` |
| Security lane, slice 6 (on `main`) | `Security/CanonicalGames.lean` (#683) | `slhdsa_canonical_game_tests` |
| Security lane, slices 7–8 | `Security/{WotsWitnesses,ForsWitnesses,XmssWitnesses,HypertreeWitnesses,SchemeWitnesses,HmsgWitnesses,SufResidual,SchemeGames,SufPartition}.lean` (#685–#718, on `main`); `Security/LimitedProfile.lean` (#723, profile data) | Owning witness, residual, scheme-game, SUF-partition, canonical-game-cap and profile executables in `lake test` |
| Byte-level SHAKE model and bound (#766) | `Security/RomConformance.lean`, `Security/ByteModel.lean`, `Security/ByteConformance.lean`, `Security/ByteRouter.lean`, `Security/RunProvenance.lean`, `Security/ByteClash.lean`, `Security/PrfKeyBound.lean`, `Security/HedgedKeyBound.lean`, `Security/WeakKeyBound.lean`, `Security/ByteRedirect.lean`, `Security/ByteLinkedRun.lean`, `Security/ByteLinkedView.lean`, `Security/HonestTransfer.lean`, `Security/ByteLinkedBound.lean`, `Security/LinkedHazards.lean`, `Security/ByteBound.lean` | `slhdsa_byte_model_tests` (+ `ByteModelVectors/`), `HashSigTest/SLHDSA/{ByteRouter,ByteClash,PrfKeyBound,HedgedKeyBound,WeakKeyBound,ByteRedirect,ByteLinkedRun,ByteLinkedView,ByteLinkedBound,LinkedHazards,ByteBound}.lean` |
| Generic hash games consumed | `VCVio/CryptoFoundations/HardnessAssumptions/TweakableHash/*.lean`, `KeyedHash/ITSR.lean`, `VCVio/CryptoFoundations/SignatureAlg.lean` | `VCVioTest/SMDT*.lean` |

Every SLH-DSA test executable is registered in the `@[test_driver] script test` of `lakefile.lean`
and runs from the single `lake test` step of `.github/workflows/build.yml` (#654 replaced the
per-executable steps). That script builds `VCVioTest`, `LatticeCryptoTest`, and `HashSigTest`
first, which is where the test modules with no executable are compiled, and its output is piped
through `scripts/check-warning-log.py`, so a warning under `HashSigTest/` fails the job like a
proof-library warning does (#679 added the same pass to the local script). `linting.yml` runs
`lake lint -- --style-only`. Since #702, `scripts/lint.py` constructs temporary import roots
covering the proof libraries, `Interop`, and every test module, including leaf test modules.
It passes those roots to the upstream source linter, whose inputs are import lists. This fixes
the coverage limitation recorded in issue #629 item 4. In `build.yml`'s
`check_imported` job, `scripts/check-imports.sh` regenerates every umbrella module and fails if any
of them changes, in place of the former per-library `lake exe mk_all --check` steps, and
`scripts/check-expose-boundary.sh` caps the number of broadly exposed files per library (new
modules use a plain `public section` with per-declaration `@[expose]`); in the build job,
`lake exe axiomsweep --check` holds the axiom and `sorry` footprint at zero, with no
baseline or allowlist. `scripts/validate.sh` runs that per-PR gate
locally in CI's order, with `--lint`, `--test`, `--ffi`, and `--axioms` selecting the slower
passes.

## Reusing SLH-DSA components and security results

For an approved parameter set or signing mode, begin with
[Security.Profile](../../HashSig/SLHDSA/Security/Profile.lean) and its original ROM budget. For the specialized deterministic SHAKE-128s shared-work certificate, begin with
`SharedExperiment.Certificates` and its joint budget. For a changed construction, request policy
or observation, use the corresponding row below and discharge the transport obligations before
selecting a numerical theorem.

| Customization | API and ordinary example | Conditions to retain |
|---|---|---|
| Requests, replies and wire framing | `SignatureAlg.SigningView`, `readback`, `returnedPairs`, `Fresh`; `SLHDSA.SigningView.fromInternalPure`; [ContextRejection](../../Examples/SLHDSA/ContextRejection.lean) | Supply actual keygen/sign/verify programs, a reply decoder and a partial request encoding with the relevant validity/injectivity laws. Candidate signatures and raw replies retain separate types. |
| Additive execution observations | `SigningView.Event`, `countedExperiment`, `Observation`; [CountedExperiment.CostMap](../../VCVio/CryptoFoundations/SignatureAlg/CountedExperiment/CostMap.lean), `countedExperiment_mapCost` | An event-to-cost function into an additive monoid; a cost homomorphism maps the complete observation. Reweighting alone supplies no numerical budget transport. |
| Context or full-answer adapters | [SharedExperiment.Wire](../../HashSig/SLHDSA/SHAKE128s/Bridge/SharedExperiment/Wire.lean), [AnswerRepresentation](../../HashSig/SLHDSA/SHAKE128s/Bridge/SharedExperiment/AnswerRepresentation.lean); [ContextObservation](../../Examples/SLHDSA/ContextObservation.lean) | Wire context attachment uses a valid fixed `PureContext` and the existing generated-key FIPS algorithms. Answer conversion uses the same programs/adversary, a per-input answer equivalence, sampler pushforward and pointwise policy pullback. |
| A scalar policy with existing shared-work bounds | [SharedExperiment.ScalarPolicy](../../HashSig/SLHDSA/SHAKE128s/Bridge/SharedExperiment/ScalarPolicy.lean), `cap_transport`, `success_probability`; [WeightedPolicy](../../Examples/SLHDSA/WeightedPolicy.lean) | Supply `policy : Event Output → Nat`. For inequalities/cap/security transport prove `∀ event, selectedWork (sourcePolicy event) ≤ policy event`. Joint projection, continuation and success equalities need no domination premise. |
| Approved parameters and signing mode | `SLHDSA.Security.ShakeProfile`, `.algorithm`, `.boundEvaluator`, `.strongUnforgeableAdvantage_le_boundEvaluator`; [Profiles](../../Examples/SLHDSA/Profiles.lean) | An approved SHAKE set (the examples use 128s/192f), deterministic or hedged mode, valid fixed context and original `RomQueryBound qh qs`. Use the matching mode's evaluator with its seed/randomizer terms. |
| Effectful FORS secret providers | `SecretProvider.Observation`, `Security.ProviderObservation`; [ForsProvider](../../Examples/SLHDSA/ForsProvider.lean) | Interpret the actual `oracleSecret` and `PublicHash` callbacks with a common handler. Signature, provider-inclusive ordered cost and final cache remain joint; a different provider's security assumptions need justification. |
| Deterministic graph programming or sampling | `Security.GraphProgramming.signing_program`; `Security.ForsGraphSampling.signing_from`, `.shake128s`, `.shake192f`; [ForsGraph](../../Examples/SLHDSA/ForsGraph.lean) | Canonical deterministic schedules discharge dependency obligations without widths/freshness. Sampling requires `Widths` and `FreshFor` for the actual cache; approved empty-cache clients discharge them. |

`ContextRejection` keeps a rejected attempt's actual `none` reply and charge, then continues on
`none` with chronological log/cost concatenation. Its invalid final frame returns `false` with
zero internal verifier work. These statements use a supplied internal algorithm and canonical
codec; compiling the examples does not execute a full signer or keygen.

Use `countedExperiment_wire_eq_externalView` and its `run_bind` companion for the fixed-context
adapter. The shared security game itself retains each request's message/context and rejects
oversized contexts; it has no fixed-context premise. The answer adapter's
`answerRepresentation_joint` and `answerRepresentation_sourceJoint` retain candidate, chronological
raw replies, verifier result, ordered additive cost, chronological public query-answer log and
mapped final warm cache together. Generic `countedExperiment_relabel` and
`countedExperiment_world_transport` live in `CountedExperiment.Relabel` and its `.RandomOracle`
child. Supply the policy square `policyR event = policyS (relabelEvent event)` and the actual
sampler pushforward; the specialized full 30-byte SHAKE-128s equivalence supplies its sampler law.
These are same-program laws, not keygen replacement, private-draw reordering or private-seed trace
equivalences, and do not establish a padding/truncation equivalence.

Provider/graph costs are component observations, not an automatic adversary security budget.
Generic traversal programming requires input dependency congruence, `ReadBeforeWrite`,
`AgreesOutside` and target-consistent writes; canonical FORS schedules discharge them and preserve
unscheduled cells. Programming retains cache writes in order, including repeated keys. Sampling
needs freshness of the scheduled inputs in the supplied cache and canonical duplicate freedom.
Both retain full `m`-byte cache answers while cells use `n`-byte prefixes; prefix uniformity is a
separate claim. The 192f Profile/provider/graph examples use their own parameter-dependent oracle
carriers, not the specialized 128s full-30-byte representation or its 127-bit certificate.

Choose the strongest eligible **existing** certificate after matching its success event, model,
seed/randomizer regime and budget. Import numerical leaves explicitly:
[SharedExperiment.Certificates](../../HashSig/SLHDSA/SHAKE128s/Bridge/SharedExperiment/Certificates.lean)
and [SharedCertificates](../../Examples/SLHDSA/SharedCertificates.lean) show the original shared
selected-work `q` statements. For `q < 569`, use the matching `advantage_eq_zero_model` or
`advantage_eq_zero_fips`: advantage is zero, with no positive-q or signing-lifetime premise.
For every natural `q`, `SharedExperiment.advantage_le_jointWorkBound` gives the piecewise
bound at an almost-sure joint work cap `q` and an almost-sure lifetime of at most `2^64`
signing attempts. Its `advantage_le_127` corollary gives `advantage ≤ q / 2^127` for
`1 ≤ q`. These certificates use deterministic SHAKE-128s, independent
uniform seeds, the shared full 30-byte ROM and the original empty cache. Operational laws with
arbitrary warm caches do not extend certificate scopes.

Selected work counts signing attempts, direct adversary hashes and verifier hashes jointly on
the actual execution. Within that experiment, keygen/signer hashes and private draws **execute**,
but are excluded from that selected sum. `ScalarPolicy.cap_transport` uses eventwise domination to transport an
almost-sure scalar cap to this original cap at the **same `q`** on the same joint execution.
An expectation cap or unrelated marginal bound is insufficient. Import
[ScalarPolicy.Certificates](../../HashSig/SLHDSA/SHAKE128s/Bridge/SharedExperiment/ScalarPolicy/Certificates.lean)
for `ScalarPolicy.advantage_le_jointWorkBound` and its zero-success and 127-bit
corollaries, with the corresponding lifetime and budget hypotheses.

`WeightedPolicy` charges every signing attempt 1, including rejection, and direct adversary/
verifier public hashes `1 + rawInput.length`. Repeats, cache hits and losing verification are
charged; keygen/signer hashes and private draws cost zero in this example. Its explicit
[certificate child](../../Examples/SLHDSA/WeightedPolicy/Certificates.lean) discharges domination
internally for its concrete certificates.
`zero_policy_not_dominate` demonstrates why arbitrary weights need that proof.

Profile's original `(qh, qs)` metric and mode-specific evaluator remain separate from joint
selected-work `q`. For the existing deterministic SHAKE-128s wire game at a valid fixed context,
with independent uniform seeds and the shared 30-byte ROM, use
`SLHDSA.SHAKE128s.wireStrongAdvantage_le_jointWorkBound`. It takes `adv.RomQueryBound qh qs`
and `qs ≤ signingLimit` (`2^64`) and gives the minimum of the general SHAKE bound, including
its weak-seed term, and `jointWorkBound (qh + qs + 3824)`. The `wireStrongAdvantage_le`
corollary uses the linear term `(qh + qs + 3824) / 2^127`. [Wire bounds](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/WireStrongUnforgeability.lean)

The WOTS+ checksum reduces the universal allowance for chain calls
from 525 to 510 per layer across seven hypertree layers.
For a changed policy or model, supply a transport matching the success event, model and budget
meaning before combining numerical bounds; an arbitrary new policy has no automatic minimum.
Per-seed/distributed-seed, randomizer, hedged and refined weak-seed results retain their own
hypotheses rather than acquiring a global signing-lifetime restriction. These examples assert
no tighter numerical bound or new 192f exponent. For ordinary versus strong freshness, use
`CountedExperiment.Unforgeability`'s `ofTotal_countedUnforgeableAdvantage` and
`ofTotal_countedStrongUnforgeableAdvantage`, with the existing
`SignatureAlg.unforgeableAdvantage_le_strongUnforgeableAdvantage`; proof-recovery test declarations
are not downstream API entrypoints.

For nested finite families, PolyFun supplies the proved compiler rule `Fin.cases_eq_casesDirect`
and its `Fin.cons` and `Matrix.vecCons` specializations in `ToCslib.Data.Fin.Cases`.
The same declarations are available through VCVio's compatibility import. The SHAKE-128s
scheme uses that import when compiling `sequenceFin`. The registered compiler test executes
the 32-entry nested case and checks its sum of 1024. [Compatibility module](../../ToMathlib/Compiler/FinCases.lean)

### Canonical codecs and API migration

For a parameter-dependent wire representation, use
[SLHDSA.Codec](../../HashSig/SLHDSA/Codec.lean): `encodeSignature`, `decodeSignature`,
`decodeSignature_encode`, `decodeSignature_eq_ok_iff` and `encodeSignature_injective`.
Decoding consumes one complete signature and rejects short, long or trailing input. The paper's
[Encoding](../../HashSig/SLHDSA/SHAKE128s/Encoding.lean) supplies the complete
`SLHDSA.SHAKE128s.Bridge.signatureEquiv` between the native and paper structured signatures;
its `Signature.toBytes` and `Signature.fromBytes?` use that canonical codec.
[Proof.Signature](../../HashSig/SLHDSA/SHAKE128s/Proof/Signature.lean) provides
`Signature.toBytes_length` and `Signature.fromBytes_toBytes`;
[Proof.SignatureCanonical](../../HashSig/SLHDSA/SHAKE128s/Proof/SignatureCanonical.lean)
provides the all-raw `Signature.toBytes_fromBytes` fact.

In `SLHDSA.SHAKE128s.Signature`, `card`, `encodeFixed`, `encodeFixed_injective` and
`encodeFixed_bijective` are retired. Their callers need to select the canonical codec facts above;
there are no compatibility aliases or identical-type replacements for every helper. The three
`Finite` signature instances remain. Callers of the separate paper byte parser, component
serializers or offset lemmas should likewise use complete-signature encoding/decoding and the
representation equivalence. These API changes preserve the original final security bounds and
their semantic domains.

`SLHDSA.SHAKE128s.SigningFaithful.sign_eq_map` needs `Monad` and `HasQuery HashSpec`, with its
signing equation unchanged. Its unused `LawfulMonad` argument is removed. Fully explicit
`@SigningFaithful.sign_eq_map` applications may need to remove that instance argument.

For data and representation facts, import the narrow leaves
[Statement.Requests](../../HashSig/SLHDSA/SHAKE128s/Statement/Requests.lean),
[Statement.Types](../../HashSig/SLHDSA/SHAKE128s/Statement/Types.lean),
[FIPS205.Params](../../HashSig/SLHDSA/SHAKE128s/FIPS205/Params.lean) or
[Representation](../../HashSig/SLHDSA/SHAKE128s/Representation.lean). They avoid the paper
algorithms and compiler override. The full `Encoding` module imports the native codec's
algorithm dependencies. For request framing alone,
`SignatureAlg.SigningView.Encoding.sign` and `.verify` accept the component functions directly,
independently of key generation.

### Counted-game API migration

[Statement.Game.Data](../../HashSig/SLHDSA/SHAKE128s/Statement/Game/Data.lean) owns the `Game`
carriers, external schemes, adversaries, raw logs and outcomes without selecting an experiment.
[Statement.Game.Counted](../../HashSig/SLHDSA/SHAKE128s/Statement/Game/Counted.lean) owns execution.
`Game.runPhase` keeps its qualified name, program/key arguments and arbitrary initial raw log.
The ten source-policy/observation names exported by `Bridge.SharedExperiment.Defs` likewise
remain usable through that bridge namespace.

The separate `Game.CountedRun`, `Game.signingOracle` and `Game.phaseHandler` plumbing is retired.
For a complete client phase, use `Game.runPhase scheme sk program signed`. For a signer callback,
use `SignatureAlg.SigningView.countedSigningOracleUsing` with the actual `scheme.sign sk` and
policy; `countedHandlerUsing` also handles ambient client queries. Their callback/handler
computations use `LoggedCostM`, a chronological log writer over additive cost, rather than the
former additive cost writer over signing-log state. For a callback/handler computation in that
form, `Game.Counted.legacyRun` adapts it back to
`AddWriterT Counts (StateT SigningLog (OracleComp (World Output)))` at cost carrier `Counts`;
its run law retains the supplied prefix. The adapter and its representation-only run laws no
longer require an unused cost-monoid argument; fully explicit applications may need to omit that
instance. These are explicit adaptations, not drop-in aliases.
`countedPhaseUsing` returns `CostM spec C (α × QueryLog (Request →ₒ Reply))`, with the log already
paired with the client result inside the cost writer. Use `Game.runPhase` for the former complete
phase interface; do not apply `legacyRun` directly to `countedPhaseUsing`.
The concrete paper `Security.CountedRun` and `Security.signingOracle` remain specialized APIs.

Existing generic `countedSigningOracle`, `countedHandler`, `countedPhase` and `countedExperiment`
keep their view/key/policy interfaces. The new callback forms accept the signer directly;
`countedAfterKeygen` runs the client and final verifier at supplied keys. Whole-experiment
execution continues to include key generation.

Proofs that unfolded the former phase machinery can use `Game.runPhase_bind`,
`Game.runPhase_query_world`, `Game.runPhase_query_sign` and `Game.afterKeygen_eq_runPhase` from
[Statement.Game.QueryBudget](../../HashSig/SLHDSA/SHAKE128s/Statement/Game/QueryBudget.lean).
`Bridge.simulateQ_relabel_adversaryPhase` now states the phase equation using additive `Counts`;
its former explicit writer-run result used `Multiplicative Counts`. Callers retaining that
presentation must adapt the cost conversion. Import
[SharedExperiment.Recorded](../../HashSig/SLHDSA/SHAKE128s/Bridge/SharedExperiment/Recorded.lean)
for `Game.experimentBySource_eq_countAllHashes` or `recordedProgram`: `Observation` now imports
`Defs` directly and no longer supplies those declarations transitively.

## Milestone status ledger

The original milestone ledger and G1–G10/primitive-assumption gate diagnoses below describe
`origin/main` at `fb4a312d5778b247fb9105b54e3ae01b08004d40`. Preserve that historical snapshot:
#766 subsequently added the general-depth ROM scheme, security results and wider executed vectors
described in the current classical-ROM section. Its merged commit
`55c29f083ccde8850b4a0dc5a7d5d13ff5cc1dc8` extends that snapshot. The independently scoped #886
follow-up subsequently merged as `96754a37e739270ac5bb8fe7deaeafef6964b688`. The added #766 and
#886 rows use their verified GitHub merge times; the older rows retain their historical records. The outstanding primitive-assumption reduction and full FIPS
conformance gates are separate from the classical-ROM security theorem.

"Merged" means one thing throughout this document and is checkable from a clone: the pull
request's squash-merge commit, located by `git log origin/main --grep='(#N)'`, is an ancestor of
the indicated snapshot under `git merge-base --is-ancestor`. Every commit in the table below
satisfies that ancestry test against the newer #886 merge revision. This does not re-audit the
older rows' merge timestamps or the original milestone/gate diagnoses.
The one thing not checkable from a clone is the stacking order, which is each pull request's base
branch on GitHub. No head of an open pull request is quoted anywhere: a head is whatever was last
pushed, so a quoted one goes stale without notice.

| PR | Squash merge commit | Merged at (UTC) |
|---|---|---|
| #683 | `99886dfc8fd1dc3b6ed1404df357bb910c9e7ab1` | 2026-09-15T23:31:24Z |
| #685 | `5df83a41de6053e6af26724e8d3915fc49ab7b50` | 2026-09-16T00:23:40Z |
| #689 | `fe33eb5de6c4a4a9602169b7ccfc0a1a86c1cfb2` | 2026-09-16T01:13:09Z |
| #692 | `6b8e8d74bbd6a2f83282de27834ba68ee35874d1` | 2026-09-16T02:03:49Z |
| #697 | `dfc7ff078f3dbca0e71c40e289b9db175ab7ce16` | 2026-09-16T02:51:39Z |
| #699 | `b4b4effc048daba3ccaf7d89e7115b93be4a3491` | 2026-09-16T03:38:27Z |
| #700 | `218d95011fdcc01613bddc9a48e6a5f0d7312585` | 2026-09-16T08:31:05Z |
| #701 | `0702339971eee017ed8dfaa17954b9423a0537f0` | 2026-09-16T09:17:02Z |
| #708 | `1efc8f398dffe9eda6e693616ecd4c6701cd1dd7` | 2026-09-16T10:08:04Z |
| #715 | `43e7e96f8a01d1fd2e13be8816b4d3d3074a0c0b` | 2026-09-16T10:54:59Z |
| #718 | `4ae9371b6a803918adcd787a10b8c1226ebc34f5` | 2026-09-16T11:51:52Z |
| #723 | `7863088c70f06ea5cbec8b26d309624ecdb1e1b1` | 2026-09-16T12:24:09Z |
| #766 | `55c29f083ccde8850b4a0dc5a7d5d13ff5cc1dc8` | 2026-10-24T17:38:57Z |
| #886 | `96754a37e739270ac5bb8fe7deaeafef6964b688` | 2026-10-24T21:49:55Z |

| Milestone | Status | Landed in | Realized by | Gap against the plan's wording |
|---|---|---|---|---|
| G1 valid parameters, all FIPS sets | DONE | #593 | `Params`, `Params.Valid`, `ValidatedParams`, `FipsParameterSet` (12), `LimitedParameterSet`, `FipsParams` | none |
| G2 digest and layer-index calculus | DONE | #595 | `DigestParts`, `splitDigest`, `LayerPosition` (`initial`, `next`, `atLayer`, `toAdrs`), `forsAdrs` | layer is a field of `LayerPosition`, not an index; an allowed normalization |
| G3 intrinsic signature shapes | DONE | #602 | `ForsTreeSigCore`, `ForsSigCore`, `XmssSigCore`, `HtSigCore`, `SignatureCore` | none |
| G4 general hypertree | DONE | #603 | `GeneralHypertree.signM/rootM/pkFromSigM/verifyM`, `verify_sign`, `HypertreeGeneral/QueryBound.lean` | none |
| G5 general internal scheme | DONE | #617 | `keygenInternalM/signInternalM/verifyInternalM`, `verifyInternal_signInternal`, `DepthOneCompatibility` | the depth-one bridge for signing, `signInternalM_toOneLayer_eq`, is not an equality with `slhSignInternalM`: the general signer's trace carries one additional, discarded XMSS recovery. Consumers must use that form |
| G6 exact wire codecs | DONE | #619 | `WireCodec`, `signatureCodec`, `WireLayout.*` slice theorems, `Concrete.approvedWireCodec`, legacy-decoder reconciliation | same-length tamper test at the six `s` sets (issue #629 item 3) |
| G7 SHA2 and SHAKE suites | DONE | #626 | `sha2Primitives`, `shakePrimitives`, `approvedPrimitives`, `Sha2Address`, `sha2AdrsKey_injective_of_domain`, `compressSha2_injective_of_fits` | several primitives, among them SHA-384, SHA-512/224, SHA-512/256, and both MGF1 variants, are regression-pinned rather than covered by independent NIST vectors (`VCVioTest/Algorithms/HashVectors/NOTICE.md`); abstract `F`/`T₁` identification at arity 1 (#629 item 1) |
| FORS and hypertree conformance ports | DONE | #627, #628 | `ForsConformance.lean`, `HypertreeConformance.lean`, typed trajectory traces, concrete address bounds | none |
| G8 external interfaces and prehash | DONE | #611 | `External.lean` (`requireContext`, `signPure*`, `verifyPure*`, prehash variants), `Concrete/Prehash.lean` (12 ACVP names, OIDs), pinned `opt_rand = PK.seed` | The byte-model ACVP cases exercise internal signing. Full-corpus external-interface testing belongs to G10. |
| G9 efficient refinement-linked execution | NOT MERGED | frozen branch `feat/slhdsa-g9-efficient-execution-20260831`, tip `0529cefa` (still hosted) | branch-only `HashSig/SLHDSA/Execution.lean` with the full `*_eq_spec` refinement chain | the frozen branch carries stale pre-merge copies of the G4–G8 files; re-slice it instead of rebasing the whole branch (see below) |
| G10 ACVP and KAT coverage | Partial | `slhdsa_byte_model_tests`, `slhdsa_primitive_tests`, `slhdsa_external_tests`, `slhdsa_data_codec_tests`, `Sha2KAT.lean`, `C13KAT.lean` | The driver runs 25 NIST ACVP internal-interface records, five each at SHAKE-128f, SHAKE-192f, SHAKE-256f, SHA2-128f and SHA2-192f: one key generation, one deterministic and one hedged signing, and one accepted and one rejected full-length signature. The SHA-2 records run through `approvedPrimitives`. SHA2-128f uses SHA-256 throughout; SHA2-192f uses SHA-256 for F and PRF and SHA-512 for H, T_ℓ, PRF_msg and H_msg. `scripts/check-slh-dsa-byte-vectors.py` checks every fixture against the pinned corpus. All six approved SHA-2 sets have primitive fingerprints, and SHA2-128f has pure, prehash and wire-format round trips. Separate KATs cover reduced SHA2-128-24 and C13. [SHA-2 test scope](../agents/slh-dsa.md#sha-2-parameter-sets) · [Cases and provenance](../../HashSigTest/SLHDSA/ByteModelVectors/NOTICE.md) | The pinned corpus's internal-interface records for SHA2-256f and the six slow sets, and its external pure and prehash records for all twelve sets, remain open. |
| CF1 final-validity games | DONE | #594, #622, #624 | `TweakableHash/FinalValidity.lean`, `SMDTTCRFinalValidity`, `SMDTPREFinalValidity`, `ToFinalValidity.lean` | none |
| CF2 DSPR, OpenPRE, UD, ITSR | DONE | #596, #623, #625 | `SMDTDSPRFinalValidity`, `SMDTOpenPREFinalValidity`, `SMDTUDFinalValidity` (message-subspace parameter), `KeyedHash/ITSR.lean`, `OpenPREFromTCRDSPR.lean` (`toTCR`, `toDSPR`, `CountingInterface`) | the OpenPRE probability coupling remains an explicit interface, as the plan allows |
| CF3 generic SUF surface | DONE | #601 | `SignatureAlg.StrongUnforgeableAdversary`, `sameMessageStrongUnforgeableAdvantage`, `strongUnforgeableAdvantage_eq_euf_add_sameMessage` | SLH-DSA must use the per-adversary partition, not `SameMessageBinding` (#629 item 2b) |
| D1A target and address ledger | DONE: slices 1–6 | #630, #631, #665, #666, #680, #682 and #683 | Target/address ledgers, trace contracts and canonical game instances | `Params.IsD1` is deliberately not added; checked address domains remain required |
| D1B witness translations | DONE: deterministic translations | #685, #689, #692, #697, #699, #700 and #701 | Slice 7 below, on the intrinsic general scheme | The same-randomizer branch has no witness extractor; these translations do not construct game reductions |
| Rewritten #585 (conditional quantitative theorem) | PARTIAL: experiments and partitions on `main` | #708, #715, #718, #723 | Actual scheme experiments and partitions, the SUF residual partition and the SP 800-230 profile data; the certificate-parameterised composition is on branch `slhdsa/standard-model` | The composition's component adversaries are caller-supplied, so a certificate with bound at least one exists for every forger; a standard-model result needs reductions constructed from the forger. Each same-message arm is at most the strong advantage. A quantitative standard-model bound from the component games remains open. |
| Merkle integration, general-`d` security | NOT STARTED | Merkle PRs #574, #575, #577–#579, #586–#591 merged | `MerkleExtractor.lean` is a log projection only; nothing under `HashSig/` imports `MultiExtractability` | all five integration bullets of the plan are absent |

### Gate status

- **General formalization gate (G1–G5): met.** Arbitrary validated `d`, intrinsic shapes, complete
  digest and layer recurrence, composing oracle-parametric and deterministic interpretations,
  general-`d` perfect completeness (`GeneralScheme.verifyInternal_signInternal`), explicit
  depth-one specialization. `SLHDSA.Security.generalAlg_perfectlyComplete` packages
  arbitrary validated depth for the concrete primitive bundle in `ProbCompRuntime.probComp`.
  `SLHDSA.slhdsaAlg_perfectlyComplete` supplies the depth-one random-oracle result.
  [General scheme and completeness](../../HashSig/SLHDSA/Security/SchemeGames.lean)
- **FIPS conformance gate (G6–G10): partial.** All twelve sets are instantiated.
  The byte-model runner executes key generation, deterministic and hedged signing, and valid
  and invalid verification on selected NIST internal-interface records at SHAKE-128f, 192f and
  256f. The full-corpus external runner, refinement-linked optimized path and benchmarks for
  the six numerical shapes remain open. [Executable cases](../../HashSigTest/SLHDSA/ByteModel.lean)
- **`d = 1` standard-model security gate: not met.** Slices 1–7, the scheme experiments, the
  SUF residual partition and the SHA2-128-24 profile data are on `main`. The standard-model
  composition is research work on branch `slhdsa/standard-model`; it needs the PRF hops, branch
  reductions, undetectability hybrid and OpenPRE counting coupling, with reduction adversaries
  constructed from the forger, approved query-domain proofs and resource/query bounds. Each same-message SUF residual arm is at most the strong advantage.
  A bound for each arm in terms of the component assumptions remains open.
- **General-`d` reduction to primitive assumptions:** research work on branch
  `slhdsa/standard-model`.
- **Classical random-oracle SUF-CMA bound: merged in #766**, at general `d`, in the three-oracle
  model, and for the SHAKE parameter sets over a single SHAKE256 random oracle on byte strings.
  This closes the classical-ROM milestone, while the broader construction and deployment work
  listed below remains open.

## Classical random-oracle bound (merged #766)

#766 proves SUF-CMA security of SLH-DSA, strong unforgeability under chosen-message attack, in
the classical random-oracle model in which the
tweakable hash (with `PRF` as the tweakable hash at the PRF address types), `H_msg` and `PRF_msg`
are three independent oracles (`hashSpec`, `romScheme` in `Security/Target.lean`), for every
validated parameter set and both signing modes. A strong forgery is a valid pair of message and
signature that the signing oracle never returned. Every bound below is on the strong advantage at
the right-hand side of the corresponding existential bound, and every existential bound follows
from its strong one through `shakeAdvantage_le_shakeStrongAdvantage` (three-oracle model:
`unforgeableAdvantage_le_strongUnforgeableAdvantage`), so the levels are those of EUF-CMA. Named
existential forms exist only for the target (`unforgeableAdvantage_romScheme_le`), for
`shakeAdvantage_pure_le_securityBound`, `shakeAdvantage_le_securityBound` and
`shakeAdvantage_le_securityBound_hedged`, and for the six `shakeAdvantage_*_validatedParams`
forms. The
bounds extend to pure-mode byte-list public keys and signatures through `Security/Wire.lean`,
with a fixed checked context and unchanged query budgets. Canonical parsing and injectivity are
already proved in `Codec.lean`; prehash-mode collision accounting remains open. The accounting and the levels it reaches are in
[`slh-dsa-classical-rom-bound.md`](slh-dsa-classical-rom-bound.md).

| Result | Theorem | Module |
|---|---|---|
| The security target at `c = 2`, `r = 1`, per public seed | `securityTarget_two_one` | `Security/CoverageBound.lean` |
| The same bound for every distribution of the public seed, the uniform one included | `strongUnforgeableAdvantage_romScheme_le_securityBound` | `Security/CoverageBound.lean` |
| The joint target-collision, hidden-value and seed-guess term `2 (q_h + V) / \|Y\|` | `prEvent_romSchemeRun_runTargetCollision_or_runHiddenHit_le` | `Security/JointBound.lean` |
| Interleaved-target coverage in the ideal hidden-seed game, at most `(q_h + 1) · weightedTargetCoverBound h a k q_s q_h (q_s / \|Y\|)` | `prEvent_idealDraw_runItsrCovered_le` | `Security/CoverageBound.lean` |
| The target at every SHAKE and FIPS SHA-2 bundle whose address fields fit their widths, and so at all twelve parameter sets | `securityTarget_shake`, `securityTarget_sha2` | `HashSigTest/SLHDSA/CoverageBound.lean` |

The hypotheses are the byte laws, the key discipline (`CorePrimitives.KeyDiscipline`) and
`|Y| ≤ |SK.prf|`; all three are discharged at every FIPS 205 bundle. The structural caps count the
adversary's own hash queries `q_h` and signing requests `q_s`, and no hash of key generation, signing
or verification. The bound separately includes `V`, an upper bound on the verifier's queries
(`verifyInternalQueryBound`, 3,824 at SHAKE-128s), and the signer enters through `q_s`.

#766 also states the byte-level model of the SHAKE parameter sets, identifies it with FIPS 205,
and bounds the strong forging advantage in it:

| Result | Theorem | Module |
|---|---|---|
| SLH-DSA over one SHAKE256 random oracle on byte strings with `m`-byte answers, every hash a query at its FIPS 205 §11.1 layout; the advantage, and its averaging over the public seed | `shakeRomScheme`, `shakeStrongAdvantage`, `shakeStrongAdvantage_le_lintegral` | `Security/ByteModel.lean` |
| Answering that oracle with SHAKE256 gives the library's FIPS 205 SHAKE internal algorithms, in both signing modes and for every public-seed distribution | `shakeRomScheme_map_shakeAnswer`, `shakeRomScheme_map_shakeAnswer_validatedParams` | `Security/ByteConformance.lean` |
| The SHAKE internal algorithms reproduce 15 NIST ACVP-Server records (commit `975de31e`) at SHAKE-128f, SHAKE-192f and SHAKE-256f. Each set exercises key generation, deterministic and hedged signing, and one accepting and one rejecting verification. The same driver also runs 10 SHA-2 internal-interface records, listed under G10. | `slhdsa_byte_model_tests` | [Runner](../../HashSigTest/SLHDSA/ByteModel.lean), [cases and provenance](../../HashSigTest/SLHDSA/ByteModelVectors/NOTICE.md) |
| The strong forging advantage over one SHAKE256 oracle, per public seed, for `16 ≤ n ≤ 32`, `n ≤ m` and address fields within their FIPS 205 widths (`CanonicalAddressBounds`): at most `securityBound p 2^{8n} 2 1 q_h q_s + (q_s + 1) / 2^{8n} + weakKeyMass vp PK.seed`, in both signing modes | `shakeStrongAdvantage_pure_le_securityBound` | `Security/ByteBound.lean` |
| Per public seed of weak-key mass zero, and at `n = 32` per public seed outside the weak set, without the weak-key term | `shakeStrongAdvantage_pure_le_securityBound_of_weakKeyMass_eq_zero`, `shakeStrongAdvantage_pure_le_securityBound_of_n_eq_32` | `Security/ByteBound.lean` |
| At `n = 32`, at every public seed, weak seeds included: at most `securityBound p 2^256 2 1 (q_h + V) q_s + 2 (q_s + 1) / 2^256`, `V` the verifier's query bound, through the verification redirected at the linked points; per seed, the smaller of this and the per-seed bound | `shakeStrongAdvantage_pure_le_securityBound_add_of_n_eq_32`, `shakeStrongAdvantage_pure_le_min_of_n_eq_32` | `Security/LinkedHazards.lean`, `Security/ByteBound.lean` |
| Over the uniform public seed, the per-seed bound with the weak-key term replaced by `\|A_hon\| / 2^256 · weakSeedFactor vp ε`, where `ε` is the bound at every seed and the factor is `min 1 ε` at `n = 32` and `1` otherwise; it implies the bound with `\|A_hon\| / 2^256` | `shakeStrongAdvantage_le_securityBound`, `shakeStrongAdvantage_le_securityBound_of_n_eq_32`, `weakSeedFactor_le_one` | `Security/ByteBound.lean`, `HashSigTest/SLHDSA/ByteBound.lean` |
| These bounds at the six SHAKE parameter sets, the adversary's budget the only hypothesis, the averaged one a single statement for `n < 32` and `n = 32`; the theorems are stated over all twelve `FipsParameterSet` values, a SHA-2 value contributing only its parameters, which equal its SHAKE twin's | `shakeStrongAdvantage_pure_le_securityBound_validatedParams`, `shakeStrongAdvantage_pure_le_securityBound_add_validatedParams`, `shakeStrongAdvantage_le_securityBound_validatedParams` | `Security/ByteBound.lean`, `HashSigTest/SLHDSA/ByteBound.lean` |
| In hedged signing (`opt_rand` uniform), each of these bounds with `1 / 2^{8n} + q_s (q_h + q_s + 1) / 2^{16n}` in place of `(q_s + 1) / 2^{8n}`, at the three-oracle level per public seed (at `n = 32`, outside the weak set) and over the uniform public seed; for any `opt_rand` source equal to `PK.seed` with probability at most `ε`, with `1 / 2^{8n} + q_s ε (q_h + q_s + 1) / 2^{8n}` | `shakeStrongAdvantage_pure_le_securityBound_hedged`, `shakeStrongAdvantage_le_securityBound_hedged`, `shakeStrongAdvantage_pure_le_securityBound_hedged_of_n_eq_32`, `shakeStrongAdvantage_pure_le_min_hedged_of_n_eq_32`, `shakeStrongAdvantage_pure_le_securityBound_hedged_validatedParams`, `shakeStrongAdvantage_pure_le_securityBound_add_hedged_validatedParams`, `shakeStrongAdvantage_le_securityBound_hedged_validatedParams`, `shakeStrongAdvantage_pure_le_securityBound_of_prEvent_optRand_le` | `Security/ByteBound.lean`, `Security/HedgedKeyBound.lean`, `Security/LinkedHazards.lean`, `HashSigTest/SLHDSA/ByteBound.lean` |

The faithfulness step routes a forger's byte strings to typed queries of the three oracles
(`Security/ByteRouter.lean`), classifies every clash of two byte strings in the routed run as a hit
of the message-`PRF` key or a weak public key (`Security/ByteClash.lean`), charges the first
jointly with the three-oracle events (`Security/PrfKeyBound.lean`) and bounds the second by the
uniformity of the public root (`Security/WeakKeyBound.lean`). In hedged signing the hit keeps the
condition `opt_rand = PK.seed` of the clashing `PRF_msg` string and is charged as a product in
the ideal hidden-seed game (`Security/HedgedKeyBound.lean`). At `n = 32` a tweakable-hash query at
the address `PK.seed` with first block `PK.root` shares its string with an `H_msg` query; the
verification redirected at those linked points (`Security/ByteRedirect.lean`) is run as the
adversary's own queries, its events are read on the cache through the redirect
(`Security/ByteLinkedRun.lean`, `Security/ByteLinkedView.lean`, `Security/HonestTransfer.lean`) and
bounded in one potential with two further charged events (`Security/ByteLinkedBound.lean`,
`Security/LinkedHazards.lean`), which gives the bound at every seed. The accounting and the levels
are in [`slh-dsa-classical-rom-bound.md`](slh-dsa-classical-rom-bound.md).

The single oracle answers every string with `m` bytes, the longest SHAKE256 output FIPS 205 reads.
The variable-length-XOF adversary transport remains unformalised: its simulator must retain
cached suffixes consistently across repeated and extended requests. Concrete SHAKE prefix
consistency at all widths is proved in `VCVio/Algorithms/KeccakPrefix.lean`. At
`q_h = q_s = 2^64` the averaged byte-level levels of the 256-bit sets are 254.00 (256s) and 253.89
(256f), 254.41 and 254.27 in hedged signing, equal, to two decimals, to the per-seed levels
outside the weak set; the bound at every seed, weak seeds included, is at 253.68 and 253.59, and
at 254.00 and 253.89 in hedged signing.
Not proved: a byte-level model of SHA-2, prehash collision accounting, the variable-length-XOF
game transport, and complete FIPS conformance. The pure-mode SHAKE wire game is covered by
`wireStrongAdvantage_le_securityBound_validatedParams` and its hedged form. See the
[validated review follow-up](slh-dsa-classical-rom-bound.md#validated-review-follow-up-2026-10-23)
for the executable evaluators, kernel-certified table, budget-range certificates, wider vectors,
security profiles, and remaining construction/deployment obligations.

## Specialized SHAKE-128s strong-unforgeability proof (#912)

PR #912 proved the joint-work bound on the paper transcription and transported it to the
deterministic pure-mode FIPS byte game. This consolidation proves the bound on the FIPS game
and transports it to the transcription. The theorem `SLHDSA.SHAKE128s.slhDsa_sufCma_127`
bounds strong forging probability by `q / 2^127` for `q ≥ 1`, under probability-one work
and lifetime caps. The original game permits
variable contexts in signing requests and uses byte-string signatures. It shares one random
oracle with fixed 30-byte answers across key generation, signing, the adversary and verification;
shorter hash roles read the first 16 bytes. Key seeds are independent and uniform.

Work is the sum of signing requests, direct adversary hash calls and final-verification hash
calls, including repeated oracle inputs. At most `2^64` signing requests are allowed. The model
records key-generation and signer hashes separately and excludes them from this work bound.
The original public-key interface is structured. The bridge theorem
`Bridge.strongUnforgeableAdvantage_eq_fixedContext` identifies its fixed-context adaptation with
that actual byte-public-key wire game. `Bridge.withinSigningLimit_fixedContext` and
`Bridge.hasQueryBound_fixedContext` derive the actual probability-one caps from a wire
adversary's `RomQueryBound q_h q_s`. The work transport needs no lifetime premise; the signing
limit and both security corollaries additionally use `q_s ≤ 2^64`. The external verifier has a
proved universal cap of 3824 calls, including rejected signatures and invalid contexts.
`wireStrongAdvantage_le_jointWorkBound` takes the minimum of the general SHAKE bound and
`jointWorkBound (q_h + q_s + 3824)`. The sharper actual-work term is strictly below
`(q_h + q_s + 3824) / 2^127` whenever the total is below `2^127`.
`wireStrongAdvantage_le` gives the minimum with that linear term. The two 3929-cap
corollaries follow by weakening the verifier allowance. These
wire corollaries share deterministic signing, one fixed valid context, independent uniform seeds,
and the fixed 30-byte oracle. The original variable-context theorem remains unchanged.

The QROM proof uses per-request contexts, coherent hash access and classical signing.
It bounds strong-forgery advantage below `2^-27` under syntactic caps of `2^48`
direct hash calls and `2^64` signing requests. The experiment uses a single shared
random oracle with 30-byte answers.
[Production theorem](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeability.lean) · [QROM proof and scope](slh-dsa-qrom-suf-cma.md)

The original general-depth results, all-six-set deterministic/hedged SHAKE bounds, pure-wire
reductions, exact evaluators, certified table and three-oracle range certificates remain
available. The two design records describe their distinct accounting and interfaces:
[general ROM bounds](slh-dsa-classical-rom-bound.md) and
[specialized SHAKE-128s](slh-dsa-shake128s-suf-cma.md).

Canonical additive checkpoint B0 rebuilt all 238 original specialized modules and their headline
on the locked dependencies before adapter work. Its historical recorded head and source-neutral
restack onto merged #766 are listed in the
[integration execution record](slh-dsa-pr766-pr912-integration-plan.md#implementation-execution-record).
The later canonical build checkpoint K at `e32b95e2` passed the strict recorded-head build under
the actual `ecac686f` dependency lock. It covers C5 plus merged #886/#911. The exact C4/C6
canonical union was independently reviewed and committed as K2, `611ddbe3`; its targeted
source-candidate build, five public axiom audits, 11 preserved headline comparisons and four direct
runtime checks passed on that lock. These results describe the additive integration at K2.
The consolidation has its own validation record in [PR #1009](https://github.com/Verified-zkEVM/VCVio/pull/1009).
The executable `slhdsa_shake128s_compiler_tests` checks direct and nested `Fin.cases` on a
client that imports `ToMathlib.Compiler.FinCases` and the SHAKE-128s `Statement.Scheme` module.
The executable `slhdsa_shake128s_game_tests` checks actual source counts and cache-hit charging, and
`slhdsa_shake128s_wire_bridge_tests` executes actual adapter translation/freshness and rejected-input
controls. All are explicit `lake test` steps whose assertions must actually execute in the final
validation log; test-library compilation alone is insufficient. Variable-length-XOF game transport, concrete-SHAKE
computational security, prehash collision accounting, honest-work certificates, byte-level range
certificates and the second construction remain separate work.

## Security lane: slices, status, and source correspondence

The lane follows the plan's D1A → D1B → conditional theorem order, stated for arbitrary `d` with
`d = 1` as corollaries, and mirrors the structure of the EasyCrypt proof of SPHINCS+ (Barbosa,
Dupressoir, Hülsing, Meijers, Strub; `SPHINCS_PLUS.ec`, `WOTS_TW_ES.ec`, `FORS_ES.ec`,
`FL_SL_XMSS_MT_ES.ec`). Slices 1–5 are on `main`: the stack #630 → #631 → #666 and the
independent WOTS encoding proof #665, which later reduction slices both consume, together with
their consolidated second-round review fixes #680 (`0a1ff722`) and the component trace contracts
#682 (`630301f3`), all merged by 2026-09-12. Slice 6 and the deterministic witness translations
are now merged; exact records are above. Each slice is its own pull request, stacked on the
previous one where it depends on it,
opened as a draft, adversarially reviewed on every commit by an independent read-only reviewer,
and taken out of draft only when a review round reports nothing to fix.

| # | Slice | Content | Status | EasyCrypt counterpart |
|---|---|---|---|---|
| 1 | Target roles, counts, structural ledgers | `TargetRole` (8), `targetCount`, `xmssTreeCount`, `wotsInstanceCount`; executable `List Adrs` ledgers per role with exact `length` (or honest upper bound for the WOTS+ TCR and PRE roles), `Nodup`, `mem_*` completeness, pairwise disjointness; `EncodedTargetLedgerConditions` | merged 2026-09-07 (#630, `a19548d2`) | clone parameters `t_smdtud = t_smdtpre = c·len`, `t_smdttcr = c·len·w` (`WOTS_TW_ES.ec`), `d·k·t`, `d·k·(t−1)`, `d` (`FORS_ES.ec`, with `d = 2^h` under the `SPHINCS_PLUS.ec` instantiation), the two hypertree sums (`FL_SL_XMSS_MT_ES.ec`); `c = wotsInstanceCount` |
| 2 | Encoded ledgers | SHA-2 compressed-address domain (`CanonicalAddressBounds`, `ApprovedAddressBounds`, `Sha2Domain`), per-ledger membership, `approvedEncodedTargetLedgerConditions` for all twelve sets and both encoders, `limitedEncodedTargetLedgerConditions`; counterexample profile pinned as `deep_sha2_conditions_false` | merged 2026-09-07 (#631, `b7d06dff`); was stacked on #630 | type-tag distinctness side conditions (`dist_adrstypes`, `get_typeidx … <> chtype` preconditions) |
| 3 | WOTS message-encoding injectivity | `Function.Injective` of the full-width `wotsMsgDigitsCore` under `p.Valid` (which supplies `lgw ∣ 8n`) and `core.ByteLaws`, from `VCVio.Algorithms.RadixEncoding.fromBaseW_digitsOfBaseW_of_lt`; lifts `wots_fullDigits_incomparable` to `core.Y` | merged 2026-09-07 (#665, `81a75e90`); independent of the stack | axiom `two_encodings` (`WOTS_TW_ES.ec`), the only encoding fact the source assumes |
| 4 | Trace provenance (WOTS+) | `constructionAddresses` union ledger with `Nodup`, `QueriesWithinConstructionTargets` pathwise `IsQueryBound` over `publicHashSpec`, theorems for `chainM`, `wotsPkGenM`, `wotsSignM`, `wotsPkFromSigM`, the logged-execution bridge for any `QueryImpl (publicHashSpec core) Id` | merged 2026-09-08 (#666, `67b3a6d9`); was stacked on #631; port of the archived donor with the enumeration-completeness section replaced by slice 1's `mem_*` lemmas; the public membership and encoding equations its consumers need, and the restatement of the wrapper as VCVio's `AllQueriesSatisfy`, are in #680, merged 2026-09-12 | the `hoare` address-discipline lemmas on the WOTS-TW oracles |
| 5 | Trace provenance (FORS, XMSS, hypertree, scheme) | predicate-tracking Merkle lemmas added to VCVio (`PerfectMerkleTree.merkleRootM_pred_of_subtree`, `intrinsicAuthPathM_pred_of_siblings`, `intrinsicAuthPathM_pred_of_tree`, `climbM_pred_of_ancestors`, `AddressedMerkleTree.getPutativeRootAddressedM_pred_of_ancestors`), instantiated as `QueriesWithinConstructionTargets.merkleRootM/intrinsicAuthPathM/climbM`; twenty-two `*_queriesWithinConstructionTargets` theorems, covering `forsRootM`, `forsPkGenM`, `forsSignM`, and `forsPkFromSigM` (the last three also at the address Algorithm 19 derives from a digest), `xmssLeafM`, `xmssNodeM`, `xmssRootM`, `xmssSignM`, `xmssPkFromSigM`, the typed hypertree loops `signFromPositionM` and `recoverFromPositionM`, their entry points `GeneralHypertree.signM/pkFromSigM/verifyM/rootM` (named `hypertreeSignM_…` and so on), and `GeneralScheme.keygenInternalM/signInternalM/verifyInternalM`; twelve `*_traceContract` theorems pairing FORS public-key generation, signing and recovery, the four XMSS programs, hypertree signing and recovery, and the three internal scheme programs with an `IsTotalQueryBound`, closed-form at the FORS and XMSS levels and the `HypertreeGeneral.QueryBound`/`GeneralSchemeQueryBound` bounds — upper bounds, not exact counts — at the hypertree and scheme levels | merged 2026-09-12 (#682, `630301f3`); was stacked on #680 (`Security/ComponentTraces.lean`, `HashSigTest/SLHDSA/ComponentTraces.lean`, `slhdsa_component_trace_tests`); derived, no donor | the corresponding FORS/XMSS/hypertree oracle lemmas |
| 6 | Canonical game instances | source-final-validity `Problem`s over the tweak space `Primitives.AdrsKey`, split standalone versus collection as the source is: three standalone FORS-`F` games with no collection oracle (`Problem.standalone` at collection index `Empty`) — OpenPRE, DSPR, and TCR — the latter two shown equal to `.toDSPR`/`.toTCR` of the OpenPRE problem (`forsFDsprProblem_eq_toDSPR`, `forsFTcrProblem_eq_toTCR`), and seven collection games sharing `Primitives.thashCollection`: TCR for FORS `H`, FORS `T_k`, WOTS+ `F`, WOTS+ `T_len`, and XMSS `H`, and UD and PRE for WOTS+ `F` with the whole node type as the subspace and the identity embedding. The seven collection records are `@[expose]`d so a downstream collection query type-checks; the standalone ones and the `H_msg` family stay opaque behind exported equations. ITSR for `H_msg`, keyed by the message randomizer and indexed by `hmsgIndices` (`splitDigest` locates the FORS instance, `forsIdx` reads each tree's leaf, `k` indices per digest); `numTargets := targetCount p role` bridges; no reductions and no inequalities | merged as #683; see exact merge ledger above. CanonicalGames owner and executable; archived donor port to the final-validity game modules of #623–#625 | `FP_DSPR`, `FP_TCR`, `TRHC_TCR`, `TRCOC_TCR`, `FC_UD`, `FC_PRE`, `FC_TCR`, `PKCOC_TCR`, `MCO_ITSR` clones; two recorded deviations from `MCO_ITSR`: the source's `MCO` hashes the message alone while this input carries `PK.seed` and `PK.root` as FIPS 205 Algorithm 19 does, so at any fixed `PK.seed` and `PK.root` the instantiated assumption implies the source's, and the source's flat instance index is split into the `(idxTree, idxLeaf)` pair `splitDigest` produces |
| 7 | D1B witness translations | deterministic forgery-to-witness translations over `GeneralScheme` and the intrinsic vectors, every statement labeled deterministic inclusion or transcript transport: `Security/WotsWitnesses.lean` (chain forgeries), `Security/ForsWitnesses.lean`, `Security/XmssWitnesses.lean`, `Security/HypertreeWitnesses.lean` (the layer walk), `Security/SchemeWitnesses.lean` (the pure `keygenInternal`/`verifyInternal` equations, the two-way split on the recovered FORS public key, and the `Witness` dispatch with its computable extractor), `Security/HmsgWitnesses.lean` (the `H_msg` index-to-FORS-coordinate maps, the widening of the hashed input stated in both directions, the first-uncovered-index extractor and the win-or-uncovered dichotomy), and `Security/SufResidual.lean` (the deterministic strong-unforgeability residual: a signing log read at one message, and the partition of a strong forgery by whether its randomizer occurs there). No probability, adversary, advantage or game hop anywhere | merged bottom-up as #685 → #689 → #692 → #697 → #699 → #700 → #701; exact commits above. #585 was the idea source only | the `valid_TCRTRH` and chain-consistency case analyses; the FORS case split is a reordering of `FORS_ES.ec`'s, not a restriction; and the residual has no counterpart at all, the source having no strong-unforgeability game |
| 8 | Experiments and partitions | on `main`: the two instrumented experiment splits and the named halves they define — the EUF dispatch split at the recovered FORS public key and the same-message split at whether a forgery's randomizer was logged (`Security/SchemeGames.lean`); the two equivalences saying that the residual written on the right of a strong-unforgeability bound is the residual already inside the left, and the bounds on its two halves (`Security/SufPartition.lean`); and the SP 800-230 profile data, with the nine carrier instances and the eight caps as numerals (`Security/LimitedProfile.lean`). On branch `slhdsa/standard-model`: the certificate-parameterised EUF-CMA expression (twelve summands with the `3·` and `(w−2)·` coefficients) and its SUF and profile forms. A certificate there is constructible from an address key and a public seed at every validated parameter set, so that expression is not a statement about SLH-DSA's security until its component adversaries are constructed from the forger. The same-randomizer half is at most the strong advantage. A bound for that half in terms of component assumptions remains open, and the EasyCrypt EUF game has no corresponding half. | merged bottom-up as #708 → #715 → #718 → #723; exact commits above. Replaces the archived #585 donor | `EUFCMA_SPHINCS_PLUS` (`SPHINCS_PLUS.ec`); no counterpart for the SUF residual, whose absence slice 7 records |

Obligations that remain for a standard-model security result, including resource and domain
conditions:

- the two PRF hops (`SKG`, `MKG`) against `skPrfScheme`/`msgPrfScheme`, with no NPRF scheme
  variant yet on `main`;
- the FORS public-key recomputation-versus-recovery program equivalence over `signInternalM`
  (`SLHDSA.forsPkFromSig_forsSign` supplies the deterministic identity over `Primitives`; the
  monadic lift over `signInternalM` is the hypothesis);
- the WOTS+ game hops that derive the `(w − 2)` undetectability coefficient. The archived
  composition specifies this coefficient in its bound.
- the OpenPRE-from-TCR/DSPR probability coupling
  (`SM_DT_OpenPRE_SourceFinalValidity.CountingInterface`) — specifically its two mass equations
  and its strata inequality, which VCV-io's own docstring calls the substantive probabilistic
  coupling still to be constructed;
- *not* uniform full-digest distribution for the FORS inputs (`Problem.HasUniformInputs`): as a
  `Problem` field it is discharged by slice 6 — `forsFOpenPreProblem_hasUniformInputs` proves it
  by `rfl` — and it fills the counting interface's `uniformInputs` field, the one field of that
  interface which is not an obligation. What does remain a hypothesis is the
  modelling fact that honest FORS leaf preimages are uniform, and that lives inside the two PRF
  hops rather than beside them;
- structural adversary query bounds, including one that the plan did not foresee: the
  `MCO_ITSR` summand carries no target cap at all, because `KeyedHash.ITSRProblem` has two fields
  and neither bounds the transcript, so the Lean advantage is the supplied adversary's success
  probability with no transcript bound, where the source's term is bounded through its reduction;
- the same-randomizer half of the strong-unforgeability residual, which has no counterpart in the
  source at all and no bound in the standard-model lane of this repository (the random-oracle
  bound of #766 closes that case through its strong bridge, at no extra term).

Reduction traps recorded in issue #629 apply to every slice from 6 onward: the zero fallback of
`checkedNodeOrZero` aliases reachable values, and the type-tagged fallback of `sha2AdrsKey` is the
key of no checked-domain address but collapses rejected addresses of one type class, so future
reductions must establish approved query domains before using `sha2AdrsKey_injective_of_domain`;
and `SameMessageBinding` is unbounded, so the SUF residual uses `advantage_eq_euf_add_sameMessage`.

### Conventions the lane follows

- Two bounds records rather than one: `CanonicalAddressBounds` (what SHAKE needs) and
  `ApprovedAddressBounds extends` it (two compressed widths for SHA-2), so that no statement
  carries a hypothesis stronger than its encoder needs. The separating profile is a regression
  test.
- Ledger completeness lemmas are named `mem_<ledgerName>`.
- Per-role ledgers mirror the source's separate clones; games that share a hash function
  (arity-1: WOTS `F` and FORS `F`; arity-2: XMSS `H` and FORS `H`; `T_ℓ`: WOTS public key and FORS
  roots) rely on the pairwise disjointness lemmas of slice 1 when a union target list is needed.
- Final-validity games are instantiated, as in the source; `ToFinalValidity.lean` bridges the
  reject-on-arrival problems that `Security.lean` packages today (`thashTcrProblem`,
  `thashPreProblem`).

## Frozen branches: G9 and G10

The G9 and G10 branches, `feat/slhdsa-g9-efficient-execution-20260831` (tip `0529cefa`) and
`feat/slhdsa-g10-acvp-kat-20260831` (tip `f14a9a5e`), are still hosted but frozen: both tips
predate the merged G4–G8 and carry stale pre-merge copies of those files, so neither can be
rebased. Use the tip commits as idea sources and re-slice only the owned changes:

- **G9**: a proposed PR carrying `HashSig/SLHDSA/Execution.lean` (the `treeHash`,
  `authenticationPath`, and `*_eq_spec` refinement theorems restated against the merged
  `GeneralScheme`, `Codec`, and `External` APIs) plus the proposed `HashSigTest/SLHDSA/Execution.lean` and a
  benchmark record for the six numerical shapes.
- **G10**: first a corpus-import PR (schema, strict JSON parser, lossless corpus, manifest pinned
  to ACVP-Server `975de31e`, provenance check script), then a runner PR that executes
  `keygenWithSeeds`, `signPure*`, and `verifyPure*` on every group of the corpus, with CI running
  the smoke subset and the full corpus on a schedule.

These are maintainer-owned lanes; the security lane does not depend on them.

## Disposition of PR #585

The depth-one draft closed on 2026-09-16 after #708, #715, #718 and #723 merged. The
arbitrary-depth games, strong-unforgeability partition and profile data are on `main`; the
certificate-parameterised composition is on branch `slhdsa/standard-model`, where its reduction
adversaries remain to be constructed from the forger. [Closure and replacement mapping](https://github.com/Verified-zkEVM/VCVio/pull/585#issuecomment-5701247016)

## Corrections to the plan document

Statements in `slh-dsa-fips205-generalization.md` that are snapshots of 2026-08-30 and are no
longer true on `main`:

- "Planning baseline" and the "reduced-profile boundaries" list (`h = d·hp` unenforced, digest
  split without the tree index, one-XMSS `HtSigCore`, 3,856-byte decoder, empty-context wrapper):
  every bullet is resolved by G1–G8.
- "The Merkle stack runs from #574 through #591 … not a prerequisite": the Merkle PRs in that
  range (#574, #575, #577–#579, #586–#591) all merged 2026-09-01; the current Merkle work is
  #618 and #621.
- The pull-request stack table names no PR numbers. For the record: G5–G8 landed on `main` through
  #617, #619, #626, and #611. Of the original stacked PRs, #604–#606 were closed and #607 was
  squash-merged into the stacked G7 branch by mistake and reverted there (its content reached
  `main` through #611); #627 and #628 carried the FORS and hypertree conformance ports in place of
  #608 and #609.
- "D1A: d1 target/address ledger": #630 states the ledgers for arbitrary `d`; the depth-one values
  are corollaries.
- `Params.IsD1` is named as a D1A deliverable but does not exist, and is not added; `main`
  threads `p.d = 1` hypotheses directly (`DepthOneCompatibility` and
  `Security.xmssTreeCount_of_d_eq_one`, both on `main`). Slice 8 states its experiments for
  arbitrary `d` over `GeneralScheme`, and the only depth-one object in it is the SP 800-230
  profile, where `d = 1` is a checked fact of the parameter set (`Security.limitedParams_d`)
  rather than a threaded hypothesis, so the predicate would be threaded by nothing. The plan's
  deliverable list is stale on this point.
- The plan does not mention the archived donor at commit `88314278` (closed #597; still hosted
  as the remote branch `archive/slhdsa-pr597-final-88314278`), whose
  `Security/{CanonicalGames,TraceTargets,Architecture}.lean` were the inputs of slices 4 and 6,
  both now consumed, nor the follow-up issue #629.

## Follow-ups outside the security lane

- Issue #629: abstract `F`/`T₁` identification, reduction-checklist items, the same-length
  wire-tamper test at the six small (`s`) parameter sets, two doc nits.
- `HashSigTest/SLHDSA/GeneralScheme.lean` says no executable `d > 1` primitive instance exists;
  `DataCodecTests`, `External`, and `HypertreeConformanceTests` now execute SHA2-128f (`d = 22`).
- The depth-one compatibility signer (`slhSignInternalM`) and the general signer coexist, related
  by `signInternalM_toOneLayer_eq`. The plan forbids keeping both indefinitely; the compatibility
  scheme should be retired once slice 7 consumes `GeneralScheme` directly.
- Independent NIST vectors for the regression-pinned primitives listed in
  `VCVioTest/Algorithms/HashVectors/NOTICE.md`.
- Deferred cleanup: the `XmssSig` alias of `XmssSigCore`, the dead `pk` parameter of
  `recoverFromPositionWith`, the unused `FipsParameterSet.category`, and the smaller items
  recorded on #605–#611.

## Working protocol for the lane

- Branch from the previous slice's head, `feat/slhdsa-<slice>-YYYYMMDD`; open as a draft PR
  immediately; push regular commits.
- Per slice, the gate is `./scripts/validate.sh`, which runs the per-PR CI checks in CI's order:
  the six-library build with its non-`sorry` warning budget, `scripts/check-imports.sh`, the
  PolyFun, broad-expose, `Extern` and `Interop` boundary ratchets,
  `lake lint -- --style-only` over the libraries and every test module, and
  `uv run --no-project --python 3.12 python scripts/check-agent-docs.py` with `extract-doc-fragments.py --check`. Add `--test` for
  `lake test` (the three test libraries, the smoke test, and every SLH-DSA executable, with the
  test-library warning budget applied to its log) and `--axioms` for `lake exe axiomsweep --check`
  before pushing a slice; `--lint` adds the Batteries environment linters. While iterating,
  `lake build HashSig HashSigTest` and the slice's own executable are the short loop, and
  `git diff --check` runs on every commit.
- Every commit gets an independent read-only adversarial review that cross-checks against FIPS 205,
  the EasyCrypt artifact, and the reference implementation; findings are validated, fixed, and the
  dispositions posted on the PR. Docstring changes are re-read sentence by sentence against the
  lemma they describe before pushing.
- Author-owned PRs need a second maintainer's approval; a stacked PR is added to the GitHub merge
  queue only after its predecessor has merged and GitHub has retargeted it to `main`.

## References

- NIST FIPS 205, *Stateless Hash-Based Digital Signature Standard*, August 2024. Section map
  used by the lane: §4.1 hash functions and PRFs, §4.2 addresses, §5 WOTS+ (Algorithms 5–8),
  §6 XMSS (9–11), §7 hypertree (12–13), §8 FORS (14–17), §9 internal functions (18–20),
  §10 external functions (21–25), §11 parameter sets (§11.2 compressed address `ADRSc`,
  Figure 18, Table 3).
- M. Barbosa, F. Dupressoir, A. Hülsing, M. Meijers, P.-Y. Strub, *A Tight Security Proof for
  SPHINCS+, Formally Verified*, Cryptology ePrint Archive, Report 2024/910; EasyCrypt
  development `FV-SPHINCSPLUS-EC`.
- D. J. Bernstein, A. Hülsing, S. Kölbl, R. Niederhagen, J. Rijneveld, P. Schwabe, *The SPHINCS+
  Signature Framework*, CCS 2019; SPHINCS+ round-3.1 specification (2022) and NIST submission
  package (reference implementation).
- A. Hülsing, J. Rijneveld, F. Song, *Mitigating Multi-Target Attacks in Hash-Based Signatures*,
  PKC 2016.
- NIST ACVP-Server SLH-DSA vectors, commit `975de31e`.
