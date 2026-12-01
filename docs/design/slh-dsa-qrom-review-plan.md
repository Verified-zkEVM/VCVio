# Review series for the SLH-DSA-SHAKE-128s QROM proof

Start with the wire experiment and its classical embedding. Review the
generic quantum infrastructure in parallel. The last slice exports the
concrete strong-unforgeability theorem from the production HashSig library.
[Proof and model scope](slh-dsa-qrom-proof-plan.md) ·
[Production statement](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeability.lean)

## Integration base

The proved snapshot is `d378ad741`. It uses parallel-QROM search
head `fd1804d6a` from #1190. The port starts at `0783ab7b8`, which
merges the updated #1190 head `f209eed5d` with the game PR #1282 at
`51a8ed8fe`. Both include main at `d4558d430`.
[Proved snapshot](https://github.com/Verified-zkEVM/VCVio/tree/d378ad741d09d64aadc5abd92a73cf0bc6604b92)

The follow-up to #1190 adds the predicate-based table coupling in
`UniformTable/Target.lean` and the supported trace comparison in
`Foundations/Hybrid.lean`, with reuse in `Oracle/ParallelReprogramming.lean`. The existing #1190
statements remain the contract for this follow-up. Slice A uses the
trace comparison, and the structural search uses the table coupling.
[Oracle comparison follow-up #1298](https://github.com/Verified-zkEVM/VCVio/pull/1298)

Land `UniformTable/Encoding.lean` and `UniformTable/Adaptive.lean`
in a shared ToMathlib PR against main. Their imports already exist
there. #1194 and #1195 carry identical copies and can pick up the
shared modules when they are restacked. The canonical game is the
first SLH-DSA slice that uses the two files.
[Shared uniform tables #1297](https://github.com/Verified-zkEVM/VCVio/pull/1297)

Validate the complete proof on the combined tree before cutting the
remaining slices. The main snapshot
uses Lean and Mathlib 4.36 and pins the PolyFun fork at `915e4848`.
Review the handler definitions and application proofs against the
`QueryImpl` structure and application equations from #1241. Check the
support lemmas and use the existing logged-run congruence lemmas for
fixed-table verifier replay. Audit the quantum
modules' classical proof imports against the shared SLH-DSA refactor
in #1009. Port the dependencies of `CanonicalOverlay` and the
acceptance split and canonical signature facts used by
`CanonicalVerifierClassification` and `SameRandomizer` to the shared
proof interfaces. Regenerate the umbrella imports from the combined
files. The source allocations below follow the audited import graph.
[Logged-run congruence](../../VCVio/OracleComp/QueryTracking/RunLog.lean)

```sh
git show --no-patch --format='%h %p' 0783ab7b8
git diff --stat 0783ab7b8..draft/slhdsa-qrom-proof-port
git diff --stat d4558d430..51a8ed8fe
```

## Review order

| Slice | Contents | Depends on |
|---|---|---|
| [Game](https://github.com/Verified-zkEVM/VCVio/pull/1282) | Stock QROM game, classical embedding, finite raw domain, weighted observer, and XOR equivalence. Start from the game-only candidate with its own regressions. | Landing base |
| [A](https://github.com/Verified-zkEVM/VCVio/pull/1299) | Generic finite-domain and raw-call transport, overlay, compressed basis reads, recorded answers, total-table support, and the mixed-state trace comparison. | Parallel-QROM model, #1190 follow-up |
| [B](https://github.com/Verified-zkEVM/VCVio/pull/1300) | Generic history, support, stopping, hybrid and continuation lemmas, plus the fixed-trace and table-slice facts. Include the continuation, rank-prefix and stop-before-query regressions. | Parallel-QROM search |
| [Wire runtime](https://github.com/Verified-zkEVM/VCVio/pull/1305) | Compile the stock game to `QuantumComp`, preserve the joint outcome law, and transport source budgets. Use `RuntimeObserver`, `RuntimeBudget`, `CallerPhase` and the [finite-domain regression](../../HashSigTest/SLHDSA/QuantumFiniteDomain.lean) to check the cut. | Game, A |
| [Canonical game](https://github.com/Verified-zkEVM/VCVio/pull/1306) | Exact canonical table sampling, hidden-value comparison and verifier classification. Use `CanonicalGameLaw`, `CanonicalVerifierClassification`, `CanonicalSigningLog`, `CanonicalArrivalBudget` and the [hidden-release regression](../../HashSigTest/SLHDSA/QuantumHiddenRelease.lean). | Wire runtime, B, shared ToMathlib modules, parallel-QROM search |
| [Memo and structural search](https://github.com/Verified-zkEVM/VCVio/pull/1307) | Independent memo, joint comparison, addressed structural search and the finite forgery domain. Use `CanonicalJointAdvantage`, `CanonicalTargetSearch` and `ForgeryFrameDomain`. | Canonical game, #1190 follow-up |
| [FORS local estimates](https://github.com/Verified-zkEVM/VCVio/pull/1308) | Coverage scores, signing and direct-query estimates. Use `ForsProfileExample`, `ForsMeanOccupancy` and `ForsUnionRead`. | Canonical game |
| [Deferred transport](https://github.com/Verified-zkEVM/VCVio/pull/1309) | Exact compressed and deferred execution. Use `DeferredWire`, `CoverageValidity`, `CoverageHistory` and `CoverageBudget`. | Memo and structural search, A |
| [Whole-run FORS and security](https://github.com/Verified-zkEVM/VCVio/pull/1310) | The actual stopping, occupancy, signing, and terminal composition in `ForsSecurity`, the production theorem, and the final benchmark and signing regressions. | FORS local estimates, deferred transport |

The draft scheme slices use two review bases. The wire-runtime base joins
the game and slice A. The canonical-game base joins the wire runtime,
slice B, and #1297. These bases keep prerequisites out of each review
diff. The remaining four drafts stack on the canonical game in table order.

The wire-runtime cut also needs `QuantumGame.oracleEquiv_eq_queryPerm`
from `XorGate.lean`. The game-only candidate has the instrument equality.
Carry the permutation equality with or before the runtime cut, whose
query compiler rewrites by it.
[XOR bridge](../../HashSig/SLHDSA/SHAKE128s/Quantum/XorGate.lean) ·
[Runtime use](../../HashSig/SLHDSA/SHAKE128s/Quantum/Runtime.lean)

A and B can be reviewed independently. Carry the budget and observation
examples in `QuantumFiniteDomain.lean` with the wire runtime. Carry
`repeatSigningAfterProgram` with deferred transport, and
`freshSigning_halfTrace` with `ForsSigningState`. These examples
extend the regressions already in the game PR.
[Game-only PR #1282](https://github.com/Verified-zkEVM/VCVio/pull/1282) ·
[Basis-read regression](../../HashSigTest/SLHDSA/QuantumBasisRead.lean) ·
[Finite-domain regression](../../HashSigTest/SLHDSA/QuantumFiniteDomain.lean)
After the canonical game, local FORS estimates can be reviewed in parallel
with the memo and structural search. The whole-run slice brings the two
lines together.

## Verifier classification

`CanonicalSplit.cases_of_accepted` splits accepted stock verifications
on a sparse cache filled from the actual verifier log. A deviating
structural query must appear in that log because each warm entry is
canonical. The unopened WOTS and FORS cases use the verifier's query
reachability lemmas. When neither event occurs, the canonical signature
uses only FORS secrets disclosed by the signing ledger.

`CanonicalOverlay.cases_of_openVerifierAccept` carries
this split to the open table by replay agreement away from unopened
hits. The later strong-forgery step uses the signing log to establish
digest-address freshness.
[Acceptance split](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalAcceptance.lean) ·
[Verifier query reachability](../../HashSig/SLHDSA/SHAKE128s/Quantum/VerifierClaims.lean) ·
[Open-table classifier](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalVerifierClassification.lean)

## Signing-log freshness

The open wire runtime records each request and its exact reply, including
an absent reply when framing rejects a request. The digest ledger keeps
the successful draws in log order. A terminal branch that disagrees with
either record has zero weight.

For a canonical signature, equality of digest addresses fixes both the
frame and randomizer. The frame fixes the request and canonical encoding
fixes the reply bytes. Strong freshness then excludes a logged digest
address while allowing a different valid signature on a previous request.
On the independent-memo run, full-verifier acceptance without an unopened
hit is therefore bounded by the sum of the target-hit and fresh-coverage masses.
[Signing-log invariant](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalSigningLog.lean) ·
[Terminal split](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalFreshForgery.lean) ·
[Sampled event masses](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalForgeryEvents.lean)

## Memo and structural bounds

The joint comparison pays for hidden-value and randomizer disagreements on
each direct call. The structural search then bounds target hits in the stock
verifier's ordered query log. The bound left to prove for the final theorem
is the probability of a fresh digest whose FORS leaves were already disclosed.
[Joint comparison](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalJointAdvantage.lean) ·
[Structural search and stock bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalTargetSearch.lean)

## Whole-run FORS and composition

The deferred runtime records the sampled nonce and digest when a frame is
first signed and reuses both on repeated requests. The load guard charges
trace at its first crossing. On live branches, the continuation bound
accounts for direct queries, signing calls and the terminal digest read.

The port builds all three production bounds with their archived types.
In particular, the benchmark gives advantage below `2⁻²⁷` at up to
`2⁴⁸` direct hash calls and `2⁶⁴` classical signing requests. The exact-type
regression checks all three statements through `import HashSig`.
[Whole-run bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsSecurity.lean) ·
[Production theorems](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeability.lean) ·
[Exact-type regression](../../HashSigTest/ModuleAPI/QuantumStrongUnforgeability.lean)

## Landing checks

Use the game cut's checklist for the human review of
`QuantumGame.advantage`. Carry that design note with the game slice.
[Model review checklist](slh-dsa-qrom-suf-cma.md#qrom-review-checklist)

Cut the slices from the validated integration tree and regenerate
`HashSig.lean`, `ToMathlib.lean`, `VCVio.lean`, and `VCVioTest.lean`
as applicable. Each cut should contain its own regressions and docs.
Build the combined tree and run `lake lint`, the import and exposure
checks, the production axiom sweep, and the downstream consumer build.
Build and check each review cut on its own base. On the final landing
tree, check all three exports in
`SLHDSA.SHAKE128s`: `slhDsa_qrom_sufCma_27`, `slhDsa_qrom_sufCma_le`,
and `slhDsa_qrom_sufCma_le_closed`. Compare their kernel axiom sets
and compile the exact-type regression with only the HashSig umbrella.
`lake test` builds it with `HashSigTest`, and the external consumer job
builds it as a downstream module.
[Public type regression](../../HashSigTest/ModuleAPI/QuantumStrongUnforgeability.lean)
[Contribution guide](../../CONTRIBUTING.md)
