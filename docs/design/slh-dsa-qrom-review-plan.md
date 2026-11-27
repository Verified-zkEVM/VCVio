# Review series for the SLH-DSA-SHAKE-128s QROM proof

Start with the wire experiment and its classical embedding. Review the
generic quantum infrastructure in parallel. The last slice exports the
concrete strong-unforgeability theorem from the production HashSig library.
[Proof and model scope](slh-dsa-qrom-proof-plan.md) ·
[Production statement](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeability.lean)

## Integration base

The audited proof is at `67b431a96` on
`prototype/slhdsa-qrom-fresh-signing`. Its history contains the earlier
proof prototypes and uses the parallel-QROM search head `fd1804d6a`
(#1190, based on #1188). The diff from that search head to the audited
proof contains 42 commits and changes 129 paths. Both heads share
merge base `f1e63c780` with the local `origin/main` snapshot `84928e95c`.
The game-only candidate `2e0043dc0` is already based on `84928e95c`.

Port the complete proof once to the intended landing base with the
parallel-QROM prerequisites available. The local main snapshot uses
Lean and Mathlib 4.36 and advances the PolyFun pin from `528b3b1f`
to `713d8857`. Check the support lemmas and preserve both sides of
the `LoggingOracle/Core.lean` changes. Regenerate the umbrella imports
from the combined files. The source allocations below follow the
audited import graph. Each cut still needs a build on its landing base.

```sh
git merge-base 84928e95c 67b431a96
git rev-list --count fd1804d6a..67b431a96
git diff --name-status fd1804d6a 67b431a96
git diff --stat 84928e95c 2e0043dc0
```

## Review order

| Slice | Contents | Depends on |
|---|---|---|
| Game | Stock QROM game, classical embedding, finite raw domain, weighted observer, and XOR equivalence. Start from the game-only candidate with its own regressions. | Landing base |
| A | Generic finite-domain and raw-call transport, overlay, compressed basis reads, recorded answers, total-table support, and the mixed-state trace comparison. | Parallel-QROM model |
| B | Generic history, support, stopping, hybrid and continuation lemmas, plus uniform-table and logged-run facts. Include the continuation, rank-prefix and stop-before-query regressions. | Parallel-QROM search |
| Wire runtime | Compile the stock game to `QuantumComp`, preserve the joint outcome law, and transport source budgets. Use `RuntimeObserver`, `RuntimeBudget`, `CallerPhase` and the [finite-domain regression](../../HashSigTest/SLHDSA/QuantumFiniteDomain.lean) to check the cut. | Game, A |
| Canonical game | Exact canonical table sampling, hidden-value comparison and verifier classification. Use `CanonicalGameLaw`, `CanonicalVerifierClassification`, `CanonicalSigningLog`, `CanonicalArrivalBudget` and the [hidden-release regression](../../HashSigTest/SLHDSA/QuantumHiddenRelease.lean). | Wire runtime, B, parallel-QROM search |
| Memo and structural search | Independent memo, joint comparison, addressed structural search and the finite forgery domain. Use `CanonicalJointAdvantage`, `CanonicalTargetSearch` and `ForgeryFrameDomain`. | Canonical game, parallel-QROM search |
| FORS local estimates | Coverage scores, signing and direct-query estimates. Use `ForsProfileExample`, `ForsMeanOccupancy` and `ForsUnionRead`. | Canonical game |
| Deferred transport | Exact compressed and deferred execution. Use `DeferredWire`, `CoverageValidity`, `CoverageHistory` and `CoverageBudget`. | Memo and structural search, A |
| Whole-run FORS and security | The actual stopping, occupancy, signing, and terminal composition in `ForsSecurity`, the production theorem, and the final benchmark and signing regressions. | FORS local estimates, deferred transport |

The wire-runtime cut also needs `QuantumGame.oracleEquiv_eq_queryPerm`
from `XorGate.lean`. The game-only candidate has the instrument equality.
Carry the permutation equality with or before the runtime cut, whose
query compiler rewrites by it.
[XOR bridge](../../HashSig/SLHDSA/SHAKE128s/Quantum/XorGate.lean) ·
[Runtime use](../../HashSig/SLHDSA/SHAKE128s/Quantum/Runtime.lean)

A and B can be reviewed independently. The game-only regression is
sufficient for reviewing the model. Bring in the final mixed-input
basis-read cases when their signing-state lemmas are available.
[Basis-read regression](../../HashSigTest/SLHDSA/QuantumBasisRead.lean)
After the canonical game, local FORS estimates can be reviewed in parallel
with the memo and structural search. The whole-run slice brings the two
lines together.

## Landing checks

Ask a human QROM reviewer to check `QuantumGame.advantage` against
`Game.Wins`, the signing interface, shared 30-byte oracle, initial-state
independence and `Program.Within`. The FIPS 205 request carries a context
per call. The review should account for malformed requests, trace loss,
and exact-byte strong freshness.

Cut the slices from the validated integration tree and regenerate
`HashSig.lean`, `ToMathlib.lean`, `VCVio.lean`, and `VCVioTest.lean`
as applicable. Each cut should contain its own regressions and docs.
Check exact public theorem types, build each cut, run lint and the import
and exposure checks, and run the production axiom sweep after the full
build. On the final landing tree, compile a downstream invocation using
only the HashSig umbrella and compare the kernel axiom set of both the
parameterized and concrete bounds. The module API regression pins both
types. `lake test` builds it with `HashSigTest`, and the external consumer
job builds it as a downstream module.
[Public type regression](../../HashSigTest/ModuleAPI/QuantumStrongUnforgeability.lean)
[Contribution guide](../../CONTRIBUTING.md)
