# Parallel strong unforgeability of SLH-DSA-SHAKE-128s

[The public theorem](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeabilityParallel.lean)
bounds fresh acceptance by the FIPS wire verifier under one key and a shared
ideal hash table. Signing is deterministic and uses pure mode.
The adversary may keep entangled memory, apply finite-outcome
trace-decreasing local instruments and adaptively interleave coherent batches
with classical signing attempts. Direct queries use a finite input window B
chosen by the adversary. Honest algorithms may read beyond it.

On every path, the general bound requires width at most P, at most d direct rounds
and at most Q direct evaluations. The signing cap s satisfies `s ≤ 2^64`.
Its analysis parameters are a real `0 < κ ≤ 1` and a natural clock offset m
with `m + d ≤ 5183219916972321704`. The experiment gives no direct access to
a permutation and covers a single key.

[These Lean certificates](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForgeryCertificate.lean)
allow up to 2⁶⁴ signing attempts, including failures and repeats.

| Direct evaluations Q | Rounds d | Strong forgery probability below |
|---:|---:|---:|
| 2⁴⁰ | 2¹⁶ | 1.964903 × 10⁻¹⁸ |
| 2⁶⁴ | 2³² | 5.334338 × 10⁻⁹ |
| 2⁶⁴ | 2⁴⁰ | 1.365265 × 10⁻⁶ |
| 2⁷² | 2⁴⁰ | 0.0003495203 |
| 2⁸⁰ | 2⁴⁰ | 0.09026527 |

Each batch spends one round and its width in evaluations. If every batch
has at most P lanes, the effective work cap is min(Q, Pd). In particular,
2⁴⁰ lanes and 2⁴⁰ rounds suffice for the last guarantee without a separate
work assumption. Depth counts direct oracle rounds. The proof makes no
assumption about the cost of implementing SHAKE or a permutation.

The derivation starts with the projected FORS coverage estimate.
[Wire.meanMass_le](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsMean.lean)
covers all canonical setups and continues across load-guard crossings.

## A shared database

Let ρ be a positive input of trace t. Write Λ for the expected κ-score on ρ.
Let μ be the mean candidate potential at the current ledger and remaining
disclosure horizon. These expectations include the input mass.
For a batch of k additive oracle calls and 0 ≤ κ ≤ 1,
[Batch.liveScore_active_le](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsRuntime.lean)
gives

    √Λout ≤ √Λin + √(6 (1 + κ) μ w),     0 ≤ w ≤ k t.

Here w is the trace-weighted number of distinct eligible addresses whose net
response character is nonzero. For example, two lanes at one eligible address
contribute at most one in a normalized Fourier block. Opposite characters
contribute zero. The bound permits superposed addresses and mixed inputs.
For arbitrary entangled spectator registers and port layouts,
`liveScore_queryStep_le` gives the width version using k t.

1. [BatchFourier](../../VCVio/Quantum/Oracle/Compressed/BatchFourier.lean)
   identifies the actual `compressedRuntime.batch.step` and its Fourier blocks.
   The proof changes basis without measuring. The squared norm of
   `activeFactor` on each block gives that block's contribution to w.
2. [PhaseBatch](../../VCVio/Quantum/Oracle/Compressed/PhaseBatch.lean)
   groups the characters by address before charging the active cells.
   On the component with no marked answer, sum the output marked masses
   once per active address. The component already marked pays its input norm.
3. [ForsMixture](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsMixture.lean)
   represents future coverage by a mixture of marked-answer tests and a
   constant test for a crossed threshold. Two independent tapes give coverage
   probability 2p − p². Mixing that test with one tape at weights κ and 1 − κ
   gives p + κp(1 − p).
4. [ForsBatch](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsBatch.lean)
   bounds the mixture on each block. Combining the blocks in squared norm
   and lifting to positive inputs preserves the serial per-address rate.

## A fresh signing read

For 0 < κ ≤ 1, [Batch.batch_then_sign_le](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsSigning.lean)
bounds the expected score plus the occupancy reserve after the batch and a
fresh uniform read. The nonce family is a nonempty finite set R embedded
injectively into the incoming occupancy mask. With a reserve rate
b = kappaReserve(κ) / |R| and incoming masked occupancy O, the bound is

    (√Λin + √(6 (1 + κ) μ w))² + b (O + k t).

Λin and μ use the horizon n + 1. The read adds the disclosed view and leaves
horizon n. The whole nonce family leaves the mask. Only the actual read
address leaves the eligible set. Freshness is an input to this read model.
[The grouped characters](../../VCVio/Quantum/Oracle/Compressed/BatchFourier.lean)
identify which addresses can increase occupancy.

## Projection at the scheme history

[projected_fors_batch_le](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsProjected.lean)
uses the SHAKE-128s parser, threshold 2, nonce cache, unsigned signing families
and the targets of a publicly separated setup. It applies one good projector
before the batch. Both diagonal statistics commute with it. The score obeys
the width estimate above and the masked occupancy grows by at most k t,
relative to the state before projection.

In the same module, `projected_batch_then_sign_le` feeds the surviving substate
directly into the compiled deferred signing port. Sum the score over the nonce
and the actual reply branches. The displayed signing bound applies to this sum
with w set to k t before projection. The service retains all batch responses
and the entangled workspace. This statement requires an in-domain
game address map, a frame in the signing scope with no cached nonce, a live
load guard, and n ≤ 2⁶⁴. It charges the primary score and occupancy reserve.

## From a batch to an adaptive ledger

[ParallelOverlay](../../VCVio/Quantum/Oracle/ParallelOverlay.lean) tensors the public
routing isometries and groups the live registers into a single base port. For every
fixed table the matrix identity `decode_query_prepare` gives the simultaneous
additive oracle with overrides, even when several lanes use the same address.
[The scheme routing](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsOverlay.lean)
uses `openAt` at the current served ledger. The projected compressed experiment
prepares the ports, projects once, applies the shared batch and decodes.
The decoder is a contraction on arbitrary inputs. The total-table invariant
makes decoding lossless on every reachable batch.

[The harmonic step](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsHarmonic.lean)
counts the t completed rounds. Let d be the round cap, k the current width
and T the incoming trace. Write μ for the live ledger mean and r for the signing
occupancy rate `kappaGuardRate κ`. The additive charge is

    (d + 1) [6(1 + κ) μ k T + r max(k − 1, 0) T / (t + 1)].

One round pays the first lane from the harmonic reserve. Extra lanes pay their
occupancy at this round's denominator. A zero-width batch advances the clock
with zero charge. The score term uses all lanes, so the sharper active-weight
estimate of the local theorem is still available for future improvements.

[LedgerRun](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsLedger.lean)
indexes a derivation by visible register, completed rounds, remaining point
allowance, cache, ledger, joint state, terminal mass and accumulated charge.
The induction allows different continuation widths after each outcome.
Fresh signing installs a uniform nonce and sums over the actual compiled
replies. The reuse rule needs an unchanged disclosure set and a nondecreasing
ledger length within the horizon. A stopped branch contributes zero.

For a separated setup, a signing scope, 0 < κ ≤ 1 and a signing horizon at most
2⁶⁴, `LedgerRun.initial_le` bounds live fresh coverage by

    (d + 1) [r H_d + 2⁻⁹¹] + accumulated charge,

where H_d is the harmonic number. The initial database, cache and ledger are
empty. [LedgerRun.work_depth_le](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsWork.lean)
bounds live fresh coverage by

    (d + 1) [r H_d + 2⁻⁹¹] + (d + 1) Q [6(1 + κ) 2⁻⁹¹ + r]

for at most Q direct evaluations. This coarse estimate uses the worst live mean on every
branch. Use the history-dependent estimate when the mean is much smaller.
[The regression](../../HashSigTest/ModuleAPI/ParallelLedger.lean) checks that
the coarse bound is below 2⁻³² at d = 2¹⁶, Q = 2⁴⁰, κ = 1/1024 and s = 2⁶⁴.

## From a public computation to the ledger

[Wire.Program](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsWire.lean)
is a `QuantumComp` on a finite register with finite-outcome local instruments
that may decrease trace. The program depends on the public key. A batch of
width k uses one oracle round and k points, including repeated lanes.
An empty batch still uses a round. A classical signing request returns
optional signature bytes and spends one request, even on failure or a repeat.
The program outputs a byte forgery. All three budgets hold on every path.

The compiler closes a finite domain over structural and randomizer inputs, bounded direct inputs and
every nonce at each possible signing or terminal frame. The frame recursion
includes failure and every encoded signature. The signing support proof
justifies using this finite set even though arbitrary byte strings have
infinite support as a type.

1. [BatchRecorded](../../VCVio/Quantum/Oracle/Compressed/BatchRecorded.lean)
   proves preservation of total tables and recorded answers under coherent
   batches. [ForsRecords](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsRecords.lean)
   carries both properties through routing and projection at a separated key.
2. [Wire.evaluate](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsEvaluate.lean)
   computes the terminal test and the comparison charges. The signing log
   contains only requests and public replies. The experiment retains the
   nonce cache and digest ledger, and hides the digest from the continuation.
3. [Wire.certify_sign](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsSignCompile.lean)
   splits on the actual frame and cache lookup. A valid uncached frame draws a
   uniform nonce. Repeats and invalid frames preserve the set of disclosures.
   [Wire.ledger](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsPublic.lean)
   derives the live ledger, including the terminal log and table invariants,
   from a separated setup and the three limits.
4. [Wire.fullMass_le_liveMass](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsFull.lean)
   pays for the trace of the entire continuation at a guard crossing.
   Spending k points covers the possible occupancy increase in a batch.
   Fresh signing uses the guard reserve over the nonce family.
5. [Wire.public_pair_law](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsMean.lean)
   splits the top root out of the uniform graph and pairs it with the public
   seed. This bounds the exceptional prefix probability by 2⁻¹⁶⁵.

For an arbitrary initial substate, 0 < κ ≤ 1 and at most 2⁶⁴ requests, the
resulting estimate for `Wire.meanMass` is

    (d + 1) [r H_d + 2⁻⁹¹ + Q (6 (1 + κ) 2⁻⁹¹ + r)]
      + 2 / 2⁶⁰ + 5 Q / 2¹²⁸ + 1 / 2¹⁶⁵.

Here r = (1 + (1 + κ)² / κ) / 2¹²⁸. The last three terms pay for the
guard and exceptional prefixes. At d = 2¹⁶, Q = 2⁴⁰ and κ = 1/1024,
`meanMass_work40_depth16` gives a strict bound of 1.747962 × 10⁻¹⁰.

## Adaptive mean and variance

[LedgerRun.charge_le_mean](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsDeviation.lean)
uses the positive excess of the live mean over the ideal empty-ledger mean μ₀.
The serial backward expectation of this excess bounds it on any live ledger.
At the start its concave score costs at most twice the ledger standard deviation σ.
Fresh signing contracts this score plus a reserve for occupied unsigned cells.
A batch of width k spends k copies of the incoming score. The remaining copies
are valid because the occupancy increase is at most k times the incoming trace.
This uses the [same occupancy inequality](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsGuard.lean)
that controls guard crossings. It does not require independence between the width
selected by the program and the disclosures so far.

[Wire.meanMass_le_adaptive](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsAdaptive.lean)
accepts the original three public program limits. For an arbitrary natural offset m
set n = d + m. The compiler starts the proof clock at m, so the occupancy denominator
is at least m + 1 and each batch still spends one round. The observable equality
[coverage_eq_at](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsPublic.lean)
proves independence from this choice. With r = (1 + (1 + κ)² / κ) / 2¹²⁸ the bound is

    (n + 1) [r H_n + 2⁻⁹¹
      + Q (6 (1 + κ) (μ₀ + 2σ + 5 Q / 2²¹⁹) + r / (m + 1))]
      + 2 / 2⁶⁰ + 5 Q / 2¹²⁸ + 1 / 2¹⁶⁵.

The term proportional to (n + 1) Q² is the reserve for signing reads of occupied
cells. It remains explicit even when small. Increasing m reduces the extra-lane
reserve and raises the factor n + 1. Changing κ affects both r and the mean charge.

[The finite certificates](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsAdaptiveCertificate.lean)
use the fourteenth-moment estimate μ₀ ≤ 20732504062 / 2¹⁶⁸, the Touchard estimate
σ ≤ 2⁻¹⁵⁷, and H_n ≤ 65 for n ≤ 5183219916972321704. Each row allows 2⁶⁴ signing
attempts, including load-guard crossings and exceptional public prefixes.

| Work Q | Rounds d | κ | Offset m | Fresh coverage below |
|---:|---:|---:|---:|---:|
| 2⁴⁰ | 2¹⁶ | 2⁻⁴ | 2¹¹ | 1.73478 × 10⁻¹⁸ |
| 2⁶⁴ | 2³² | 2⁻¹⁰ | 2²³ | 2.64476 × 10⁻¹¹ |
| 2⁶⁴ | 2⁴⁰ | 2⁻¹² | 2²⁸ | 6.74769 × 10⁻⁹ |
| 2⁷² | 2⁴⁰ | 2⁻¹² | 2²⁸ | 1.72828 × 10⁻⁶ |
| 2⁸⁰ | 2⁴⁰ | 2⁻¹³ | 2²⁸ | 0.000499463 |
| 2⁸⁰ | 2⁴⁸ | 2⁻¹⁵ | 2³³ | 0.127797 |

The first row is now dominated by the guard allowance 2⁻⁵⁹. The offsets and
score parameters are witnesses for these bounds. Optimality is not assumed.

## Exact trace balance

[BatchOverlay](../../VCVio/Quantum/Oracle/Compressed/BatchOverlay.lean)
proves that routing, calling and decoding preserve the trace on a compressed
total table. The proof takes an arbitrary operator in the image of compression.
It transports the routed call to the purified table, then reads each diagonal
block at a function H. Each such block undergoes a simultaneous permutation
on the visible lanes. Summing its trace over H recovers the entire trace.
This argument permits correlations between the table, addresses and retained
memory. It does not measure the table during execution.

[The SHAKE-128s call](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsTrace.lean)
moves the good projector across the public preparation. The projector preserves
total-table support. For the good projector G at the current history and
incoming state ρ, the resulting identity is

    potential(1 − G, ρ) + trace(overlayPost(ρ)) = trace(ρ).

[The signing port](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsTraceSteps.lean)
preserves trace after summing over its possible replies. Averaging over a fresh
nonce preserves this equality. Local quantum operations can decrease trace.

[Wire.exits_add](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsBalance.lean)
sums the three contributions along the unstopped computation, starting from
the empty database. For any canonical setup and any initial substate,

    local discarded mass + projection loss + terminal mass = initial trace.

Projection loss is the sum of rejected weights at actual arrivals. Terminal
mass is counted just before testing fresh coverage. `Wire.fullMass_le_terminal`
bounds the accepting mass of that test by the surviving mass. The balance
requires neither query caps nor a separation hypothesis. It identifies which
terms a comparison must pay but gives no small numerical bound on projection
loss by itself.

## Separate structural search experiment

[Wire.structural](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/WireTarget.lean)
feeds the same public program into the structural target experiment and
preserves any pathwise port charge bound. [The API test](../../HashSigTest/ModuleAPI/ParallelCompiler.lean)
checks both estimates at the same budgets. The structural test uses a fixed
base table and independent memo, while coverage uses a compressed database,
deferred signing and a projector. Their sum would mix two different experiments. [WireBench](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/WireBench.lean)
gives separate bounds at 2⁶⁴ evaluations and 2⁴⁰ rounds. The projected coverage bound
is below 6.74769 × 10⁻⁹ and the separated structural target bound is below
2.38419 × 10⁻⁷.

The terminal comparison below transfers coverage to canonical direct
queries with deferred signing. The framed slice comparison below accounts
for signing aliases and secret-key queries. The canonical forgery reduction uses a shared table
and a joint test. The final sections bound the verifier contribution on that same run.
The per-lane mean term still charges all lanes,
so retaining the active eligible weight may tighten a joint comparison.

Run `lake --wfail build HashSigTest.ModuleAPI.ParallelCompiler` for the public
program regressions and `lake --wfail build HashSigTest.ModuleAPI.ParallelLedger`
for the ledger calculation.

[The trace tests](../../HashSigTest/ModuleAPI/ParallelTrace.lean) check immediate
submission, local termination with no surviving outcomes, and the two separate
bounds on one public program. Run `lake --wfail build HashSigTest.ModuleAPI.ParallelTrace`.

## Serial adversaries at width one

[SerialAdvantage](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SerialAdvantage.lean)
proves `advantage_eq_publicForgery` for every serial adversary. The equality
requires no budget. It compares both games on the union of their finite
domains and then restricts the table to the parallel domain.

Each coherent call becomes a singleton batch. A classical hash read prepares
and measures a fresh lane beside the original workspace. Private coins and
local instruments consume no queries. Signing appends every request and
reply to the log, including a rejected request. The fixed-table proof
preserves the winning mass even for trace-decreasing instruments.

The theorem `serialProgram_caps` preserves the signing cap. With at most
`q` direct calls, the compiled program has width at most one. Its depth
and work are each at most `q`. The [API test](../../HashSigTest/ModuleAPI/SerialEmbedding.lean)
applies the parallel theorem to `QuantumGame.advantage` with these caps.

The converse direction remains open. A translation from parallel to serial
programs must represent dependent local outcomes and changing register
types in a fixed workspace. The generic lane serialization theorem in
[Sequentialize](../../VCVio/Quantum/Comp/Sequentialize.lean) assumes unit
replies. Signing returns optional bytes and shares the game transcript.

## Projection cost on the deferred history

[BatchTransition](../../VCVio/Quantum/Oracle/Compressed/BatchTransition.lean)
groups response characters by database address. Each distinct targeted cell
with a nonzero net character contributes once. The bound on squared leakage
adds over cells because a later operation on a different cell commutes with
the earlier cell's good projection.

For density ε = 2⁻¹²⁸ the transition rate is
(√2 + 2√ε)² ε/(1 − ε). [ProjectionStep](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ProjectionStep.lean)
reserves ε/(1 − ε) for an active address awaiting release.
[ActiveReserve](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ActiveReserve.lean)
proves that inactive addresses preserve occupancy exactly, even for
entangled inputs. Targeted and unreleased rows are disjoint. Each Fourier
block can therefore spend its width only once across the two masks.
Write r for the maximum of the two rates. Starting with the empty database, at each separated
setup [ProjectionHistory](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ProjectionHistory.lean)
proves

    projection loss + released reserve ≤ r Q + release charge.

The two statistics use the same pre-signing state after nonce installation.
The charge measures weight outside the newly released projector. The reserve
prices occupancy on those rows. The charge can be paid from the reserve in expectation
over graph labels. The argument below uses no pointwise cancellation.

[ProjectionCost](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ProjectionCost.lean)
proves r ≤ (2 + 10⁻¹⁸) / 2¹²⁸. With zero signing requests both release terms vanish.
On compressed total-table states, routing the rejected component gives exactly
the projection loss. This compares two executions with identical public offsets.
Changing hidden rows requires a further comparison.

## Averaging the release charge

[Wire.meanProjection_le](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ProjectionMean.lean)
bounds the expected trace removed by all direct-call projectors in the
deferred experiment. For any initial substate and any public-key-dependent
program with at most Q direct evaluations on each path, it gives

    mean projection loss ≤ r Q + 2⁻¹⁶⁵.

The expectation includes the uniform canonical setup, nonce draws and
instrument outcomes. There is no restriction on the number of signing
requests in this estimate. At Q = 2⁶⁴ the bound is below 1.0843 × 10⁻¹⁹.
At Q = 2⁸⁰ it is below 7.1055 × 10⁻¹⁵.

1. Fix both seeds and the padding, then group the graph cells by public
   root. Each group fixes the program and the finite database domain.
   Redrawing any unavailable label preserves membership in the group.
2. [ProjectionRedraw](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ProjectionRedraw.lean)
   proves that batched queries preserve equality of the states across
   such redraws. A signing branch preserves equality for each label that
   remains unavailable **after** updating the ledger. This permits the
   signature itself to reveal previously hidden labels.
3. At a signing arrival fix the installed nonce. Total-table support
   [annihilates the uniform answer direction](../../VCVio/Quantum/Oracle/Compressed/TotalTablePotential.lean).
   The [one-request inequality](../../HashSig/SLHDSA/SHAKE128s/Quantum/Memo/JointRelease.lean)
   now bounds the sum of release charges by the sum of released reserves
   within the group. The serial and parallel histories use this same lemma.
4. [ProjectionAverage](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ProjectionAverage.lean)
   cancels the finite reserve sum at each signing arrival and averages
   over the nonce. Induction accounts for each batch at its actual width.
   On exceptional public pairs the trace identity bounds the entire loss
   by one, giving the single additive prefix term.

## Squared error on direct queries

[BatchKraus](../../VCVio/Quantum/Oracle/Compressed/BatchKraus.lean) represents
a routed batch by a single contraction and proves that the entire address
tuple is preserved. Two overlays agreeing outside a set have equal operator
columns when all lanes avoid that set.

For a history h, let G be its good projector, U the opened graph call and
W the full canonical graph call. The incoming substate ρ retains the workspace
and the shared compressed database. Write H for the weight of the union of
rows where a lane correctly guesses an unavailable graph label.
[HiddenStep](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/HiddenStep.lean)
proves the local inequality

    tr((UG − W) ρ (UG − W)†) ≤ tr((1 − G) ρ) + 4 H.

[HiddenBatch](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/HiddenBatch.lean)
prices this union by summing over lanes on the same state. Redrawing
a guessed label preserves its availability status and, while unavailable,
the incoming substate. [HiddenHistory](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/HiddenHistory.lean)
carries this invariant through deferred signing and adaptive batches.
[HiddenMean](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/HiddenMean.lean)
gives E[Σ H] ≤ Q / 2¹²⁸ on all public-key fibres.

[Wire.meanBatchError_le](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/HiddenError.lean)
sums the squared operator discrepancies along the projected reference
execution and averages over the canonical draw. For every public program
with at most Q direct evaluations per path, allowing unrestricted classical signing,

    meanBatchError ≤ (6 + 10⁻¹⁸) Q / 2¹²⁸ + 2⁻¹⁶⁵.

| Direct evaluations | Mean projection loss | Mean sum of squared query errors |
|---:|---:|---:|
| 2⁶⁴ | < 1.0843 × 10⁻¹⁹ | < 3.253 × 10⁻¹⁹ |
| 2⁸⁰ | < 7.1055 × 10⁻¹⁵ | < 2.132 × 10⁻¹⁴ |

## Terminal comparison with the full canonical graph

[Wire.graphRun](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/TerminalRun.lean)
has two direct-call semantics. The projected run uses UG and the canonical
run uses W. In both runs the compiled signing service samples a nonce on
a fresh valid request and retains its cache on repeats. The service updates
the private digest ledger and appends the public reply to the log. The terminal test
can depend on the setup, forgery, nonce cache, ledger, log and retained
quantum state.

[RootComparison](../../VCVio/Quantum/Foundations/Continuation.lean) expresses
a square-root triangle inequality after a common trace-decreasing quantum
operation. A trace-decreasing terminal measurement satisfies it. The proof
sums the squared difference weights across the outcomes of any preceding
instrument. Together these weights cost at most the incoming difference
weight, even if each outcome selects a different continuation.

[Wire.graphRun_root_le](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/TerminalHybrid.lean)
compares a direct batch before a common canonical continuation. The induction
then compares the two continuations on the projected post-state. With one
new squared error a, remaining error b and d remaining rounds, the two
root charges satisfy

    √a + √(d b) ≤ √((d + 1)(a + b)).

Local outcomes and signing replies use the same depth on each branch.
When there are no direct rounds the two executions agree for every terminal
observable. Averaging over the canonical draw gives
[Wire.meanGraph_le](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/TerminalMean.lean).
For a common test satisfying RootComparison, at most d direct batches and
Q direct evaluations per path,

    √Mcanonical ≤ √Mprojected + √(d ((6 + 10⁻¹⁸) Q / 2¹²⁸ + 2⁻¹⁶⁵)).

No signing cap enters this comparison. At 2⁶⁴ evaluations and 2⁴⁰ rounds
the squared error term is below 3.57628 × 10⁻⁷. The cross term matters when
converting the comparison to a probability bound.

### Fresh FORS coverage

[Wire.graphRun_projected_eq](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/TerminalCoverage.lean)
identifies the projected side with the unstopped coverage interpreter on
every history. In particular, after a zero-mass signing reply the entire
continuation has zero accepting mass. The terminal effect reads the forged
message digest from the retained compressed table using the signing log.

[These certificates](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/TerminalCertificate.lean)
all allow 2⁶⁴ signing requests. The two columns bound the same coverage
event under their respective direct-call semantics.

| Work | Rounds | Projected bound | Canonical graph bound |
|---:|---:|---:|---:|
| 2⁶⁴ | 2³² | < 2.64476 × 10⁻¹¹ | < 1.80787 × 10⁻⁹ |
| 2⁶⁴ | 2⁴⁰ | < 6.74769 × 10⁻⁹ | < 4.62624 × 10⁻⁷ |
| 2⁷² | 2⁴⁰ | < 1.72828 × 10⁻⁶ | < 0.000118439 |
| 2⁸⁰ | 2⁴⁰ | < 0.000499463 | < 0.0307799 |

The canonical graph here installs the canonical offsets on direct calls.
Signing still uses the deferred service. The table gives no bound on
strong forgery by itself.

Run `lake --wfail build HashSigTest.ModuleAPI.ParallelTerminal` for the
zero-round identity, public comparison and numerical regressions.

## Randomizer queries and aliases

[The stopped experiment](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceRun.lean)
keeps a single uniform key throughout. A coherent query uses the warm
canonical cache and the framed PRF_msg overlay. Each signing frame has
a raw tape entry whose truncation supplies the signing nonce. The experiment
counts the full surviving trace as a success in three cases.

* The key equals the public seed at initialization.
* A signing request has a framed nonce equal to the key.
* The submitted signature parses and its randomizer equals the key.

Otherwise the terminal test measures fresh FORS coverage. Write C for
canonical coverage and R for the resulting stopped mass. For d rounds,
Q direct points and s signing requests, [the mean comparison](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceMean.lean)
proves

    √R ≤ √(C + (s + 2)/2¹²⁸) + √(4dQ/2¹²⁸).

[The batch estimate](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceBatch.lean)
sums squared error over all keys on the same canonical state. For each
basis input the image of the lane guesses has cardinality at most the
width. This argument allows repeated guesses and entangled lanes.
[The adaptive proof](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceHybrid.lean)
keeps the key sum inside each branch comparison. A stop can spend one
key's incoming trace. The alias allowance is inside the first root and
does not acquire a depth factor.

[Cache completion](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceTape.lean)
identifies the mean over signing tapes with deferred canonical coverage.
Outputs outside the signing frames may be fixed arbitrarily or sampled
independently by `sliceCoverage_sampled_root_le`.

[Certified stopped masses](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceCertificate.lean)
allow 2⁶⁴ signing requests.

| Work | Rounds | Coverage or alias |
|---:|---:|---:|
| 2⁶⁴ | 2³² | < 5.3344 × 10⁻⁹ |
| 2⁶⁴ | 2⁴⁰ | < 1.36527 × 10⁻⁶ |
| 2⁷² | 2⁴⁰ | < 0.00034953 |
| 2⁸⁰ | 2⁴⁰ | < 0.090266 |

## One terminal test and one raw table

[The comparison for a general test](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceMean.lean)
uses the same terminal test on both sides of each comparison.
The test must satisfy `RootComparison` and ignore the private nonce cache.
It may inspect the signing log and digest history.
For a projected mean at most P, let G be `graphCharge d Q` and R the
stopped mass averaged over an independent draw of the outside answers.
Then `meanSlice_le_of_projected` gives

    √R ≤ √((s + 2)/2¹²⁸ + (√P + √G)²) + √(4dQ/2¹²⁸).

The joint projected event pays each comparison once.

[The common domain](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceDomain.lean)
contains the canonical addresses and the direct and digest inputs for every public key.
Closing it under randomizer inputs also covers every reachable signing frame.
[The joint law](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceCoupling.lean)
holds for fixed key and seed. Sample the signing tape, fill the remaining framed
suffixes independently and patch a fresh raw table.
An observer sees exactly the law of a single uniform raw table together with
its truncated answers on the signing frames. The memo uses its default off those frames.

[The agreement lemmas](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceAgreement.lean)
compare individual operations on fixed canonical tables.
Outside the seed and request stops, signing can use the independent memo and
the original table. The digest and signature bytes agree with the patched run.
Outside the seed and submission stops, the patch preserves the wire verifier's decision.

## Strong forgery on the canonical graph

[The canonical experiment](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceCanonical.lean)
samples a graph, an independent signing key and a uniform raw table on the
closed domain of the public program. The graph supplies the canonical overlay.
The same table underlies each coherent query, the signing service and the byte
verifier. A win requires freshness against the full log.

[Batch readout](../../VCVio/Quantum/Oracle/Compressed/BatchReadout.lean)
preserves each decompressed table row with its correlated workspace.
[Adaptive readout](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceUniform.lean)
lifts this identity through the program. The coupling averages over all
remaining suffixes for the same key and table, including those outside the
signing frames. Alias exits charge the incoming trace.

[The joint test](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceEvent.lean)
covers prefix exceptions, hidden verifier hits, structural target hits and
fresh FORS coverage. The classification uses the logged signing nonces.
[The disjoint split](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/SliceSplit.lean)
uses total-table support to identify the covered part exactly with the
existing projected FORS mean.

For `canonicalForgery_le`, take P in the comparison above to be
`adaptivePrice κ m d Q + meanGraph program ρ .projected uncoveredTest`.
Square the right side and add 2⁻¹⁶⁵ for the exceptional public prefix.
The theorem requires s ≤ 2⁶⁴, 0 < κ ≤ 1 and m + d ≤ 5183219916972321704.

## FIPS key generation and the public experiment

[The public experiment](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ProgramForgery.lean)
draws one finite uniform table before running FIPS key generation.
The public key selects a parallel program. The coherent gates, FIPS signer
and final FIPS verifier all read that same table. The game records each
request and its optional byte reply to test strong freshness.

The [finite domain](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForsWire.lean)
includes the direct address window and the canonical inputs.
It also includes the inputs reached during FIPS key generation, signing
and verification. The collection follows every supported signing reply
and every possible local measurement outcome.
This covers even a verifier that reads beyond the direct address window.

[The key-generation law](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ProgramKeys.lean)
retains both wire keys and all answers in the domain selected by the public key.
The proof first transfers the **whole** table and both keys to the canonical sampler.
Only then does it restrict the independent base table to the selected domain.
Restricting before that transfer could lose the dependence between the root and the oracle.

`wireRun_congr` proves that the remaining answers cannot change the winning mass.
`wireRun_full` identifies the FIPS operations with the canonical operations
on every program branch. Thus `publicForgery_eq_canonical` gives equality
for any table covering all program domains, without work, depth or signing limits.
`publicForgery_le` specializes the result to the common domain. It has the same
charges and hypotheses as `canonicalForgery_le`.

## Closing the verifier allowance

The projected verifier measurement counts exceptional prefixes, hidden
matches and structural hits on rows outside fresh coverage. The proof
bounds each contribution on the projected run.

1. [Hidden reads](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/VerifierLeaf.lean)
   cost 3824 / 2¹²⁸ times the incoming trace. Fixing the public root fixes
   the program and the domain. Extending each database weight by zero
   outside this fibre permits the serial unopened-label lemma to apply.
   [Adaptive continuations](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/VerifierHistory.lean)
   preserve the equality of weights under redraws of unavailable cells.
   Local loss can only decrease this charge.
2. The first-deviation classification restricts structural hits to parents
   available at the terminal ledger. At a [first read](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/TargetWitness.lean)
   the verifier chooses its address before receiving that answer. Replaying
   the transcript up to this read proves independence from the addressed cell.
3. [The terminal estimate](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/TargetLeaf.lean)
   bounds the good component by 3824 / 2¹²⁸ times the trace, and the
   complementary weight by the remaining projection potential. Squaring
   the sum of the two amplitude bounds costs at most twice their summed
   probabilities. [The history proof](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/TargetHistory.lean)
   pays that potential from the same budget used to control projection loss.
   The target test vanishes on exceptional prefixes.

The structural estimate uses twice the per-evaluation bound in
`projectionRate_le_sharp`. With N = 2¹²⁸, the resulting verifier allowance is

    V(Q) = (4.000000000000000002 Q + 11472) / N + 2⁻¹⁶⁵.

Write C for a projected FORS estimate and G for graphCharge d Q.
[The assembly](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/ForgeryBound.lean)
proves

    Pr[win] ≤ (√((s + 2)/N + (√(C + V(Q)) + √G)²) + √(4dQ/N))² + 2⁻¹⁶⁵.

The two prefix allowances occur at different stages. The outer term
protects the raw-table signing transfer. The inner term pays for the
prefix alternative in the projected joint test. For the general bound,
C is adaptivePrice κ m d Q, where s ≤ 2⁶⁴, 0 < κ ≤ 1 and the proof
clock satisfies m + d ≤ 5183219916972321704. Each numerical theorem
rounds four square roots upwards using integer witnesses at scale 10²¹.

Run `lake --wfail build HashSigTest.ModuleAPI.ParallelSlice` to check the
public API, including the width-only guarantee, zero rounds, a binding
width cap and invariance under adding unused addresses.
