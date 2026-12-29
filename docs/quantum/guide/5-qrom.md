# 5. The quantum random-oracle model

Covers: classical queries, Deutsch's algorithm, one shared random oracle, parallel rounds,
private uniform coins, classical/compressed execution bridges, parallel reprogramming,
marked search, fixed-target and secret-input inversion, and security-bit certificates. See
[conventions](../reference/conventions.md). Read first: tutorial
[chapter 6](../tutorial/6-quantum-queries.md); builds on [guide 4](4-programs-and-runtimes.md).

## A classical query inside a quantum experiment

In the quantum random-oracle model (QROM), a function $H : X \to Y$ is sampled uniformly before the
experiment, and a quantum algorithm may query it through the unitary

$$U_H\,|x, y\rangle = |x,\; y + H(x)\rangle .$$

Here $Y$ is a finite additive group; for bitstrings, $+$ is XOR. A classical query is the special
case of a basis-state input: prepare $|t, 0\rangle$, apply $U_H$ to get $|t, H(t)\rangle$, measure
in the computational basis, which reports $H(t)$ with certainty, and discard the register. That is
`Quantum.classicalQuery t`.

Replacing each query of a classical algorithm `oa : OracleComp (X →ₒ Y) α` by this program, with
VCVio's `simulateQ`, gives `oa.toQuantum`. Its distribution in the QROM is its distribution under
VCVio's lazily sampled random oracle (`qromEvalDist₂_toQuantum_eq_randomOracle`), with no query
bound. So the QROM restricted to classical algorithms is the classical random-oracle model. Tests:
`queryZero` returns $H(0)$; the adaptive `queryTwice` returns $H(H(0))$.

For a classical algorithm that also samples private coins,
`oa : OracleComp (unifSpec + (X →ₒ Y)) α`, use `oa.toQuantumRandomized` from
`Oracle/ClassicalRandomized.lean`. Uniform samples become local operations via `QComp.coinImpl`;
function queries become ordinary `classicalQuery` calls. `run_toQuantumRandomized` preserves the
complete fixed-function run, and `qromEvalDist₂_toQuantumRandomized_eq_randomOracle` identifies
its law with execution under one lazy random-oracle cache. The budget theorem
`IsQueryBoundP.isQueryBound_toQuantumRandomized` counts the right-hand function queries and leaves
all private samples uncharged. The source and result types lie in `Type`.

## Deutsch's algorithm

One quantum query can do what needs two classical ones. Take $X = Y = $ `Fin 2` and start in
$|+\rangle|-\rangle$, where $|-\rangle = \tfrac{1}{\sqrt2}(|0\rangle - |1\rangle)$. Since
$U_H|x\rangle|-\rangle = (-1)^{H(x)}|x\rangle|-\rangle$, one query gives

$$\tfrac{1}{\sqrt 2}\big((-1)^{H(0)}|0\rangle + (-1)^{H(1)}|1\rangle\big) \otimes |-\rangle,$$

which is $\pm|+\rangle|-\rangle$ if $H(0) = H(1)$ and $\pm|-\rangle|-\rangle$ otherwise. Measuring
the first qubit in the basis $\{|+\rangle, |-\rangle\}$ reports $H(0) + H(1)$ with certainty
(`VCVioTest.QuantumOracle.outcomeMeasure_deutsch`). A classical algorithm must query both points.

## The QROM as a runtime

`additiveOracleRuntime H` answers every call with $U_H$ and has no private memory. The QROM
distribution of a program is the average over all functions:

$$\texttt{qromEvalDist}\;I\;x\;\rho\;(S) = |Y|^{-|X|} \sum_{H} \Pr[\,x \text{ against } U_H
\text{ from } \rho \text{ reaches a leaf in } S\,] \qquad (\texttt{qromEvalDist\_eq\_sum}).$$

$H$ is sampled once per run, not once per call. Two consequences that justify the definition:

* A lossless program starting from a normalized state and making no calls guesses a pair
  $(x, H(x))$ with probability exactly $1/|Y|$
  (`qromEvalDistMap_guess_zero_of_trace_eq_one`). More generally, success is the successful run
  mass divided by $|Y|$ (`qromEvalDistMap_guess_zero`). In both statements, the program, initial
  state and guessing rule are fixed independently of $H$.
* If every call receives inputs in a set $S$, the run cannot tell $H$ from any $H'$ that agrees with
  it on $S$ (`evalDist_additiveOracleRuntime_eq_of_eqOn`).

## Parallel oracle rounds

`qromBatchSpec X Y` is `uBatchSpec Unit (fun _ ↦ QReg.of (X × Y))`. Its classical ports are
pairs `((), k)`, whose second component is the width; programs may vary it between calls.
Port `((), k)` acts on `Fin k → X × Y`, applying the same `H` to each
input/response pair. The basis permutation is
`parallelOracleEquiv H k`, and `parallelOracleUnitary H k` is its matrix. Slots may be
entangled and their inputs may repeat, including when the width exceeds the domain cardinality.

`QuantumRuntime.batch` batches ports with the same input and output register and no classical
result, in increasing slot order with one shared private register. Generic stateful steps need
not commute. This API requires equal `In` and `Out` and `Result = Unit`, so it does not cover the
classical-result checked/read ports of vector commitments. For the additive oracle,
`batch_oracleQuery` proves equality with the simultaneous operation
`parallelOracleQuery H k`, including an arbitrary untouched private register.
`parallelOracleRuntime_step` gives that law for a variable-width runtime.
`intertwines_batch_step` transports private-memory simulations through batching. If the
simulation preserves trace and maps one initial private state to the other,
`evalDist_batch_eq_of_simulation` gives agreement of output laws for adaptive programs.
`parallelOracleRuntime H` is `(additiveOracleRuntime H).batch`, so these generic transport laws
apply directly to the same `qromBatchSpec X Y` signature.

The coordinate subsystems and ordered subinstrument operations live in
`VCVio/Quantum/Foundations/Parallel.lean`. It imports only QuantumFoundations and Mathlib and is
staged for upstreaming to QuantumFoundations; runtime signatures and simulations live in
`VCVio/Quantum/Comp/Parallel.lean`.

`qromBatchEvalDist` samples one function from `X → Y` for the entire run. Its mixture formula,
`qromBatchEvalDist_eq_sum`, uses the original function space, so different slots and rounds
receive answers from the same random oracle. Identifying the parallel oracle with an oracle for
`xs ↦ H ∘ xs` is algebraic: sampling `H` induces a generally correlated law on these derived
functions, rather than the uniform law on all functions between the product spaces.
A width-zero call is the identity. `Comp/Sequentialize.lean` translates batch programs into
sequential programs. A point bound on the batch program gives a query bound on its translation.
[Sequentializing batches](4-programs-and-runtimes.md#sequentializing-batches)

`Oracle/Sequentialize.lean` connects that translation to the QROM. For an arbitrary source
local interpretation `I`, `qromEvalDist_sequentialize` states

```lean
qromEvalDist .instruments (x.sequentialize I) ρ = qromBatchEvalDist I x ρ
```

`qromEvalDistMap_sequentialize` also preserves every observation `f H leaf` of the sampled
function and the classical leaf together. A challenger can therefore check a relation between
the output and the same hidden function that answered every slot and round.
`IsPointBound.qrom_sequentialize` supplies the matching single-port query certificate from the
parallel program's point bound. The adapter is a separate module; `Oracle/Parallel.lean` does
not depend on sequentialization.

## Classical rounds with private coins

`OracleComp.toQuantumBatch` embeds
`oa : OracleComp (unifSpec + (X →ₒ Y).batch) α`. Each list `ts` prepares the register
`Fin ts.length → X × Y` with slot `j` in `|ts[j], 0⟩`, makes one batch call of width `ts.length`,
and measures every response slot. Uniform samples use `QComp.coinImpl` as local operations, so
they spend no oracle budget. Lists preserve order and duplicate positions. An empty list still
makes one width-zero call: one round and zero points.

`run_toQuantumBatch` identifies the full fixed-function run with classical execution against
that table, followed by the coin-only quantum embedding. Adaptive continuations and private
randomness are retained. `sampledEvalDist₂_toQuantumBatch` averages over one function;
`sampledEvalDist₂_toQuantumBatch_eq_randomOracle` gives the same law using the classical lazy
random oracle, with one cache shared across every slot and round. These APIs take `X`, `Y` and
`α` in `Type`, finite `X` and `Y`, and an additive commutative group on `Y`; the sampling laws
also require the corresponding `SampleableType` instances.

The classical budget `IsOnlineQueryBound oa (r, q)` yields the quantum round bound `r` and point
bound `q` by `IsOnlineQueryBound.isTotalQueryBound_toQuantumBatch` and
`IsOnlineQueryBound.isPointBound_toQuantumBatch`. A point-only classical bound transfers by
`IsPointQueryBound.isPointBound_toQuantumBatch`.
`qromEvalDistMap_sequentialize_toQuantumBatch_eq_unbatch` closes the semantic square: embed then
sequentialize, or classically unbatch in list order and run the lazy oracle, and the observed
output laws agree. This is a law equality; the placements of measurements in the two quantum
descriptions differ.

## Parallel compressed execution

`Oracle/Compressed/Parallel.lean` relates `(compressedRuntime X Y).batch` to the parallel QROM.
One private database persists throughout all slots and adaptive rounds. Compression is an isometry
from the purified function register into the compressed database register.
`intertwines_purifiedRuntime_compressedRuntime_batch_step` lifts its intertwining law to each batch;
`matrix_jointPost_compressedRuntime_batch` maps the complete purified joint post-state to the
compressed joint post-state at every leaf, including private memory. The isometry preserves trace,
and `reducedPost_compressedRuntime_batch` identifies the states after discarding private memory.

The purified-to-sampled-function leg uses `trace_jointPost_purifiedRuntime_batch`, a uniform sum
over the fixed functions. It follows the sequential purified row decomposition through exact
stateful sequentialization. Individual `evalRow H` maps need not preserve trace, so this leg
requires the row sum rather than the trace-preserving simulation theorem.

`outcomeLaw_compressedRuntime_batch` identifies the output law with `qromBatchEvalDist`, and
`outcomeLawWith_compressedRuntime_batch` identifies every classical observation `f leaf` with
its parallel QROM law. The results cover arbitrary adaptive local signatures and interpretations,
outcome-dependent final registers, and mixed or subnormalized input states, for finite `X` and
finite abelian `Y`. The compressed observation reads the leaf only. A function-dependent
observation `f H leaf` needs an explicit joint-oracle read, beyond this theorem.

## Reprogramming a parallel round

Suppose `H` and `H'` agree outside `S`. `parallelInputProjector k S` projects onto the basis
tuples with at least one input in `S`. Repeated inputs belong to this union once.
`parallelOracleUnitary_sub_eq_mul_projector` says the unitary difference is supported on the
union, and `re_trace_parallel_disagreement_le` bounds its squared Kraus weight by four times
the union's input weight. Both statements allow width zero; the latter retains an arbitrary
spectator register and a positive semidefinite input operator.

`rpow_inv_two_parallel_reprogramming_le` compares square roots of acceptance weights after a
common CP, trace-nonincreasing finishing map `Φ`. The oracle changes; the input operator and
`Φ` are shared. After fixing hidden classical challenge data, `Φ` may include subsequent
oracle-dependent computation and verification using those same data. This keeps their
correlation with the final event.

An expected union-weight estimate needs explicit sampling hypotheses.
`sum_mul_re_trace_conj_parallelInputProjector_frame_le` takes a finite challenge family,
nonnegative weights `w ω`, sets `S ω` and the incidence assumption

$$\forall x,\quad \sum_\omega w_\omega\,\mathbf{1}_{x\in S_\omega}\leq\delta.$$

For one common positive semidefinite input `ρ`, independent of `ω`, it bounds the weighted
union mass by `k * δ * trace ρ`. The weights need not sum to one. For example, an incidence
bound `δ = s / N` gives `k * s / N` times the trace. A size bound on each set alone does not
establish the required incidence or independence.

## When the reference run rejects

Suppose an adaptive program observes a classical history and an event has probability
zero in the reference run. At each selected query rank $j$, bound the squared disagreement
of the two runtimes' Kraus operators on the reference inputs by $w_j$.
Include the weights of all branches that reach rank $j$. Put $c=(\sum_j\sqrt{w_j})^2$.

For a normalized input and lossless runs, `Quantum.QuantumRuntime.historyEventMass_le_of_reject`
in [HistoryChord.lean](../../../VCVio/Quantum/Comp/HistoryChord.lean) gives

$$p \le 1-(1-\min(1,c/2))^2.$$

At $c=1$ this gives $p\le 3/4$. At $c\ge 2$ the bound is one. To see where the gain
comes from, `historyLeafChord` charges a single family of errors for both directions
of the comparison. Grouping leaves by the event and its complement gives
$(1-\sqrt{1-p})^2 + p \le c$. Charging the two outcomes separately would lose this step.

The explicit `historyLeafError` depends on the controlled history run. It is independent
of the terminal contraction and the choice of selected ports. Use `historyLeafError_contraction`
for both directions at a leaf and `rpow_inv_two_tsum_historyLeafError_le` for the total.

### When a run loses trace

Use `blockChord_subprob_le` to keep the observed losing mass instead of inferring it
from the winning mass. Suppose the reference rejects and has surviving trace at least
$1-ℓ$, and the initial trace is at most one. Write $F(t)=1-(1-\min(1,t/2))^2$ for $t≥0$.
Then `historyEventMass_le_of_reject_of_loss` gives

$$p ≤ \min(c, ℓ + F(\max(0,c-ℓ))).$$

At $c=1$ this gives $3/4$ for zero loss and $55/64$ with a loss budget of $1/4$.
A reference that loses all its mass can have squared cost one against a certain win.
This is why an estimate on the surviving mass matters. The proof uses the original
Kraus operators and allows the compared run to lose trace too.

### When the reference can also win

Use `Quantum.QuantumRuntime.historyEventMass_affine_le` for an event with
reference mass $p$ and actual mass $r$. Let $m$ be the input trace and $b$
bound the trace lost by the reference. Let $c$ bound the square of the sum
of the reference rank charges' square roots. For $t\ge 1$ and $w>0$ the result is

$$
(t-w^{-1})r \le c+(w-t^{-1})p+(1-t^{-1})b+(t+t^{-1}-2)m.
$$

Choose $t>w^{-1}$ before dividing by the coefficient of $r$.
At $t=w=2$, for example, $3r\le 2c+3p+b+m$.
The reference need only retain $m-b$ mass. The actual run can lose trace too.

`Quantum.affine_chord_le_of_mass` gives the scalar argument.
`Quantum.sum_affine_chord_le` sums it for a finite family of branches
using common weights. Use unnormalized masses throughout. The constant
term then depends on the sum of the input traces, including zero traces.
Apply this only after establishing the branch hypotheses. A coherent choice
of branches needs its own argument relating the joint state to those masses.

## Adaptive hybrids and marked search

`rpow_inv_two_evalDistMap_parallel_le_support` compares an event under `H` and `H'` by the
square-root hybrid argument. Its query-union weights come from the reference execution under
`H'`. The local interpretation, adaptive program, initial substate and final observation are
the same on both sides. Arbitrary measurements and trace loss are allowed.
The search proofs use `Comp/ChargeWeight.lean` for total point weights and the analytic
cutoff and square-root aggregation helpers in `Foundations/Hybrid.lean`. The latter imports
only QuantumFoundations and is staged for that dependency. The point-weight cutoff counts all
ports together, avoiding a sum of separate per-port maxima.

`Comp/ChargeWeight.lean` bounds query weights under the port-charge budget
`IsQueryChargeBound` of `Comp/TotalQueryBound.lean`. If a query weight is at most its port
charge times its input trace, `totalWeight_le_of_isQueryChargeBound` bounds all query weights
together by the pathwise budget times the initial trace. Local steps cost zero. Zero-charge calls are allowed, and calls with
no possible answer still spend their charge before aborting. Charging each port one recovers
the total call budget; charging batch widths recovers `IsPointBound` and
`totalWeight_le_of_isPointBound`. The proof follows residual budgets through adaptive branches,
including trace loss, without adding per-port maxima.

For search, sample one uniform `y : X` and answer every slot and round with
`markedFunction y : X → ZMod 2`, which is one at `y` and zero elsewhere. Fix the interpretation
`I`, program `x`, initial substate `ρ` and leaf-to-input guessing rule independently of `y`.
`markedSearchAdvantage` measures the unconditional probability that the guess equals the same
mark used by the oracle. For a finite nonempty domain of cardinality `N`,
`markedSearchAdvantage_le_of_isPointBound` states

$$\Pr[\mathrm{guess}=y]\ \leq\ \min\!\left(1,\frac{(1+2\sqrt{qQ})^2}{N}\right)$$

under `x.IsTotalQueryBound q` and `x.IsPointBound Q`. Widths may depend on earlier outcomes;
`Q` bounds their sum on every branch, including outcomes of weight zero. No width cap is needed.
For example, adaptive two-round profiles `(0, 2)` and `(1, 1)` both have `q = Q = 2`.
The width-cap theorem `markedSearchAdvantage_le` follows by taking `Q = k * q`, recovering
`min 1 ((1 + 2 * q * sqrt k)^2 / N)`. The result allows entangled
query slots, duplicate inputs, mixed states, subnormalized states and width-zero calls. At
`q = 0` or `Q = 0`, the guessing term gives `1 / N`. Failure and postselection retain their
missing mass; the success probability is never renormalized on survival.
The proof sums singleton union weights over all marks in the mark-independent zero-oracle
reference execution before aggregating the square-root errors.

For width-one rounds (`Q = q`) the bound is `(2q + 1)^2 / N`. Zalka's exact optimum for
`q` sequential queries is `sin²((2q + 1)θ)` with `sin θ = 1 / sqrt N`, and
`sin((2q + 1)θ) ≤ (2q + 1) sin θ`, so the bound lies above it with the same leading constant.
For example, one query on 16 inputs succeeds with probability about `0.473`, against the bound
`9 / 16`; on 4 inputs one Grover query succeeds with probability one, which the `min 1` admits.

This is the unique-mark oracle experiment. Exact sums of square roots for deterministic width
profiles and changing-property compressed-oracle bounds remain separate work.

## Fixed-target preimage search

`preimageSearchAdvantage target I x ρ guess` samples one uniform function `H : X → Y`
and checks whether `H (guess leaf) = target` after the program finishes. The same `H` answers
every slot and round and supplies this final check. The target, program, local operations,
initial substate and guessing rule are fixed before `H` is sampled. They may depend on the
fixed target. The experiment neither samples the target as `H(x*)` nor conditions it to have
any preimage; those are different games.

`preimageSearchAdvantage_le_of_isPointBound` proves

$$p\ \leq\ \min\!\left(1,\frac{(1+2\sqrt{qQ})^2}{|Y|}\right)$$

under `x.IsTotalQueryBound q` and `x.IsPointBound Q`. The width-cap corollary,
`preimageSearchAdvantage_le`, gives `min 1 ((1 + 2q * sqrt k)^2 / |Y|)`.
The denominator is the response-space size, whereas unique-mark search uses the input-space
size. Both results permit adaptive widths, repeated inputs, mixed or subnormalized states
and empty rounds. Missing mass counts as failure.

The reference execution must be independent of the sampled preimage set. To ensure this,
`ToMathlib/MeasureTheory/Measure/UniformTable/Target.lean` decomposes a uniform function into
an independent avoiding table and a label table. The avoiding table contains no target values;
the patched function returns the target exactly at target-labelled inputs. A permutation of
the complete tables proves the joint law, including the target preimage set. Each input is
labelled with probability `1 / |Y|`. A uniformly random unrestricted reference would introduce
extra target values and would not give this decomposition. Singleton response spaces use the
trivial probability cap, without sampling an empty target complement.

`Oracle/ParallelFinding.lean` supplies the common argument for both search games.
`sum_mul_evalDistMap_mem_parallel_le_of_isPointBound` bounds a weighted family of hidden-set
finding experiments from a fixed reference oracle and a pointwise incidence bound `δ`.
Each challenge's oracle agrees with the reference outside that challenge's set. The weights
need not normalize: the conclusion is a weighted sum at most
`δ * (1 + 2 * sqrt (q * Q))^2`. The reference runtime, input state, program and guess are held
fixed across the sampled sets; each final event retains its own set. Marked search uses
singleton sets, unit weights and `δ = 1`, then divides the resulting sum by `|X|` for the
uniform hidden mark. Preimage search uses normalized target-label weights and `δ = 1 / |Y|`.

The exact zero-point law, `preimageSearchAdvantage_eq_of_isPointBound_zero`, gives the successful
execution mass at any reference function divided by `|Y|`, even with empty rounds and without
a round bound. For lossless local execution,
`preimageSearchAdvantage_eq_of_isPointBound_zero_of_lossless` gives initial trace divided by
`|Y|`. In particular, a lossless normalized no-query guess succeeds with probability `1 / |Y|`.

## Inverting the image of a secret input

`plantedPreimageAdvantage` samples a uniform secret input `s` and a uniform function `H`,
then publishes `H(s)`. A `PlantedPreimageAdversary` selects its local operations, program,
initial substate and guessing rule from that public target. The whole family is fixed before
sampling. It succeeds when its returned input is any preimage under the same `H`; recovering
`s` itself is unnecessary. Honest target generation is outside the adversary's query budget.

Writing `M = |X|` and `N = |Y|`, the marginal preimage density is

\[
 \rho = \frac1M + \left(1-\frac1M\right)\frac1N.
\]

`plantedPreimageAdvantage_le_of_isPointBound` proves
`min 1 (ρ * (1 + 2 * sqrt (q * Q))^2)` when every target-selected program has at most `q`
rounds and `Q` points. The width form, `plantedPreimageAdvantage_le`, replaces the multiplier
by `(1 + 2q * sqrt k)^2`. Input and output spaces are nonempty; singleton spaces and lost
execution mass are included.

With at least two possible responses, sample a uniform target, then choose a reference
table uniformly among tables that avoid the target. Plant the target at `s` and at each
other input whose independent uniform label matches the target. This gives the same joint
law of the table, target and secret as the original experiment. Given the target and
reference table, the reference execution is independent of the set of changed inputs.
The actual execution and verifier both use the planted table.

For a singleton response space every input is a preimage, so `ρ = 1`. The bound follows
directly from the fact that success has probability at most one. Missing execution mass
still counts as failure. The bound covers inversion alone. Applying it to a signature
scheme would require a separate security reduction.

## Security bits with depth and width

`ParallelQROMBits advantage IsBound λ` requires, for every `D` and `P`, every adversary
admitted by the named game's resource model to satisfy

\[
 \operatorname{advantage}(\mathcal A)
 \le \frac{(1+2D\sqrt P)^2}{2^\lambda}.
\]

Here `D` is adaptive oracle depth and `P` is maximum width. The predicate is relative to the
declared adversary model. The concrete inversion corollaries use the actual syntactic round
and width bounds; they prove this security target from the game semantics.
It supplies neither a gate-cost estimate nor security against oracle-dependent advice.

`parallelQROMBits_preimageSearch` certifies `log₂ |Y|` bits for a fixed target.
`parallelQROMBits_plantedPreimage` certifies `log₂(1/ρ)` for secret-input inversion.
For a natural number `b`, `parallelQROMBits_plantedPreimage_of_le_card` certifies `b` bits
whenever `M` and `N` are each at least `2^(b+1)`. The sizes can differ. In particular, two
spaces of size `2^128` give 127 whole bits, and two of size `2^129` give 128. The extra
planted preimage explains the difference from fixed-target inversion.
The literature reference states the
[normalization and planted coupling](../reference/literature.md#search-calibrated-security-bits).

## Checks

**They agree with each other.** Wherever the library offers two descriptions of the same thing, a
theorem says they agree:

| Two descriptions | Agreement |
|---|---|
| the QROM on classical algorithms and the classical random oracle | `qromEvalDist₂_toQuantum_eq_randomOracle` |
| classical private coins and ordinary queries under one lazy random oracle | `qromEvalDist₂_toQuantumRandomized_eq_randomOracle` |
| ordered calls on disjoint slots and the simultaneous additive oracle | `batch_oracleQuery` |
| the parallel oracle matrix and an ordinary oracle on product registers | `parallelOracleUnitary_eq_oracleUnitary_submatrix` |
| parallel and sequential QROM programs, including observations of the sampled function | `qromEvalDistMap_sequentialize` |
| randomized classical rounds and the lazy cached random oracle | `sampledEvalDist₂_toQuantumBatch_eq_randomOracle` |
| quantum sequentialization of the classical embedding and classical unbatching | `qromEvalDistMap_sequentialize_toQuantumBatch_eq_unbatch` |
| compressed parallel execution and the parallel QROM output law | `outcomeLaw_compressedRuntime_batch` |

**They compute the right numbers.** The tests work small examples to exact values: Deutsch's
algorithm. `VCVioTest/Quantum/Parallel.lean` checks cyclic ranges of orders three and five,
repeated inputs, zero-width calls, coherent two-slot inputs, and noncommuting shared-memory steps.
`VCVioTest/Quantum/ParallelBridges.lean` checks joint compression and leaf observations on
subnormalized mixed inputs, adaptive widths and private coins, ordered repeated inputs, cross-round
cache correlation, empty-round accounting and the semantic classical-unbatch endpoint.

`VCVioTest/Quantum/ParallelSearch.lean` checks union mass and coherence with repeated inputs,
nonbinary spectator and common-finisher comparisons, weighted incidence, exact no-query and
width-zero guessing, and full-domain two-slot search. Its adaptive, potentially lossy example
uses a rank-two subnormalized input and the unsaturated bound `9 / 16`.
Two-round adaptive profiles `(0, 2)` and `(1, 1)` give the round/point bound `25 / 64`,
and their total weighted mass is at most one from a half-trace input.
`VCVioTest/Quantum/ChargeWeight.lean` checks prefix charges and exact pre-answer query weight
for a call with no possible answer, including zero-charge calls at budget zero.

`VCVioTest/Quantum/ParallelPreimage.lean` checks fixed-target guessing, singleton responses,
empty domains, unnormalized input mass, adaptive total-point budgets and the avoiding-table
coupling.

`VCVioTest/Quantum/ParallelPlantedPreimage.lean` counts the real secret-input game on a
two-element domain and a cyclic range of order three, obtaining `2 / 3` without queries.
It distinguishes any-preimage recovery from secret recovery and checks target-dependent
programs, singleton spaces and missing mass. `VCVioTest/Quantum/ParallelSecurity.lean` checks
fractional-bit calibration and refutes a one-bit claim for a singleton-range game whose
zero-query success is one.

## Coherent batches with shared hidden data

Use `Quantum.AllowedTable.Parallel.lanes_trace_le_of_localRead` from
[BatchOverride.lean](../../../VCVio/Quantum/Oracle/Compressed/BatchOverride.lean)
for a batch that reads through an allowed-answer embedding. The allowed sets
must be nonempty. Account for the hidden override probability and the lost
overlap on every lane, using the same uniform hidden register for all lanes.
A uniform upper bound $a$ on the lane costs gives squared disagreement at most
$k a$ times the input trace for $k$ lanes. The proof uses the footprint of
distinct addresses. The final lane sum can overcount repeated addresses.
Constant lanes contribute no overlap loss. The caller still has to prove the
assumptions on the input state and the read operation.

### Exact forbidden mass and the best linear coefficient

For a cell $c$ with allowed set $A_c$ in the answer alphabet $Y$, write
$r_c=\sqrt{|A_c|/|Y|}$. The overlap loss is $p_c=1-r_c$.
The forbidden fraction is $f_c=1-r_c^2=2p_c-p_c^2$.
In particular these two quantities have different coefficients.

For a fixed input let $S$ be the set of distinct cells read and
$r=\prod_{c\in S}r_c$. The quantity `forbiddenMass A S` is $1-r^2$.
It is the probability that a uniform table has at least one forbidden
answer in the footprint. Repeated addresses contribute only once.

The operator $K$ that projects at the touched cells commutes with the read.
So does $tK$ for any scalar $t$. For $t\ge0$, `scaled_gram_le` bounds the
squared error of approximating the embedding by $tK$ by $1-2tr+t^2$ on
the allowed subspace. Choosing $t=r$ minimizes the quadratic.
The two terms in the commutator give a factor of four after squaring.
Thus `batch_sq_le_forbidden` charges $4(1-r^2)$ at this input.
`override_trace_le_forbidden` also includes the hidden-hit charge.

For an address tuple whose hidden exceptions have probability at most
$\delta$, `override_trace_le_joint` charges
$4[\delta+(1-\delta)(1-r^2)]$. A hidden hit already costs the maximal
squared distance of four. Only the remaining weight pays the table loss.

For distinct user tags and per-lane bounds $0\le\delta\le1$ and $f$,
[`batchPrice_of_tags_joint`](../../../VCVio/Quantum/Oracle/Compressed/BatchPrice.lean)
gives the uniform price per lane

$$a=4[\delta+(1-\delta)f].$$

The proof takes a union bound over hits in a batch and counts each distinct
table cell once before bounding its contribution by the sum over lanes.
It allows repeated addresses, correlated hits, constant lanes and empty
batches. At most $n$ matching owners per lane give the same expression
with $n\delta$ in place of $\delta$ when $n\delta\le1$, by
`owners_trace_le_of_multiplicity_joint`. The additive bounds
`batchPrice_of_tags_forbidden` and `batchPrice_of_multiplicity_forbidden`
also apply without this upper limit on the hit bound.
If the hypothesis bounds overlap loss by $p\le1$, use `laneForbidden_le`
with $f=2p-p^2$.

[OverlapSharpness.lean](../../../VCVio/Quantum/Oracle/Compressed/OverlapSharpness.lean)
proves `jointPrice_iff`. One bit query flips when the hidden test succeeds
or when the table answer is forbidden. On an allowed uniform table with
a minus-state response, a hit contributes four per unit trace and a miss
contributes $4f$. Thus $a$ is attained for any finite nonempty hidden
alphabet and nonempty allowed set, at the corresponding exact fractions.
For $\delta=f=1/2$, the minimum price is three. The additive estimate gives four.

When $\delta=0$, `price_iff` gives exactly $4f$. For $p>0$, dividing by $p$
gives $8-4p$. Removing one answer from a growing alphabet makes this ratio
approach eight. The theorem `linear_coefficient_ge_eight` proves that every
uniform linear coefficient is at least eight.
[TaggedSharpness.lean](../../../VCVio/Quantum/Oracle/Compressed/TaggedSharpness.lean)
proves `batchPrice_iff` for the pure hidden-hit case with any nonempty
finite number of users. These examples settle the uniform local price.
The search examples below examine how the price accumulates over rounds.
Local optimality alone gives no lower bound on the final success probability.

## Coherent queries across users

[TaggedBatch.lean](../../../VCVio/Quantum/Oracle/Compressed/TaggedBatch.lean)
accounts for a whole batch on a single positive input state $\rho$.
For an input tuple $x$ and lane $i$, supply the finite set $S(x,i)$ of
users whose hidden exceptions can affect this answer. A tuple may address
different users or repeat the same address. On input $x$, write $m_x$
for `inputTrace ρ x`. The trace-weighted lane count for user $u$ is

$$M_u=\sum_x m_x \sum_{i<k} [u\in S(x,i)].$$

The theorem `owners_trace_le` bounds the squared comparison error by

$$4\sum_u M_u\delta_u + 8\sum_x m_x\sum_{i<k}\ell(x,i),$$

where $\delta_u$ bounds the hidden exception rate of a matching lane
and $\ell$ is `laneLoss`. The hidden register must start uniform and
independent of the input. Events for different users can be correlated
within that register. The decomposition uses a bound on the coherent
operator before grouping its costs. It never measures the address tuple.

For at most $d$ matching users per lane, `sum_ownerMass_le` gives
$\sum_u M_u \le kd\,\mathrm{tr}(\rho)$. With distinct public tags and
a uniform tuple of hidden values, `tagged_trace_le` derives the rate from
a test of one user's coordinate. If every such rate is at most $\delta$
and every lane loses at most $p$ in overlap, the bound is
$k(4\delta+8p)\,\mathrm{tr}(\rho)$. An unmatched lane must agree with the
reference on every hidden value and may still pay its table overlap loss.

This is a single-batch comparison. An adaptive application must justify
the hidden-register hypothesis at each use, supply the local read and
agreement proofs, and account for any collisions in the public tags.

### Sharp work and depth for tagged batches

[TaggedDepth.lean](../../../VCVio/Quantum/Oracle/Compressed/TaggedDepth.lean)
and [TaggedSearch.lean](../../../VCVio/Quantum/Oracle/Compressed/TaggedSearch.lean)
give a finite family of single-tag queries. Write $N=n+2$ for the number of
addresses and $k>0$ for the width. One uniform hidden pair selects an address
and a lane. A call adds a bit to that lane exactly at the selected address.
All $D$ calls use the same hidden register. The table has no ordinary cells.

The address starts uniform and the response bits start in minus states.
The addition flips the sign at the marked address. After each call the
program reflects the address about the uniform state. The final accepting
projector is the complement of the uniform-address projector. It acts on
the public register alone. The all-zero reference rejects with certainty.

With $\theta=\arcsin(1/\sqrt N)$ and $Q=kD$, Lean proves

$$a=\frac{4}{Nk},\qquad
  P=\sin^2(2D\theta)\le DQ a.$$

* `TaggedDepth.price_iff` proves the optimal local per-lane price $a$
  for this query family at every $N$ and $k$.
* `experiment_success` and `experiment_reject` evaluate the matrix circuit.
  The whole register evolves coherently. Resolving the final norm by hidden
  blocks gives the same answer for every possible hidden pair.
* `experiment_le` gives the finite upper bound. `experiment_le_iff` says
  that for fixed $D,k$ a bound $P\le K a$ holds for all sufficiently large
  $N$ exactly when $K\ge DQ$. Thus no smaller uniform multiplier works.
  For example, width four and depth three require a multiplier of 36.

The proof uses the [reflection calculation](../../../VCVio/Quantum/Oracle/ReflectionDepth.lean)
in a two-dimensional invariant plane. This establishes sharpness of the
linear-in-price bound at full width, over growing finite address sets.
The circuit is expressed in VCVio's matrix semantics for table queries.

### Irregular width schedules

For a finite list of nonnegative widths $k_i$, write $B=\sum_i\sqrt{k_i}$.
[ScheduleSearch.eventually_accept_run_le_iff](../../../VCVio/Quantum/Oracle/Compressed/ScheduleSharpness.lean)
(in namespace `Quantum.ScheduleSearch`) proves that $B^2$ is the smallest
uniform multiplier of the lane price in this family. It suffices to require
the bound for all sufficiently large finite address spaces.
The coefficient is at most depth times work by `roots_sq_le`.
For widths $1,4,9$ the multiplier falls from $42$ to $36$.

For $N>1$ larger than every width, keep one hidden label $g$ throughout.
The public register is indexed by permutations of the $N$ labels. At width
$k$, lane $j$ reports whether $g$ is at position $j$. The price is $4/N$
per lane. With minus-state responses the batch negates the amplitudes of
permutations placing $g$ in the first $k$ positions. See
[`batchPrice_answers` and `tableOracle_signed`](../../../VCVio/Quantum/Oracle/Compressed/ScheduleSearch.lean).

The marked directions depend on width. For every possible label, take the
difference between its centered unit directions at two widths. Reflecting
through the orthogonal complement of their span maps all these directions
simultaneously and fixes the uniform vector. This
[alignment](../../../VCVio/Quantum/Oracle/Compressed/ScheduleAlignment.lean)
depends only on public parameters. A round changes basis before its batch
and returns to a common plane with reversed orthogonal direction afterward.
Zero width acts as the identity.

The real amplitude calculation uses unit mean square. The uniform reference
rejects. For each fixed hidden label, the test outside the uniform subspace
has probability
$$
\sin^2\left(2\sum_i\arcsin\sqrt{k_i/N}\right)
\leq (4/N)B^2.
$$
Dividing by $4/N$ and taking $N$ to infinity gives $B^2$.
The witness uses a factorial-size public register and unrestricted local
computation. It is a phase circuit with a proved table-addition identity.
A compiled adaptive program, optimality at fixed positive price, and tightness
for any particular signature scheme are separate questions.

## Multiple comparisons

[BinaryCurve.lean](../../../VCVio/Quantum/Foundations/BinaryCurve.lean)
works with rational costs. For a chain of $2^k$ comparisons ending in rejection,
prove a common squared chord bound for each adjacent pair. Then apply
`Quantum.BinaryCurve.curvature_le`. With nonnegative weights of positive total
mass, `curved_jensen` bounds the average certificate by the certificate at the
average cost. The total path length alone does not prove the per-block estimates.
At total length one, a single block gives $3/4$. Two blocks of length $1/2$
each give $735/1024$.
