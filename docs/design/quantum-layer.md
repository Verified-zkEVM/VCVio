# Quantum layer: design and open obligations

This page records why VCVio's quantum layer has the shape it has and what remains to be proved or
built. For an explanation of the layer itself, read [`docs/quantum/`](../quantum/README.md)
first. The original plan is in #706. Open work is tracked in #964 (execution model), #965
(reductions and cost) and #966 (remaining quantum random-oracle results).

## Status

The Mathlib-only base (completely positive maps, subinstruments, Choi–Kraus and Stinespring forms,
observation, pure states and oracle unitaries) lives in
[QuantumFoundations](https://github.com/lean-crypto-foundations/QuantumFoundations), shared with
CatCrypt, and VCVio imports it since #921. The rest of the layer is in `VCVio/Quantum/`.
VCVio's imports select the completely positive subinstrument modules. The pinned dependency
also has a different `Quantum.QComp` in `QuantumFoundations.Instrument`; importing that module
or its umbrella together with VCVio's `Quantum.Comp.Basic` causes a declaration-name collision.
The stack does not import it. Resolving that upstream naming and instrument API is separate
from the parallel-query results.

Merged:

| PR | Content |
|---|---|
| #850 | Quantum operations, subinstruments, dependent subinstruments, outcome measures, partial trace |
| #851 | The classical instability calculus on query caches |
| #852 | State vectors, operator norms and the bridge to density matrices; the hybrid bound |
| #853 | Quantum programs, runtimes, the QROM, classical algorithms in the QROM, combs |
| #854 | Choi matrices, Kraus operators and Stinespring form |
| #855 | The compressed random oracle as a quantum runtime |
| #856 | How much one compressed-oracle query can disturb a database property |
| #857 | Query mass and the hybrid argument for general quantum programs |
| #858 | Vector commitments, multi-extractors and salted Merkle trees |
| #859 | The optimal constant 24 for compressed-oracle commutator bounds, including checked reads |
| #860 | Emulated quantum oracles, classical reads and total call budgets |
| #861, #862, #864, #871, #873–#875, #877 | Multi-extractable vector commitments against quantum adversaries |
| #878 | The tutorial, guide and reference in [`docs/quantum/`](../quantum/README.md) |
| #882 | Subsystems and lifting programs along them |
| #903, #916, #917 | Sequencing, budgets and execution through PolyFun's indexed bind and fold |
| #904 | Existing Mathlib and VCVio lemmas in place of local copies |
| #921 | The Mathlib-only base taken from QuantumFoundations |

## Decisions

**Programs and runtimes are the definition.** A quantum oracle algorithm is a program
(`QuantumComp`) run against a runtime (`QuantumRuntime`). Fixed-slot forms, such as the comb
$U_q O \cdots O U_0$, are derived: they embed as programs (`QuantumComb.run_toComp`), and theorems
about them apply to the programs they embed as. Taking a normal form as the definition would make
adaptive measurement, outcome-dependent registers, several oracles and stateful oracle
implementations into encodings that each theorem has to undo.

**Failure is missing trace.** Subinstruments are trace nonincreasing, so failure needs no outcome
and composes as `OracleComp`'s missing probability mass does. Lossless subinstruments are a
predicate, not a separate type.

**Post-states are unnormalized.** The state after an outcome carries the outcome's probability as
its trace. Zero-probability outcomes need no case split, and the chain rule
(`outcomeMeasure_bind`) has no division.

**Outputs may depend on the outcome.** `DSubInstrument A ι B` has output system `B i` on outcome
`i`, which is how programs allocate and discard registers. `SubInstrument A B α` is the constant
case, defined as an abbreviation of `DSubInstrument A α (fun _ ↦ B)` in the way Mathlib's `FunLike`
specializes `DFunLike`, so every dependent definition and theorem applies to it directly. Only what
needs one output system lives on `SubInstrument`: the total map, `ofMap`, and the monad on
`SubInstrument M M` (`DSubInstrument` is an indexed monad, since `ret` changes the input system).

**Outcomes may be infinite.** Outcome types are arbitrary, and only countably many branches of
an instrument are nonzero. This is needed before loops can be defined as limits of finite
unrollings, and costs nothing in the finite case.

**Registers are finite and live in `Type`.** `QReg` bundles a finite type in `Type`. Every finite
type is equivalent to some `Fin n`, so nothing is lost, and register-indexed families stay in
`Type 1`. Outcome and result types may live in any universe.

**One semantic primitive per call.** A port call acts on (port input $\times$ untouched rest) and
the runtime's private register, through basis equivalences supplied by the program. The program
cannot read the private register except through calls.

## Coverage and remaining obligations

### 1. Putting programs in comb form

`run_toComp` proves that every comb is a program. The converse, that a program has an equivalent
comb, is not proved, and the following shows it needs hypotheses.

**Candidate statement.** Suppose the runtime has a single port, that its classical result is trivial
(`Result = Unit`), and that it has an *idle input*: a state on which a call changes nothing, the
private register included. Then every lossless program making at most $q$ calls on every path should
have a $q$-slot comb with the same joint distribution of output and private register. The comb would
pad short paths with idle calls and carry the classical history of the program in a register.

**Each hypothesis is needed.**

* *Trivial results.* A comb discards the classical result of each call (`combQuery`). Against a
  port that measures a private uniform bit and returns it, a one-call program outputs a bit
  correlated with the private register, and no comb does.
* *Losslessness.* The steps of a comb are lossless. Take a private bit $d$ that starts uniform,
  and a port that, on control $1$, adds $d$ to a target bit and, on control $0$, does nothing; no
  call changes $d$. Every operation of a comb against this runtime is lossless and preserves $d$,
  so the marginal of $d$ stays uniform. A program that copies $d$ with one call and fails when the
  copy is $1$ leaves weight only on $d = 0$. (The invariant belongs to this runtime: a port that
  resets $d$ to $0$ on control $1$ lets a lossless comb make $d$ deterministic.)
* *An idle input.* Against a runtime that counts its calls, a program whose paths make different
  numbers of calls leaves the counter in a mixture that a comb, which always makes $q$ calls,
  does not produce. The test `coinCounterDist_eq` computes the program side; the statement over all
  combs is not formalized.
* *One port.* With several ports, a comb fixes the order of its calls in advance.

**The history register.** The literal construction stores the outcomes so far in a classical
register $H$. Outcome types may be infinite, and later registers may depend on earlier outcomes with
no uniform bound on their dimension, so $H$ need not be a finite register. A converse therefore
needs one of: finitely many outcomes on every path; a uniform bound on the registers reached; or a
compression argument showing that a finite register suffices for the joint distribution. Which of
these to adopt should follow the first application that needs the converse.

### 2. Coherent choice of port

The port of a call is chosen by a classical outcome. A circuit that queries "oracle $b$" for $b$
in superposition is not expressible directly. Two routes: a port whose input register includes the
selector, implemented by a runtime that dispatches coherently; or an isometric program layer with
controlled calls. The first needs no change to the program syntax; the second is more faithful to
circuit diagrams.

### 3. Loops

Programs are well-founded trees: every path is finite, although with infinite branching path
lengths need not have a common bound (sample $n$, then make $n$ steps). What is missing is
executions that may not terminate, such as "repeat until success", whose infinite path has
probability zero. The plan is a coinductive program type whose semantics is the supremum of finite
unrollings; subinstruments with countably many outcomes already provide the limits. Expected cost
needs separate treatment.

### 4. Classical algorithms with private randomness

`OracleComp.toQuantumAt` with `QComp.coinImpl` runs a classical sampler `oa : ProbComp α`
inside any quantum runtime. `branch_run₂_toQuantumAt_coinImpl` proves that its branch at `a` is
exactly `Pr{let x ← oa}[x = a]` (converted to a complex scalar) times the identity on both the
held register and the runtime's private register. `outcomeMeasure_run₂_toQuantumAt_coinImpl`
identifies the full outcome measure with `𝒟[oa]` scaled by the trace of the joint input substate,
including correlated inputs. Its `…_apply_singleton` corollary gives each `a` its classical
probability times that trace.

`OracleComp.toQuantumBatch` embeds algorithms over `unifSpec + (X →ₒ Y).batch`: private uniform
samples become local coins, and each list round becomes one parallel basis call. Its fixed-function
run and its law averaged over one random function agree with the corresponding classical
execution, including the lazy cached random oracle. The source and result types lie in `Type`.
`OracleComp.toQuantumRandomized` embeds the single-port source
`OracleComp (unifSpec + (X →ₒ Y)) α` with ordinary basis calls and local coins.
`qromEvalDist₂_toQuantumRandomized_eq_randomOracle` proves agreement with the lazy random oracle.
Its query-bound transfer counts only function queries, leaving private samples uncharged.
Both the single-port and batch APIs therefore cover classical algorithms with private uniform
randomness. Their result-universe restriction is the separate obligation below.

### 5. Result universes of the classical embedding

`OracleComp.toQuantum` takes `α : Type`, while combs and programs take results in any universe.
Generalizing it needs universe generalizations in the classical layer first: `simulateQ`,
`evalWithAnswerFn`, `IsTotalQueryBound` and `randomOracle`.

### 6. One Stinespring operator for an instrument

`exists_kraus_branch` gives Kraus operators for each branch separately. For finitely many outcomes
these assemble into one isometry into (output $\times$ outcome $\times$ environment). For infinitely
many outcomes the outcome register is infinite-dimensional, so a single Stinespring operator is
outside the finite-dimensional setting; branchwise operators are what the current applications
need.

### 7. Kraus operators of whole programs

`branch_bind_eq_sum_conj_mul` gives the Kraus operators of a bind of two stages with finitely many
intermediate outcomes, as products along paths. Extending this to whole programs, by induction on
the tree and with countable sums of paths, gives every run a path expansion, which vector-level
arguments such as the hybrid bound need.

### 8. Signature morphisms and compilation

A map from one local signature to programs over another (compiling gates to a gate set, or one
oracle signature to another) should act on programs by substitution, with a theorem that execution
commutes with it. This is the quantum analogue of `simulateQ`, and makes cost bounds relative to a
gate set.

### 9. Cost

`IsCostBound` counts invocations of named local operations. Classical computation between steps
and the basis equivalences supplied to calls are not charged, and those equivalences are arbitrary
basis permutations. So a cost bound is a bound on named gate invocations, not a circuit-size or
polynomial-time certificate. A gate-level account needs item 8 and a charge for the equivalences.

### 10. The compressed oracle

Zhandry's compressed oracle is a runtime with the same law as the QROM for every program (#855),
and the Chiesa–Manohar–Spooner bound and its successors are proved on top of it (#856, #859, #862,
#864, #873–#875, #877). The general final-measurement lemma and compressed-oracle output bounds for collision
and zero-preimage events remain open (#966).

### 11. Parallel oracle rounds

`Foundations/Parallel.lean` holds coordinate subsystems and ordered subinstrument batching facts.
It imports only QuantumFoundations and Mathlib and is staged for upstreaming to QuantumFoundations.
`Comp/Parallel.lean` constructs runtime batches with a shared private register. Its current API
requires equal `In` and `Out` and `Result = Unit`; classical-result checked/read ports of vector
commitments are outside this scope. General stateful batches carry no implicit commutation assumption.

Each batch uses one base port. A mixed-oracle round requires a single port encoding all of
its oracle inputs, for example on a sum domain; the generic batch API does not mix base ports.

`Oracle/Parallel.lean` specializes `uBatchSpec` to base port `Unit`, so a classical port is
`((), k)` with width in its second component. It proves that ordered additive calls agree with a
simultaneous query on all slots and defines the parallel QROM law by sampling one function for
the entire program. Repeated inputs and entangled query registers are allowed.
`parallelOracleRuntime H` is `(additiveOracleRuntime H).batch`, so the generic private-memory
simulation transport applies directly with the same signature. A trace-preserving simulation
that maps the initial private states gives output-law agreement for adaptive programs.

`Comp/RoundBound.lean` separates the number of rounds (`IsTotalQueryBound`), the per-batch width
cap (`IsWidthBound`) and the sum of widths on each path (`IsPointBound`). Rounds and points are
both the port-charge budget `IsQueryChargeBound` of `Comp/TotalQueryBound.lean`, charging every
port one or each batch port its width; the width cap is a maximum, not a sum. These bounds
constrain all branches, including zero-weight outcomes. A width-zero batch spends one round and
zero points; a round bound `r` and width cap `k` imply a point bound `k * r`.

`Comp/Sequentialize.lean` defines the named command substitution `sequentializeHandler I` and
the program translation `x.sequentialize I`. An arbitrary source local signature is interpreted
into `LocalSig.instruments`, which also supplies public register relabellings. For every stateful
base runtime `R`, `run_sequentialize` identifies its full run with `R.batch.run I x`, including
private memory and outcome-dependent final registers. The calls retain their order and one shared
private register. `IsQueryChargeBound.sequentialize` is the budget law: a batch budget charging
`(p, k)` the amount `c p * k` becomes the port-charge budget `c` of the translation.
`IsPointBound.sequentialize` (total query budget, `c = 1`) and
`IsQueryChargeBound.isQueryBoundAt_sequentialize` (one port, `c` an indicator) are its instances;
`IsTotalQueryBound.sequentialize` gives the `k * r` form. A zero-width translation makes
no oracle calls but can retain a public relabelling. These are oracle-query certificates;
local-operation and gate costs are not preserved by the statement.

The separate adapter `Oracle/Sequentialize.lean` proves `qromEvalDist_sequentialize` and
`qromEvalDistMap_sequentialize`. The latter preserves observations depending jointly on the sampled
function `H` and the returned leaf, retaining their correlation. `Oracle/Parallel.lean` remains
independent of the translation.

**Open translation.** An embedding from `qromSpec` into `qromBatchSpec` would use batches of
width one. It needs a comparison of the base and width-one query steps, a run equality, and
laws for the round, point and width bounds. Together these laws would let the parallel search
results specialize to sequential programs.

`Oracle/ClassicalParallel.lean` supplies the classical bridge. `OracleComp.toQuantumBatch` prepares
one slot per list position, makes one call, and measures the responses. Private uniform coins use
`QComp.coinImpl` without oracle calls. `run_toQuantumBatch` identifies the complete fixed-function
run, and `sampledEvalDist₂_toQuantumBatch_eq_randomOracle` identifies its averaged law with the
classical lazy oracle using one cache. Input order and duplicates are retained; an empty list
spends one round and zero points. `IsOnlineQueryBound.isTotalQueryBound_toQuantumBatch` and
`IsOnlineQueryBound.isPointBound_toQuantumBatch` transfer the classical round and point budgets;
`IsPointQueryBound.isPointBound_toQuantumBatch` transfers a point-only bound.
`qromEvalDistMap_sequentialize_toQuantumBatch_eq_unbatch` connects quantum sequentialization to
classical list-order unbatching through their observed laws. The program trees need not coincide:
their measurements occur at different stages.

`Oracle/Compressed/Parallel.lean` supplies the concrete compressed bridge. The compression
isometry intertwines purified and compressed batch steps and maps their complete joint
post-states, including private memory (`matrix_jointPost_compressedRuntime_batch`). Discarding
private memory gives equal reduced post-states and leaf weights. The purified-to-sampled-function
comparison uses the sequential row decomposition through exact sequentialization. The `evalRow H`
maps need not preserve trace, so that leg uses the sum over functions rather than trace-preserving
simulation transport. `outcomeLaw_compressedRuntime_batch` gives the parallel QROM output law,
and `outcomeLawWith_compressedRuntime_batch` gives every classical observation of the leaf.
These results allow arbitrary adaptive local signatures and interpretations, mixed or
subnormalized input states, finite domains and finite abelian response groups. A plain compressed
leaf observation does not read `H`; observations `f H leaf` require an explicit joint-oracle read.

The run equalities and point-budget certificates supply transport for sequential theorems
whose local signature includes arbitrary instruments. Local gate-cost restrictions require
an additional compilation argument.

### 12. Parallel reprogramming, hybrids and search

`Oracle/ParallelReprogramming.lean` defines `parallelInputProjector`, the union of slots whose
inputs lie in a disagreement set. The difference of two parallel oracle unitaries is supported
on this union; its squared Kraus weight is at most four times the union's input weight.
`rpow_inv_two_parallel_reprogramming_le` compares acceptance weights after a common completely
positive trace-nonincreasing finishing map, with arbitrary spectator memory. Both sides use
the same input operator and fixed classical challenge data; the finishing map may depend on
those data, preserving their correlation with the acceptance event.

The expected-mass lemmas assume a finite challenge family with explicit nonnegative weights and
a pointwise weighted incidence bound `δ` for the disagreement sets. They use the same positive
semidefinite input operator for every challenge. Under these hypotheses a width-`k` union has
expected weight at most `k * δ` times the input trace; the weights need not be normalized.
Merely bounding the number of reprogrammed points does not supply these independence and
incidence hypotheses.

`Oracle/ParallelHybrid.lean` lifts the comparison to adaptive programs, charging union-query
weights to a designated reference execution. The interpretation, program, initial state and
final observation are shared. The analytic cutoff and square-root aggregation lemmas in
`Foundations/Hybrid.lean` and the conjugation-trace comparisons in
`Foundations/TraceComparison.lean` import only QuantumFoundations and are staged for that
dependency. The search proofs use `Comp/ChargeWeight.lean` directly.

`Comp/ChargeWeight.lean` bounds query weights under the pathwise natural-number port budget
`IsQueryChargeBound` of `Comp/TotalQueryBound.lean`.
`totalWeight_le_of_isQueryChargeBound` bounds total query weight by the budget times the input
trace when each call's weight is bounded by its port charge times its input trace. Local steps
are free; zero-charge calls remain present, and a call with no possible answer still spends its
prefix charge. Unit charges recover total calls, and width charges recover `IsPointBound`.
`totalWeight_le_of_isPointBound` retains the actual adaptive sum of widths without per-port maxima.

`Oracle/ParallelSearch.lean` applies this hybrid to one uniformly hidden marked input in a finite
nonempty domain, using the additive `ZMod 2` oracle `markedFunction`.
`markedSearchAdvantage_le_of_isPointBound` bounds success by
`min 1 ((1 + 2 * sqrt (q * Q))^2 / N)`, where `N` is the domain cardinality, `q` bounds rounds
and `Q` bounds the sum of widths along every branch. It requires no maximum width.
`markedSearchAdvantage_le` is the width-cap corollary with `Q = k * q`, giving
`min 1 ((1 + 2 * q * sqrt k)^2 / N)`. The interpretation,
program, initial substate and guessing rule are fixed independently of the mark. Adaptive widths,
measurements, mixed or subnormalized states, duplicate inputs and width zero are allowed.
The bound includes zero-query guessing; loss and postselection remain missing mass without
renormalization.

These results prove direct reprogramming, adaptive hybrid and round/point unique-mark search
bounds. Exact sums of square roots for deterministic width profiles remain open. The
changing-property directional recurrence, its adaptive mixed-state and total-budget transports,
the general final-measurement lemma, and CFHL compressed-oracle bounds are separate obligations.

`Oracle/ParallelFinding.lean` packages the shared search argument. A fixed reference execution
and pointwise weighted incidence `δ` bound a weighted family of hidden-set finding experiments
by `δ * (1 + 2 * sqrt (q * Q))^2`. The weights need not normalize. The final event keeps the
same hidden set as its answering oracle; the reference state, program and guess are independent
of the sampled set. Both marked search and random-function preimage search instantiate this theorem.

`Oracle/ParallelPreimage.lean` handles a fixed target chosen independently of the uniform
function. `preimageSearchAdvantage_le_of_isPointBound` gives
`min 1 ((1 + 2 * sqrt (q * Q))^2 / |Y|)`; its width-cap corollary uses `Q = k * q`.
One function answers every round and the endpoint verifier. The target is neither obtained by
evaluating that function at a hidden input nor conditioned to lie in its image.
`ToMathlib/MeasureTheory/Measure/UniformTable/Target.lean` supplies the exact joint decomposition
into independent target labels and a reference table avoiding the target. Their incidence is
`1 / |Y|`; singleton responses are handled separately by the probability cap. Exact zero-point
laws retain successful mass divided by `|Y|`, permitting empty rounds and subnormalized inputs.
No compressed-oracle result is used by this argument.

### 13. Quantum delay experiments

`CryptoFoundations/TimeLockPuzzle/Quantum.lean` defines the two-phase quantum adversary and
honest puzzle interface. The generator returns the public puzzle, key and auxiliary secret;
the online adversary receives only the public puzzle and its own retained preprocessing state.
`delayInstrument` composes preprocessing, framed honest generation and online execution with
one persistent runtime-private register. `delayLawWith` initializes the joint state once and
observes the full transcript, retaining correlations with hidden challenger data. Lost mass
counts as failure. `DelayBudget` separates preprocessing rounds and points from online rounds,
points and maximum width; honest generation is outside the online clock. Retained memory is
unrestricted. These are query-bounded preprocessing resources, not auxiliary-input advice bounds.

`CryptoFoundations/TimeLockPuzzle/QuantumClassical.lean` embeds classical generators retaining
arbitrary hidden data. Its observed-law equality is an exact classical generator average of
quantum preprocessing followed by online execution for the same fixed function. Each online
branch receives its actual preprocessing post-state. The observer may inspect the preprocessing
branch, key and secret jointly with the leaf. The scalar-generation specialization uses the
trivial private register of a fixed-function runtime; the underlying instrument factorization
preserves private memory for general runtimes.

For a classical delay adversary, `TimeLockPuzzle.TwoPhaseAdversary.toQuantum` retains the
classical preprocessing result and passes it to the online program. A preprocessing cap of
`Q` and online caps of `r` rounds and `q` points give quantum caps of `Q` preprocessing rounds
and points, `r` online rounds, `q` online points, and width at most `q`.
`TimeLockPuzzle.qromDelayAdvantage_toQuantum` proves equality of the recovery probabilities
under one shared random oracle.

### 14. Auxiliary-input security remains separate

Auxiliary-input security allows an unbounded preprocessing computation on the oracle and
limits the advice retained for the online attack. It is a different model from query-bounded
preprocessing with unrestricted retained memory. See Chung–Guo–Liu–Qian,
[*Tight Quantum Time-Space Tradeoffs for Function Inversion*](https://arxiv.org/abs/2006.05650v2),
§3.1, Definition 3.1: the first algorithm is an arbitrary function of the oracle and outputs
an `S`-qubit advice state; the second algorithm has a query bound. Classical advice and quantum
advice require distinct statements.

An advice budget must count all retained
information, including the classical branch state, rather than only the quantum register's
dimension. Bit-fixing, presampling and their quantum variants are a separate proof track.
Guo–Li–Liu–Zhang,
[*Unifying Presampling via Concentration Bounds*](https://eprint.iacr.org/2020/1589), Definition 1,
specifies unbounded preprocessing with bounded classical advice; its discussion of barriers
to classical presampling against quantum queries is relevant when choosing that track's
intermediate model. Neither this model nor bounded quantum advice is formalized here.

### 15. Exact pointer-chain encoding prerequisites

The exact pointer-chain puzzle has six oracle families with different state and link widths,
ordinary iterated hash chains, an accumulator and a published key commitment. Even with one
chain and no public masked links, obtaining the key requires the internal chain, accumulator
and key hash. leanSeal §4.4 states that its
exact-encoding theorem is classical. Its §4.4 cites the idealized quantum puzzle of
[Afshar et al.](https://eprint.iacr.org/2023/932), and §8.3 item 4 asks to extend that analysis
to truncated links, the accumulator and the commitment. The finite-window, round-bounded
quantum recovery theorem in §19 supplies those components with the stated deadline scope.

The delay proof uses the raw finite-window oracle, its injective honest-input encoding
`hashInputWindow_injective`, and fixed-oracle agreement of the honest generator and solver
with the byte algorithms. Its coupling programs that raw table directly. Coherent superpositions
across labels, unused response bytes and outside-image inputs remain available.

A separate encoding result, `Equiv.tableSplit`, decomposes a raw table into typed-answer,
tail and outside-image tables. Its uniform reparameterization laws preserve observations
jointly with the hidden table while leaving the quantum query signature unchanged. These are
standalone table-encoding results; the pointer-chain coupling and delay proof do not use them.

The homogeneous QROM model requires a finite input type. `ByteArray.Bounded`
contains every byte string up to a stated maximum length, including malformed and unlabelled
inputs. Honest leanSeal hash inputs have lengths `52` (steps), `54+b` (starts), `81` (masks),
`80` (accumulator and key), and `83` (commitments). A window of at least `max(54+b,83)` includes
them all; `86` suffices for valid link widths. An exact theorem in that window must retain
its explicit input-length scope. It is not a theorem for arbitrary-length byte queries.
The honest algorithms use structured public puzzles and agree with the source `gen` and
`solve` for every fixed byte-answer function restricted to the window. A serialized public
puzzle interface and a theorem for arbitrary serialized solver inputs are not covered.

`PointerChainPuzzle.PathValue.rankPrefix` supplies a separate prerequisite for the quantum delay
argument. Values beyond rank `r+1` have a predecessor beyond rank `r`; their inputs have
incidence at most `hitBound = [n≥2]/|L| + solvePoints(n,m)/|S|` when unreached labels are
resampled. Next-round inputs depend only on the preceding rank prefix. Resampling preserves
the public commitment label, but its oracle cell must stay unprogrammed until its rank:
that input contains the secret key.

The programmed-table coupling, rank-cutoff quantum hybrid and query-bounded preprocessing
comparison are proved below. The recovery theorem assumes a syntactic bound on every online
branch's total number of rounds. A theorem for success before a deadline in an otherwise
longer-running quantum program needs a separate truncation argument.

Both parts of `hitBound` matter. With `n ≥ 2`, `q ≈ solvePoints ≈ 2^60`, `k = 2^40`,
`|S| = 2^256` and `b = 32`, the state term `solvePoints/|S| ≈ 2^-196` dominates the link term
`1/|L| = 2^-256`. An event-distance hybrid that converts each round's root error to an event
error would charge `4 * q * sqrt (k * hitBound)`, about `2^-16` here and vacuous at `b = 16`.
The proved bound accumulates square-root probabilities and squares once, giving an online
contribution about `2^-34` at `b = 32`, before the separate collision and preprocessing terms.
These estimates illustrate the bound's dependence on the resources; they are not a parameter
recommendation.

The proved recovery bound is uniform in the input-length limit: its error terms depend on
query resources and state/link widths, while the window appears in the oracle and adversary
types and the premise that honest inputs fit. This covers each fixed byte window. It does not
simulate arbitrary-length extra oracle queries. A coherent embedding between different windows
remains a separate transport lemma.

### 16. Idealized endpoint-only sequentiality

`Oracle/MaskedChain/Model.lean` defines the no-preprocessing recovery experiment. One uniform
function `H : G → G` supplies both the public masks and all online quantum answers. A challenge
samples `q + 2` independent uniform vertices in a finite abelian group `G` and publishes the
initial vertex and `q + 1` masks `H(xᵢ) + xᵢ₊₁`. The adversary outputs only a candidate endpoint.
Its local interpretation, initial substate and public-puzzle-indexed program family are fixed
before the function and challenge are sampled.

`Quantum.MaskedChain.recoveryAdvantage_le_root` bounds success for `q` adaptive online
rounds of width at most `k` by `min 1 (rootRecoveryBound G q k)`. Writing `N = |G|`, its
uncapped bound is
`choose(q+1,2)/N + (N^(-1/2) + 2 * ∑ h < q, sqrt(k*(q-h)/N))²`.
The vertex-collision term stays outside the square. For `k,q ≥ 1`, the result has order
`kq³/N`; the explicit guessing term is retained at zero queries. Repeated inputs, zero-width
rounds and mixed or subnormalized initial states are allowed.

The classical coupling retains the full hidden tuple while replacing oracle-derived masks
with independent public masks. Programmed inputs use their earliest occurrence on a collision;
agreement is required only outside the explicitly charged collision event. Numbered-call
hybrids then change one answering step at a time. Resampling future vertices keeps the earlier
execution unchanged, supplying the independence needed by the averaged reprogramming estimate.
Weighted Minkowski for square-root sums averages each root comparison, first over fresh suffixes
and then over reached prefixes. This bounds the root of average success before accumulating
the round errors; it does not reverse the Jensen inequality for the concave square root.
Every comparison keeps the endpoint-dependent event joint with the challenger data. The final
reference execution is independent of the endpoint.

The generic table resampling, coordinate and collision facts live in
`ToMathlib/MeasureTheory/Measure/UniformTable/Bounds.lean`; the masked-chain coupling and quantum
hybrids are in `Oracle/MaskedChain/`. `RootBounds.lean` derives the root-accumulated
endpoint theorem using the [Afshar et al. §5](https://eprint.iacr.org/2023/932) hybrid
structure. Their detailed Definition 5.1 and Theorem 5.3, printed p. 24, concern full-tuple
recovery and give order `sqrt(kq³/N)`. Their Lemma 5.5 and informal Theorem 1.3 already bound
the endpoint event. The different bookkeeping here accumulates root probabilities before
squaring, giving order `kq³/N` for positive `k,q`, with a smaller asymptotic expression when
`kq³ < N`. The endpoint event itself is not a new extension; no best-known or novelty claim
is made.
The CFHL compressed-oracle framework is a separate proof track.

`Schemes/MaskedChainPuzzle.lean` gives the named honest idealized puzzle. Its generator samples
the full hidden tuple and makes one round of `q + 1` point queries; its solver traverses the
`q + 1` links with one point per sequential round. Correctness holds for every fixed function
and tuple. `MaskedChainPuzzle.qromDelayAdvantage_eq_recoveryAdvantage` connects the actual
two-phase experiment, using the no-preprocessing adversary adapter, to the endpoint game with
one function and jointly retained hidden tuple. `MaskedChainPuzzle.qromDelayAdvantage_le_root`
therefore gives the root-accumulated bound for that named scheme. This establishes the idealized
no-preprocessing application. The extension below handles query-bounded preprocessing.

### 17. Query-bounded preprocessing

`Oracle/MaskedChain/Preprocessing.lean` combines online and preprocessing root errors before
squaring. Let `A_on = N^(-1/2) + 2 * ∑ h < q, sqrt(k*(q-h)/N)` and
`β = choose(q+1,2)/N`, where `N = |G|`. Then `preprocessedRecoveryAdvantage_le_root` proves

```
min 1 (β + (A_on + 2 * sqrt(rpre * Qpre * (q+1) / N))²).
```

$r_{\mathrm{pre}}$ bounds preprocessing rounds and $Q_{\mathrm{pre}}$ bounds preprocessing points.
The model leaves retained classical and quantum memory unrestricted. The joint mask-first coupling includes
the complete two-phase experiment. Comparing preprocessing under the patched oracle with a
base oracle whose preprocessing prefix is independent of the vertex and mask coins gives
incidence `(q+1)/N` for the programmed input cells. The challenge-dependent online execution
becomes a common oracle-free local observation. Conditioning on the base oracle permits an
oracle-dependent preprocessing state in the conditional online argument. This query-bounded
theorem requires no salting or presampling.

`preprocessedRecoveryAdvantage_le_root_min` uses `min rpre Qpre` instead of `rpre`. Its proof
removes empty preprocessing rounds: a width-zero call consumes a round but no points, so an
arbitrary round bound need not be at most the point bound. Removing these calls preserves the
entire run and yields at most $Q_{\mathrm{pre}}$ remaining rounds without a separate round
assumption.

The reusable prerequisites are a full two-phase classical-generator law, a multi-round
common-finisher comparison with prefix query weights independent of its oracle-free suffix,
and trace-homogeneous online bounds that sum over all preprocessing branches. The latter count
each branch's raw probability mass, so the online error is charged once. The birthday term is
also charged once, by the outer classical coupling.

`Schemes/MaskedChainPuzzle/Preprocessing.lean` transfers these bounds to the named scheme's
actual three-phase experiment. `MaskedChainPuzzle.qromDelaySecure_root` establishes the
root-accumulated security predicate for every budget-admitted two-phase adversary when the
online round bound is at most `q`, using `min rpre Qpre`. The preprocessing state can depend
on the sampled oracle, and no adversary adapter restricts that theorem's scope. The online
point budget remains an admissibility condition; the online error uses rounds and width.

### 18. Rank-ordered programming coupling

`PointerChainPuzzle.LeanSeal.programPath` programs a complete raw oracle using one independent
32-byte response for each path node. The typed path labels take the mask prefix and retain
the full state response at every other node. Their distribution is the uniform typed-label
distribution; all complementary raw bytes remain in the sampled path words.

`Equiv.tableLabelExchangeList` exchanges table cells with auxiliary labels. Its addresses
depend on predecessor labels, independently of the label being exchanged and of the table.
Reverse execution writes the supplied labels in reverse rank order. The generic inverse-table
identity requires a causal order and distinct nodes, but permits repeated oracle inputs.
It preserves the complete joint uniform law, including displaced values and current response
tails. The resulting programmed raw oracle has the uniform oracle marginal even on collisions.

Distinct path inputs let the honest generator recover the prescribed labels. The event being
charged is two different path nodes sharing an oracle input, rather than equal output labels.
For one chain with one step, equal labels are harmless because its query families are distinct;
with two steps, repeating an intermediate state can cause two queries to the same step cell.

`PointerChainPuzzle.LeanSeal.real_le_programmed_add_collision` proves the resulting game hop
for every observer `F(H, puzzle, key) ≤ 1`, retaining the completed oracle and hidden key jointly.
The collision allowance is `solvePoints(n,m)^2 / |Bytes 32|`, charged once after averaging the
salt, first link and masked links. The programmed experiment samples its path words
unconditionally. Conditioning those words on collision-freedom would invalidate the freshness
argument needed by a quantum hybrid over the programmed game.

`qromDelayAdvantage_quantumWindowScheme_le_programmed` transfers this bound to the actual
quantum scheme experiment. In its programmed game, both preprocessing and online execution
use the same completed programmed oracle; the actual retained preprocessing register and
classical state persist. No query budget or losslessness assumption is needed for this
comparison. The preprocessing theorem below accounts separately for the cost of running
preprocessing against the base oracle.

The collision allowance is independent of the finite byte-window length. The adversary still
has the explicit window scope and structured public puzzles. The resource-bounded quantum
analysis of that programmed game gives the recovery theorem below.

### 19. Finite-window rank security with preprocessing

`PointerChainPuzzle.LeanSeal.qromDelayAdvantage_quantumWindowScheme_le_of_preprocessing`
bounds recovery in the actual three-phase experiment. Write `S = |Bytes 32|`, `L = |Bytes b|`,
`A = |Bytes 16|`, `P = solvePoints(n,m)` and

```
δ_on  = [n ≥ 2] / L + P / S
δ_pre = A⁻¹ * (L⁻¹ + P / S)
β     = P² / S
B_on  = (S^(-1/2) + r * sqrt(4 * k * δ_on))².
```

If preprocessing has at most $r_{\mathrm{pre}}$ rounds and $Q_{\mathrm{pre}}$ points, every online
continuation has at most `r` rounds of width at most `k`, and `r < keyRound n m`, then recovery
is at most

```
min 1 (β + (sqrt(B_on) + 2 * sqrt(rpre * Qpre * δ_pre))²).
```

`rankRecoveryBound` is the online bound, `preprocessingIncidence` is the preprocessing incidence,
and `rankDelayBound` is the uncapped combined bound. The theorem assumes `n ≠ 0`, `n < 2^32`,
`b ≤ 32`, and a window containing all honest hash inputs.
`qromDelaySecure_quantumWindowScheme` establishes the
`QROMDelaySecure` predicate for every adversary admitted by the corresponding `DelayBudget`.
The corollary `qromDelaySecure_quantumWindowScheme_min_width_points` replaces the width parameter by
`min budget.onlineWidth budget.onlinePoints`, with the same adversary class and hypotheses.
This uses the fact that a total point budget bounds every individual width; it does not
prove a round-times-total-points refinement of the rank hybrid. Retained classical and
quantum memory are unrestricted.
The round bound applies to every online branch, including branches of probability zero.
Counting early successes of a program that can run longer on other branches requires a
separate quantum truncation result.

The online proof keeps reached full raw words, including their tails, fixed while resampling
future words. The public commitment value remains fixed too; its input stays behind the
rank cutoff because it contains the secret key. `ParallelSchedule` provides the reusable
numbered-call hybrid. `RankHybrid` proves reference-state independence and the fresh-key
last hybrid. `RankBounds` accumulates the root comparisons before squaring and scales the
result by the input state's successful mass.

For preprocessing, condition on the base table and compare runs under the complete programmed
table and the base table. Their common finishing operation is the entire online run under
the programmed table, with the same challenge and hidden key. The base-table preprocessing
post-state is independent of the fresh challenge coins, though it may depend on that base
table. `ParallelFinisher` bounds the root error by `2 * sqrt(rpre * Qpre * δ_pre)`. Applying
the mass-scaled online bound to each retained branch and summing its mass charges the online
bound once. Failed branches are not renormalized. The outer classical coupling charges `β`
once, outside the square, and never conditions the path-word sample on collision-freedom.

Later accumulator inputs are `acc(a,y)` and carry no salt. Their incidence uses two independent
fresh 32-byte predecessor labels, giving `S⁻² ≤ (A*S)⁻¹`; the first accumulator input contains
the salt-dependent injective context and one fresh state. The other families carry the salt
directly or through that context. `PreprocessingIncidence` proves these cases separately.

The honest quantum program `quantumWindowDerive` has round bound
`keyRound n m = n*(m+2)+1` and point bound `n*(m+3)`.
`evalDist_quantumWindowDerive_genWith` proves that its fixed-oracle honest-generation law is
a point mass at the generated key. The checked solver uses one further commitment-validation
call; its full budget is `keyRound n m + 1` rounds and `solvePoints n m` points.
The security theorem bounds recovery strictly before the key-receipt round.
At that round, `keyRoundAdversary` runs the derivation with zero preprocessing and online width
at most two. `qromDelayAdvantage_keyRoundAdversary` proves that it recovers the key with
probability one in the same finite-window delay game. For two 24-byte chains of one step each,
an 86-byte window, eight online points and width two, the six-round success bound is below
$2^{-180}$ and the seven-round witness succeeds with probability one.

This result concerns structured public puzzles and each fixed finite byte window. Arbitrary
serialized puzzle parsing, a quantum truncation theorem for early success, coherent transport
between windows and a compiler for unrestricted-length queries remain separate. Unbounded
preprocessing with bounded classical or quantum advice is also separate. The CFHL bounds for
compressed oracles and their changing-property prerequisites are independent of this direct
hybrid proof.

### 20. Concrete finite-window query estimates

These examples evaluate the exact construction's proved bound in §19, with `S = 2^256`,
`A = 2^128`, `L = 2^(8b)`, `P = n*(m+3)+1`, and
`r = keyRound n m - 1 = n*(m+2)`. Each has `n ≥ 2`, so both online incidence terms apply.
They use the preprocessing premise `rpre * Qpre ≤ 2^100`, evaluated at its upper endpoint.
The chosen `b,n,m` satisfy the source's valid ranges, including `n ≤ 2^20`, `m ≤ 2^48`
and `n*m ≤ 2^60`.

| Link bytes `b` | Chains `n` | Steps `m` | Online rounds `r` | Path points `P` | Width `k` | Full capped bound |
|---|---|---|---|---|---|---|
| `32` | `2^20` | `2^40` | `2^60 + 2^21` | `2^60 + 3*2^20 + 1` | `2^40` | about `2^-34` |
| `16` | `2` | `2^29 - 2` | `2^30` | `2^30 + 3` | `2^20` | about `2^-46` |
| `16` | `2^20` | `2^40` | `2^60 + 2^21` | `2^60 + 3*2^20 + 1` | `2^40` | `1` (vacuous) |

`P` counts the full honest path, not an online adversary point budget. The examples assume
every online continuation respects the displayed round and width limits. They concern each
fixed raw byte window containing the honest inputs and structured public puzzles.
The second row specifies a moderate-depth parameter set; 16-byte links do not give the
same bound at the maximum total chain work. For `n = 1`, the online link term is absent,
so that case needs its own evaluation.

The preprocessing contribution includes its cross term with the online root bound. If
`v = 2*sqrt(rpre*Qpre*δ_pre)`, its additive increase before the cap is
`2*sqrt(B_on)*v + v²`. Evaluating only `v²` understates that increase:

| Example | Collision allowance `β` | Standalone preprocessing square `v²` | Full preprocessing increase |
|---|---|---|---|
| `b=32`, maximum work | about `2^-136` | about `2^-222` | about `2^-127` |
| `b=16`, moderate depth | about `2^-196` | about `2^-154` | about `2^-99` |

The preprocessing increase is small relative to the online term in both useful rows, but
it is not uniformly below `2^-200`. These are approximate upper bounds in the ideal QROM
query model, not claims about SHA-256 implementations, circuit gate costs or recommended
security parameters. The values are slightly above the displayed powers of two; the table
rounds their logarithms for readability.

#### Reference 24-byte links

For comparison with leanSeal §4.2 and §4.4, take `b = 24` and an explicit per-round width
cap `k = 3,500,000,000,000`. This is `R * ℓ` for the paper's illustrative rate `R = 10^21`
queries per second and chain-step latency `ℓ = 3.5 ns`. It is an additional model assumption:
a total budget `Q_on = R*T` alone does not imply a width cap `Q_on/r` on every round.
As in the preceding table, assume `rpre * Qpre ≤ 2^100` and `r = keyRound n m - 1`.

| Duration scale | Chains `n` | Steps `m` | Classical bound in leanSeal | Finite-window quantum bound |
|---|---:|---:|---|---|
| about 30 seconds | `16` | `2^29` | about `2^-117` | about `2^-82.33` |
| 365 days | `33` | `273038961038961` | about `2^-97` | about `2^-42.33` |

The first schedule has `r = 8,589,934,624`; the second has `r = 9,010,285,714,285,779`.
The year row uses `m = floor(31,536,000 / (33 * 3.5e-9))`, respecting `m ≤ 2^48`.
The full expression includes collision and preprocessing terms. The link incidence `1/L`
dominates both rows. These are comparisons of ideal oracle-resource formulas under the
stated assumptions, not formal reductions from seconds or measured quantum hardware.

If `Q_cap = r*k` denotes the round-and-width envelope, the leading online term is
`4*r*Q_cap*δ_on`. The corresponding classical term is linear in queried points. This explains
the extra depth factor in the guarantee. It does not establish an attack achieving that
factor for truncated links: leanSeal §4.4 notes that a guessed link cannot be checked against
the public commitment until the relevant chains are reached. A claim that the complete
link term is tight would require a separate quantum attack analysis.
