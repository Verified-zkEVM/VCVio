# Query Tracking and Cost Semantics

This guide explains the query-tracking stack in `VCVio/OracleComp/QueryTracking/`.

## Choose what the bound observes

Use a function `c : spec.Domain → ω` everywhere. On a free program `p`, start with
`p.IsChargeBound c B` from PolyFun. It checks every prefix, including the last request of a
branch with an empty response type. Use `ℕ` for a counter, `ℕ × ℕ` for two budgets, and
`K → ℕ` for a family. Set the charge of private sampling to zero when counting public calls.
A zero charge allows calls. For a restriction on requests use `p.CallsIn` or
`AllQueriesSatisfy`. Use `IsChargeBoundUnder` when only specified replies are legal and
`IsRollBound` for a general transition on the remaining budget.

* `IsQueryBoundP` specializes the prefix bound to an indicator. Use
  `isQueryBoundP_query_bind_iff` for a step and `isQueryBoundP_pure` for a return.
  `IsTotalQueryBound` uses the constant unit charge. `IsPerIndexQueryBound` uses
  `QueryCount.single`. Their `_pure`, `_query_iff`, `_query_bind_iff` and `_map_iff` lemmas handle
  returns, single queries, steps and projections, and a bare `simp` or `grind` uses them. For
  example, `rw [isTotalQueryBound_query_bind_iff] at h` gives a positive remaining budget and a
  bound on each continuation.
* `countingOracle.mem_support_simulate_zero_iff_path` gives one completed path witnessing both the
  output and all recorded counts. Prefix bounds imply bounds on every such path. The
  converse needs inhabited replies, since an unanswered call has no completed path.
* `PFunctor.FreeM.isChargeBound_prod_iff` and `isChargeBound_pi_iff` split a budget.
  Combine proofs with `.add`, `.nsmul` or, importing `PolyFun.PFunctor.Handler.Demand`,
  `.price`. Overlapping predicates charge both coordinates. See
  [the signing bound](../../VCVio/CryptoFoundations/SignatureAlg/RomWork.lean)
  for the calculation `qh + qs * sign`. Count cache misses separately from requests.
* Import `VCVio.OracleComp.QueryTracking.QueryBound.Weighted` for `isChargeBound_simulateQ`
  and `isChargeBound_run_simulateQ`. Bound each implementation step by the source charge.
  The stateful rule needs the step bound from each state. A handler that writes a transcript uses
  `isChargeBound_writerT_run_simulateQ`, or `isChargeBound_run_run_simulateQ` if it also has state.
* To bound every completed path use `WorstCaseCostBound`; the charge of one path is
  `PFunctor.FreeM.Path.charge`. A prefix proof implies the bound by
  `worstCaseCostBound_of_isChargeBound`. In the reverse direction
  `WorstCaseCostBound.toIsChargeBound` needs progress and the ordered-cost assumptions.
* To inspect costs of successful runs use `QueryImpl.withAddCost` or `costDist`.
  For a direct-style `HasQuery.Program` and a chosen implementation use `QueryCost`
  or `ExpectedQueryCost[ … ]`. A failed step produces no writer result.
  `expectedSimulatedQueryCount` charges the request before sampling the answer, including
  a failing request. Its kernel law is `expectedSimulatedQueryCount_eq_wpFold` in
  `ExpectedQueryCount.Kernel`.

For a stateful handler, `OracleComp.expectedSimulatedQueryCount_mono` lets `gcongr`
and `apply_rw` lift an implication between charged-query predicates through the expected count.

The stack is also intentionally split into:

- a writer-cost layer for pathwise and expected-cost facts
- a generic `HasQuery.Program` accounting layer, evaluated against `QueryImpl`
- a thin `OracleComp` facade
- a small `ToMathlib` probability layer for reusable tail-sum facts

The structural instrumentation owners are `Tracing.Core`, `CountingOracle.Core`, and
`LoggingOracle.Core`. Query bounds, cache/programming handlers, and enforcement build on the same
handler machinery; their structural laws need no probability specification. `VCVio.Foundations`
imports these owners together with the measure semantics.

Import `VCVio.OracleComp.QueryTracking.QueryBound` to compare a structural budget with CSLib's
deterministic oracle model. `OracleComp.queryUpperBound_of_isTotalQueryBound` turns a family of
total query budgets into a `Cslib.Query.UpperBound` on `toQueryProgram` for a monotone size
bound. Every fixed oracle follows one response path. A structural budget also covers response
paths on which repeated queries to the same index receive different answers.

Enforcement event laws use `Pr{...}[...]` and a chosen `AnswerMeasure`, with discrete query-answer
spaces to interpret arbitrary oracle continuations. They do not require uniform sampling or
discrete result, budget, or state spaces.

`AdaptivePrefix.lean` is separate from the cost semantics above. It owns the probabilistic
stopping-time argument used when an adaptive prefix and a transcript-dependent suffix share one
lazy random function. Protocol-specific files should instantiate this theorem rather than copy its
cache/log induction.

For a cache with `k` entries, `n` misses create `n * k + n.choose 2` potential
collision pairs. `OracleComp.cachePairs_add` splits this count at any phase
boundary. The suffix starts with all entries added by the prefix.
`OracleComp.cachePairs_succ` isolates the first miss for the ordinary and
multi-checkpoint Merkle recurrences. Both identities hold for each run, even
when later queries depend on earlier replies.

For an actual program and starting cache, `adaptivePrefixCost` folds over the prefix.
A hit follows the stored reply. A miss pays the current cache size and takes the maximum
over replies with the new cell filled. Thus two reads of one key from an empty cache can
cost zero collision pairs even when the uniform potential allows one.
`measure_adaptivePrefixRunFrom_le_cost` bounds the event using this fold.
`adaptivePrefixCost_le` applies PolyFun's `wpFold_const_le` to recover the uniform potential.

`measure_adaptivePrefixRunFrom_le` proves this bound for any lawful measure semantics with
uniform query measures and a measurable terminal event. Its proof uses a bad-event decomposition
of a Lebesgue integral. `prEvent_adaptivePrefixRunFrom_le` reads it for `Pr{…}` events under
uniform oracle answer measures. The online-target counterpart is
`MerkleTreeMultiExtractability.measure_onlineAdaptivePrefixRunFrom_logged_le`; its target set
is evaluated on the pre-query log.

For the probability bound at a particular cache, use
`prEvent_adaptivePrefixRunFrom_le_cost`. In the Merkle game,
`extractability_rom_bound_of_commitCost` takes its numerator from the actual
commitment program. The uniform bound then follows by applying `adaptivePrefixCost_le`.

### Private draws between hash calls

`OracleComp.RandomizedPrefix.Program D Y X` lets the program draw from
`unifSpec` between requests to a shared random function from `D` to `Y`.
Use `IsQueryBoundP p (·.isRight) q` for the hash budget. Every hash call
spends one unit, including a cache hit. A private draw spends none.
`run_logged` identifies the accumulated history with the ordered log from
`randomOracleLoggedRun`, including duplicates.

`bounds_logged` uses PolyFun's `wpFold_rel` to compare execution, accounting
and a numerical bound on the same prefix. The cost fold averages private draws,
follows a hit and charges a fresh call before taking the supremum over replies.
Its terminal condition can charge the honest verifier separately.
`exists_deterministic` selects a hash-only program for one starting cache, log,
continuation and event. It preserves the budget and restricts the support while
upper-bounding that event. The selected program may depend on the event.

`MerkleTreeMultiExtractability.MoveAdversary` freezes all the roots returned
by a move at the same log. A move can emit no roots or stop early.
`Bounded` bounds the actual nodes, checkpoints and verifier work of each
supported output. `rom_bound_closed` uses those bounds and one adversarial
hash budget through opening. For stateful auxiliary calls, bound
`AuxiliaryAdversary.inline` after expansion. See `Examples/MerkleCheckpoints.lean`
for a draw after a frozen root and an auxiliary call that reads one key twice.

`OracleComp.runWithLoggedOracle impl oa` runs a program over `spec + spec'` and logs only the
queries to `spec'`. `LoggingOracle/Run.lean` gives its equations on `pure`, `bind`, `map`, single
queries and lifted computations of `spec`, for any lawful monad with a lawful lift. The signing and
tagging runs of the chosen-message games are instances; `SignatureAlg/SigningOracle.lean` states the equations for
`SignatureAlg.runWithSigningOracle`.

A reduction that guesses which query is the bad one uses
`OracleComp.prEvent_exists_mem_withQueryLog_le_mul_prEvent_getD` (`LoggingOracle/Guess.lean`): for
a computation with a total query bound `q`, the probability that some logged query satisfies an
event is at most `q` times the probability that the one at a uniform index of `Fin (max q 1)`
does. The same bound for any computation returning lists of at most `q` entries is
`prEvent_exists_mem_le_mul_prEvent_getD` (`Constructions/SampleableType/GuessIndex.lean`).

The structural `QueryCache.log_consistent_append`, `log_consistent_cacheQuery_append`,
`cache_covered_append`, `cache_covered_cacheQuery_append`, and `domain_bound_cacheQuery` lemmas
in `CachingLoggingOracle.lean` transport cache/log hypotheses without probability assumptions
or decidable equality on responses.

## Cache carrier

For a cached service that logs each query and forwards private uniform draws,
`QueryImpl.isCached_of_mem_support_run_withCaching_withLogging` characterizes the final cache
by the initial cache and the service log. It applies to sampled answers and fixed tables alike.

`QueryCache spec` has its own carrier and extension order: every recorded answer must
remain identical when moving upward in that order. Applying a cache still performs lookup.
Use `QueryCache.ofFn` to construct one from a dependent optional function and `.toFn` to
extract that function. The round-trip, extensionality, lookup, update, and sum-projection
laws form the public API. Ordinary functions into `Option` retain their pointwise order.

## Per-index counting

`QueryCount ι` is an ordinary function `ι → ℕ`, with the standard pointwise instances.
`QueryImpl.withCounting` and `countingOracle` use `AddWriterT (QueryCount ι)`.
Use `.runAdd : m (α × QueryCount ι)` to observe counts; raw `.run` exposes the writer's
`Multiplicative` tag. `countingOracle.simulate` retains its ordinary-count result and initial offset.
Writer WP predicates inspect `Multiplicative.toAdd` when using the generic monoid bridge.

A count is emitted before the handler, but failure in the base monad can discard the complete
writer result. `WriterT ω Option` loses the log on `none`; `OptionT (WriterT ω Id)` can retain
a log together with `none`. `VCVioTest/ModuleAPI/Counting.lean` checks both orders, repeated
labels, unchanged answers, and the ordinary function monoid.

## Private draws and cached answers

To give every key its own value, drawn on first use, apply `QueryImpl.withCaching` to the
sampler. `evalDist_simulateQ_withCaching_run'_eq_mPi` identifies this lazy run with one that
draws a full table of independent values first. The laws can vary by key and need not be uniform.
A prefilled cache takes precedence over the table. For dependent response types or another sampler
of the table, `evalDist_simulateQ_withCaching_run'_eq_table` asks that the table's law be unchanged
when one cell is drawn again. Both compare the output only, after discarding the cache.

## Runs with fixed answers

`evalWithAnswerFn ans oa` answers every query with a fixed `ans : QueryImpl spec Id`, and
[`RunLog.lean`](../../VCVio/OracleComp/QueryTracking/RunLog.lean) records the path it follows:
`OracleComp.runLog ans oa` lists the queries of that run, oldest first, with their answers, and
`evalWithAnswerFn_withQueryLog` identifies it with `withQueryLog` answered by `ans`. The log of a
bind concatenates the logs, the log of `simulateQ impl oa` concatenates the handler's logs
(`runLog_simulateQ`), answer functions that agree at every logged query give the same run and the
same log, and `length_filterMap_runLog_le` bounds the logged queries that a predicate-targeted
query bound counts. `tableQueryLog` in `RandomOracle/FreshQuery.lean` is `runLog` against a
complete answer table.

A program whose queries all satisfy `P` does not read a cache outside `P`: from two caches that
agree on `P`, `QueryImpl.fst_map_run_simulateQ_withCaching_eq_of_allQueriesSatisfy` returns the
same results, and so does
`OracleSpec.fst_map_run_simulateQ_romImpl_eq_of_allQueriesSatisfy` in the random oracle model.

A `QuerySeed` supplies answers in the sense of `PFunctor.Supply`. The program equality
`seededOracle.run_simulateQ_seededOracle` identifies the entire stateful result with
`runOr`, including the unused answers. Project with `run'_simulateQ_seededOracle` for the
output alone. On exhaustion the oracle makes a fresh query. For a nonempty prefix
`simp` uses `QuerySeed.pop_prependValues_cons` to keep its tail.
For countable answers, `evalDist_sample_bind_run'_seededOracle`
identifies eager sampling of a list of positions with answering on demand.
`sq_prEvent_le_prEvent_seeded_pair` applies the two-run bound to a cut supply.

## Transferring a bound between clients

Import `VCVio.OracleComp.QueryTracking.QueryBound.Scripted` for clients whose left summand
draws private replies and whose right summand is public. A row gives a reply at every public
input. `scriptedRun` consumes one row per public call, even at a repeated input. Private
requests use their sampler and leave the rows intact. An empty script uses the fallback.

Compare the joint law of the output, accumulated charge and remaining rows for every finite
script. The clients can have different private interfaces and different charges.
`isChargeBound_of_scriptedRun_eq` transfers a prefix budget when the receiving client's private
samplers have full support. With a zero-weight reply, use
`isChargeBoundUnder_of_scriptedRun_eq` to bound the branches the private samplers can reach.
An output law alone loses the cost of a request whose reply the client discards.

## Universes

`IsChargeBound` and `WorstCaseCostBound` take the query index, the responses, the program result and
the cost carrier in four independent universes. `WorstCaseCostBound` quantifies over completed
paths with `PFunctor.FreeM.Path.charge`, so it never runs the program; use
`worstCaseCostBound_iff_support_bound` or `worstCaseCostBound_iff_pathwiseCostAtMost` to move to
the `costDist` support form.

The additive instrumentation (`addCostOracle`, `costDist`, `instrumentedRun` and
`QueryImpl.withAddCost`) uses `AddWriterT ω`. The multiplicative `QueryImpl.withCost` uses
`WriterT ω`. Running either with `simulateQ` ties responses, results and costs to one
universe and leaves the index independent. For example, `withUnitCost` records a natural
number, so the responses and result live in `Type`. Per-index counting writes
`QueryCount ι` into the writer, so there the index shares the response universe.

The structural `IsQueryBoundP` and `IsTotalQueryBound`, and their transfers through `simulateQ`,
allow large indices with small answers. The lemmas of `QueryBound/Simulation.lean` that count
queries in a `QueryCount ι` keep the index in the response universe. See the
[mixed-universe examples](../../VCVioTest/WeightedQueryBound.lean).

## Main Files

| File | Role |
|------|------|
| `VCVio/OracleComp/QueryTracking/WriterCost.lean` | `AddWriterT` cost facts and `QueryImpl` writer-cost instrumentation |
| `VCVio/OracleComp/QueryTracking/WriterCost/Fusion.lean` | Interpreting a program whose queries are charged. Charging and then interpreting agrees with interpreting by the charged handler. A realization whose every run costs the query's charge moves the charge to the target interface |
| `VCVio/OracleComp/QueryTracking/WriterCost/Meter.lean` | `IsMetered`: a cost-writer program whose written cost is the ordered weight of its queries, read by a passive counter in extra handler state (`IsMetered.run_extendState`) |
| `VCVio/OracleComp/QueryTracking/QueryCost.lean` | Generic query-cost accounting for direct-style `HasQuery.Program` computations |
| `VCVio/OracleComp/QueryTracking/CostModel.lean` | `OracleComp`-specific facade over the generic semantics |
| `VCVio/OracleComp/QueryTracking/CostModel/Simulation.lean` | Weighted cost bounds for actual oracle-query substitution |
| `VCVio/OracleComp/QueryTracking/QueryBound/Weighted.lean` | Weighted charge bounds through handlers, with or without a state and a log, per-kind budgets, and the completed-path bound |
| `VCVio/OracleComp/QueryTracking/DeterminedCost.lean` | Deterministic executions and singleton-response complete-path costs |
| `VCVio/OracleComp/QueryTracking/RunLog.lean` | The query log of a run with fixed answers |
| `VCVio/OracleComp/QueryTracking/MeasuredProgram.lean` | PolyFun's measured programs as oracle computations: `queryImpl`, `withAddCost` runs and `WorstCaseCostBound` |
| `VCVio/OracleComp/QueryTracking/RandomizedPrefix.lean` | Logged bounds for private draws interleaved with hash calls |
| `VCVio/OracleComp/QueryTracking/AdaptivePrefix.lean` | Shared-ROM stopping-time bounds for an adaptive prefix followed by a transcript-dependent suffix |
| `VCVio/CryptoFoundations/SignatureAlg/CountedExperiment/Meter.lean` | Passive query meters on counted signing experiments, under any stateful handler. When the policy is phase-independent and does not charge signing attempts, the meter adds the full recorded cost. Otherwise it adds the image of that cost under an additive projection that is phase-independent on ambient queries and zero on attempt charges. An `IsQueryBoundP` cap on the plain experiment bounds a projection to `ℕ`. That projection charges at most one for each query satisfying the cap's predicate and nothing for any other |
| `ToMathlib/Control/WriterT.lean` | Pathwise and output-indexed cost predicates for `AddWriterT` |
| `ToMathlib/Probability/TailSums.lean` | Tail-sum integration for measurable Nat observables under arbitrary measures |

## Stateless weighted query substitution

`WorstCaseCostBound.simulateQ` transfers a source cost bound through the actual query programs
supplied by a `QueryImpl source (OracleComp target)`. The theorem does not thread additional
handler-local `StateT` state between calls; the target oracle may be interpreted in a stateful
runtime separately. Stateful query-count bounds are available in `QueryBound/Simulation.lean`, and
`isChargeBound_run_simulateQ` (`QueryBound/Weighted.lean`) transfers a weighted charge bound through
a stateful handler. That budget also charges a query with no possible answer, which completes no
path, so `WorstCaseCostBound` alone cannot supply it. Every completed run of each handler must fit
that source query's charge, including all repeated target queries. The cost type may be a coordinate
vector or any ordered additive commutative monoid; no probability interpretation is required. Signed
weights may cancel, and idempotent or saturating addition may collapse repeated charges. A
nonnegative, canonically ordered monoid therefore need not count operations; ordinary pointwise
natural-number addition supplies counting arithmetic, with the observed coordinates and charge table
still part of the accounting boundary.

`mem_support_costDist_simulateQ` retains the returned value in its source support witness and
bounds the target charge by the source charge. It supplies a support refinement, not equality of
the two probability distributions. Complete-path bounds do not establish availability or
termination: a query with an empty response type has no completed run. The ordinary-import
proof fixtures in `VCVioTest/OracleComp/CostSimulation.lean` exercise the substitution theorem,
response-dependent routing, repeated labels and the empty-response boundary. Runtime checks
execute the concrete routing and vector counters; they do not test proof terms, which are erased.
Run the concrete checks with `lake exe oracle_cost_tests`; `lake test` includes that executable.

## Adaptive trials and cache charges

For an adaptive caller, charge a counted trial in the state in which the call starts.
Under `OracleComp.BernoulliMoment.CountsTrials`, each call either leaves the trial counter alone
or increments it by one on every supported reply.
`CountsTrials.expected_trials_eq_charge` identifies the expected final count with the initial
count plus PolyFun's expected charge over the caller's free program.
The per-call charge is the probability of that increment.
For example, a fair trial that stops on success and allows at most two attempts incurs one charge
for its first attempt and another with probability one half, for an expected charge of 3/2.
The expected number of successes is 3/4 and the mean squared centered count is 3/2.
See `VCVioTest/AdaptiveTrialCount.lean` for the checked example.

For Wald's identities, `OracleComp.BernoulliMoment.CountsTrialsUncapped` suffices.
Use `CountsTrials.uncapped` to drop a cap. From zero initial counts,
`CountsTrialsUncapped.run_successes_eq` gives `E[v] = p * E[n]` for success count `v` and
trial count `n` at success probability `p`. For positive `p`,
`CountsTrialsUncapped.run_centered_sq_eq` gives `E[(v / p - n)²] = ((1 - p) / p) * E[n]`.
Both theorems also account for nonzero initial counts.

For a guess set `Y` attached to a random-oracle read at `d`, `OracleComp.AnnotatedRead.annImpl`
charges `|Y| / |R d|` only when the cache has no answer for `d`. A cached read leaves the flag
and payment unchanged even if its annotation contains the answer. The denominator uses
`Nat.card`, so a sampler and decidable equality on the answers suffice without an enumeration.

Meter placement matters when a public hash read can touch two cache rows at one physical address.
With one row already present, fetching the missing row makes a fresh row query but adds zero
physical addresses.
`CanonicalGraph.PairedQueries.metered_footprint` bounds the final number of physical addresses by
the initial number plus the original caller's charge on each supported run.
The two rows contribute at most one address to this bound.

PolyFun's `PFunctor.FreeM.Path.exists_run_liftM_amortized` transfers target charges along a
completed path using a potential on the handler state.
Its inequality is `target charge + initial potential ≤ final potential + source charge`.
The footprint theorem uses `final footprint ≤ initial footprint + caller charge`.
PolyFun also bounds resource growth by a uniform program budget in
`PFunctor.FreeM.IsChargeBound.le_of_canReturn_run_liftM`.
The footprint theorem charges the caller for the calls it made on the particular return path.
For the meter that counts individual keys forwarded by a memoizing handler, see
[PolyFun's cache-meter law](https://github.com/Verified-zkEVM/PolyFun/pull/499).

### Charging pairs at a stopping time

`OracleComp.prEvent_romImpl_collision_le_expected_pairs` bounds the collision probability of a
random oracle by the expectation of `K.choose 2 / N`. Here `K` is the final number of cached
keys, and every reply type has at least `N` elements. The key type may be infinite, as for byte
strings. Each miss adds one pair with each earlier key, and the client may stop based on the new
reply. `OracleComp.prEvent_romImpl_collision_le_choose` takes a bound on `K` over the possible
final states. `OracleComp.enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle` derives that
bound from a bound on the number of hash queries. The `prEvent_randomOracle_…` forms are for a
client without private randomness.

`OracleComp.IsPotentialStep.passthrough_add` carries a potential argument for a stateful handler
to the handler that also forwards uniform draws.

The polynomial `occupiedPolynomialFrom p c` gives the distribution of new reads.
It counts `newQueryKeys c` on paths of the logged run. The path type is finite
even for byte strings, and the starting cache and return type may be infinite.
The first derivative at one is the unit-price expected new-key charge.
From the empty cache, `prEvent_romImpl_collision_le_hasseDeriv_of_card` divides
the second Hasse derivative at one by the lower bound on reply counts.
For finite tables, `occupiedPolynomial_eq_countWith` gives the same polynomial
by weighting final caches with their probabilities.

Use `occupiedPolynomialFrom p c` to count the new cells populated by `p` from
cache `c`. A return contributes one. A hit uses the stored reply, while a miss
contributes a factor of `X` when all replies give the same continuation polynomial
in the updated cache. A test on a private draw gives a weighted sum of the two branches
by `occupiedPolynomialFrom_branch`.

At a bind, use `coeff_occupiedPolynomialFrom_bind` for an arbitrary continuation.
If the suffix has a common polynomial **from the cache it receives** at every
reachable prefix result, use `occupiedPolynomialFrom_bind_of_constant` to multiply.
Then `hasseDeriv_two_occupiedPolynomialFrom_bind_of_constant` adds the expected
pairs within each phase and the product of their mean increments. In the
[three-call example](../../VCVioTest/OccupiedPolynomial.lean) the first phase
reads one cell and the second reads both. The cost polynomial is `X²`.
A private coin choosing this program or no reads gives `(1 + X²) / 2` and
a collision bound of one sixteenth for eight replies.

### Correlated phases

`phaseCounts p f` records the distinct increments before and after the cache
handoff. `PhaseCounts.joint` uses a separate variable for each phase.
`phaseCounts_diagonal` recovers the one-variable polynomial. In
`PhaseCounts.pairs` the mixed derivative gives the expected product of the
increments. For example, the [shared read](../../VCVioTest/PhasePolynomial.lean)
makes the costs (1,0) or (2,1) with equal probability. The expected product
is 1, while the product of the means is 3/4.

In Merkle multi-extractability, `Adversary.prefixCounts` splits the actual
`prefixProgram` between the commitment rounds and terminal production of the
opening claims. `prefix_collision_le` bounds collisions in the adversarial
prefix only. Honest verification is outside this count.

### Computing the coefficients of a small program

With executable samplers, `occupiedLawFrom p c` gives a rational distribution with
finite support even when the initial cache has infinitely many entries. Count
distinct queried keys absent from `c`. The raw array may repeat a count, so use
`(occupiedLawFrom p c).prob n` for its total weight.
Use `occupiedMomentFrom` for the binomial moments
and `occupiedTailRatFrom p c q` for the probability of **more than** `q` distinct
new reads. The proofs identify these quantities with the Hasse derivatives at
one and the sum of coefficients above the budget.

For a finite key type, `occupiedCoeffsFrom p c` runs
the lazy random oracle from cache `c` and enumerates its remaining uniform draws
with `FinRatPMF.finRatImpl`. The list starts at degree zero and includes every
degree through the size of the key type. Use `occupiedPolynomialFrom_eq_ofCoeffList`
to recover the polynomial. For large programs, use the symbolic laws above.
Enumerating the branches can take exponential time.

In the [stopping example](../../VCVioTest/OccupiedPolynomial.lean), the reader
skips the third key if the first two replies match. With eight possible replies,
`occupiedCoeffsFrom stopAtMatch ∅` gives `[0, 0, 1 / 8, 7 / 8]`. The expected
number of pairs falls from 3 to 11/4. The proof of the collision bound is one line.

```lean
  prEvent_romImpl_collision_le_of_occupiedMoment stopAtMatch 11 32 (by decide +kernel)
```

A separate check of the final caches gives collision probability 11/32 for both
readers. Stopping makes the bound exact because the skipped read would occur
only after a collision.

### Exact collision probabilities

For one common finite reply type, `prEvent_romImpl_collision_eq_stopped`
uses the second Hasse derivative of `stoppedPolynomial`. The log scan includes
the first colliding address, then ignores subsequent reads. The client itself
can keep running. For the [reader that always queries three keys](../../VCVioTest/OccupiedPolynomial.lean),
the ordinary pair count is 3 and the stopped expectation is 11/4. Dividing by
eight gives the exact probability 11/32.
Use `prEvent_romImpl_collision_eq_of_stoppedMoment` to check this with rational
arithmetic, even for an infinite address type.

## Association-list cache representation

`ListCache.lean` supplies `QueryImpl.ListCache.handler` for an executable association-list
cache. It uses `List.lookup`, so the first occurrence of a key wins even when the initial
list contains duplicates. Hits do not run the underlying draw; misses prepend one binding.
`local_projection` preserves the reply and decoded cache after each query, and
`adaptive_projection` lifts that equality through every adaptive client in any lawful monad.

`Examples/PRFTagReader/CacheRepresentation.lean` closes the named PRF reductions with this
handler and retains their bad-event state through `QueryImpl.extendState`. Its
`PRFTagReader.CachedPRF.preserved_bound` proves the same three-loss bound for the bounded FIFO
experiment, from empty list caches. The equality concerns replies and retained state; it makes
no running-time claim about association-list lookup or the network schedule.

## Independence of a fresh answer

For a query after an adaptive computation, prove that every cache in the support of
the run has no entry for the query. Then
[`RandomOraclePresampling.prEvent_and_query_of_fresh`](../../VCVio/OracleComp/QueryTracking/RandomOracle/Presampling.lean)
factors a joint event on the preceding output and the answer. The answer can have any
predicate on its type, and the initial cache may contain entries for other queries.

## What can a bounded reader observe?

`OracleComp.AgreeOnRestrictions q μ ν` compares two distributions of answer tables on every set of
at most `q` distinct keys. When `ν` is a uniform table, this is `q`-wise independence of `μ`. The
type of an answer can depend on its key. `agreeOnRestrictions_iff_prEvent` states the same with the
probability of given answers.

`OracleComp.ReadsAtMost q p` counts the distinct keys that `p` reads in each supported execution
from an empty cache, for **every** fixed table. Private draws are free. A repeated request appears
again in the ordered log and costs no extra key.

| You have | Use |
|---|---|
| a bound `IsQueryBoundP p (·.isRight = true) q` | `ReadsAtMost.of_isQueryBoundP` |
| a program built from returns, draws and queries | `ReadsAtMost.pure`, `.uniformQuery`, `.hashQuery`, `.map`, `.bind` |
| a continuation that reads a key again, or a budget that depends on the prefix | `ReadsAtMost.bind_of_remaining` |
| no bound, only a small probability of reading more than `q` keys | `AgreeOnRestrictions.overflow` and `.measureETVDist_le_overflow` |

If the tables agree and `p` reads at most `q` keys, `AgreeOnRestrictions.loggedRun` gives equal
joint laws of the output, the ordered log and the final cache. `AgreeOnRestrictions.simulateQ`
gives equal output laws for the program run against the table with no log or cache. The final cache
records the answers seen so far, and neither theorem describes the law of the unseen entries.

The converse holds too: `readRestriction s` reads all of `s`, so `agreeOnRestrictions_iff_loggedRun`
characterizes agreement by adaptive programs. Programs that return a `Bool` are enough
(`agreeOnRestrictions_of_bool`).

The proof fixes one transcript. Its probability depends only on the entries of the table that it
contains (`AgreeOnRestrictions.transcript`), so every event restricted to runs with at most `q` keys
has the same probability under both tables, for any program (`AgreeOnRestrictions.withinBudget`).
Reading more than `q` keys then has the same probability under both (`overflow`), and this
probability bounds the total variation distance of every view of the run.

For an occasional extra read, use
`PRFScheme.prfAdvantage_le_occupiedTail`. It bounds advantage by the sum of
the ideal coefficients above the restriction budget. Compute this sum by
`occupiedTailFrom_eq_rat` on small programs. The
[parity reader](../../VCVioTest/ObservationTail.lean) uses three keys on half
its runs. Its bound is 1/2 and its actual advantage is 1/4.

To compute with a fixed table, use the head-step equations in
[`RandomOracle/TableProjection.lean`](../../VCVio/OracleComp/QueryTracking/RandomOracle/TableProjection.lean).
`fst_map_fixedTableLoggedRun` drops the final cache, and `fst_fst_map_fixedTableLoggedRun` drops the
log as well.

[`VCVioTest/ObservationBind.lean`](../../VCVioTest/ObservationBind.lean) has a program that rereads
a key across a bind, and one that exceeds its budget with probability `1/2` and distinguishes two
tables by `1/4`.

For a PRF, `PRFScheme.isWiseIndependent_iff_prfAdvantage_eq_zero` states the consequence on any
input type, finite or not: the advantage is `0` against every distinguisher that reads at most `q`
distinct inputs exactly when the keyed function is `q`-wise independent. `OracleComp.IsWiseIndependent`
asks for the probability `|R|⁻¹ ^ s.card` of any given values on a set `s` of at most `q` inputs, and
`agreeOnRestrictions_uniformSample_iff` relates it to `AgreeOnRestrictions` on a finite domain.
For a query bound use `ReadsAtMost.of_isQueryBoundP`.
`PRFScheme.prfAdvantage_eq_zero_of_evalDistEq` covers every distinguisher when the keyed function is
a uniform function on a finite domain.

These statements need exact equality. A bound on the distance for each fixed set of keys does not
give the same bound for adaptive programs. In
[`VCVioTest/BoundedObservation.lean`](../../VCVioTest/BoundedObservation.lean) every fixed pair of
cells has total variation distance at most `1/4` from uniform, and a program that chooses its second
cell from the first answer reaches `1/2`.

### Sharing physical replies

`OracleComp.RandomOracleRouting.sharedLens` sends logical request `a` to
`address a` and extracts `field a` from the reply. To check a layout, consider all
projections **together** at each physical address.
`OracleComp.RandomOracleRouting.balanced_iff_agreeOnRestrictions` proves that the
per-address permutation test is necessary and sufficient under finite uniform sampling.
`OracleComp.RandomOracleRouting.Balanced.evalDistEq_run'_shared` then compares the
client outputs under the two lazy oracles, each started with an empty cache.
The physical and logical logs can differ.

For small finite tables, rewrite by
`OracleComp.RandomOracleRouting.balanced_iff_card_filter_eq` and use `decide`.
This counts how many physical replies realize each assignment at each address.
Two names for a single bit pass the test at one key and fail at two.
The same projection at separate addresses passes at two keys.
As a third example, a pair of bits and their parity
can serve any two distinct logical reads from one cell. All three reads reveal the parity
constraint.

## Input Routing and Domain Separation

[`RandomOracle/Routing.lean`](../../VCVio/OracleComp/QueryTracking/RandomOracle/Routing.lean)
proves that injective input encodings preserve the full output measure of every adaptive
client of an initially empty finite random oracle. The eager-table and lazy-cache forms
share the same structural routing operation, `RandomOracleRouting.route` along
`RandomOracleRouting.lens`, which
[`RandomOracle/RoutingLens.lean`](../../VCVio/OracleComp/QueryTracking/RandomOracle/RoutingLens.lean)
defines with only the lens API. Disjoint injective encodings of two domains
use Mathlib's `Function.Injective.sumElim` to discharge the routing condition.

[`Examples/ProgramLogic/RandomOracleRouting.lean`](../../Examples/ProgramLogic/RandomOracleRouting.lean)
shows why the condition matters: comparing distinct Boolean cells accepts with probability
`1/2`, whereas routing both inputs to one target cell accepts with probability `1`.
The ordinary-import tests in
[`VCVioTest/RandomOracleRouting.lean`](../../VCVioTest/RandomOracleRouting.lean)
also cover adaptive and repeated queries, disjoint domains, and structural routing in `Type 1`.
The measure laws use the existing table-sampling API in `Type 0`; arbitrary preloaded caches
require their own consistency condition.

## Instrumentation Pattern: `preInsert` / `postInsert`

Almost every `QueryImpl` wrapper in this directory ultimately bottoms out at the
`preInsert` / `postInsert` combinators in
`VCVio/OracleComp/SimSemantics/QueryImpl/Constructions/Core.lean`:

```
preInsert / postInsert  (generic combinators + bridge theory)
  withTraceBefore / withTrace                         (Tracing/Core.lean)
    withCost                                          (CountingOracle/Core.lean)
      withAddCost                                     (CountingOracle/Core.lean)
        withCounting                                  (CountingOracle/Core.lean)
        withUnitCost                                  (WriterCost.lean)
    withTraceAppendBefore / withTraceAppend           (Tracing/Core.lean)
      withLogging                                     (LoggingOracle/Core.lean)
      appendInputLog                                  (LoggingOracle/Core.lean)
```

Read this top-down before adding a new instrumentation wrapper. The rule of thumb:

- **To charge before delegating**, use `withAddCost` for an additive charge or `withCost` for a multiplicative one. Use `withCounting` for per-index counts and `withUnitCost` for the total.
- **If it's "delegate, then record query+response"**, route it through `withTrace` / `withTraceAppend` / `withLogging` (i.e. through `postInsert`).
- **If the wrapper genuinely needs to inspect external state to decide whether or not to query** (cache-on-hit, seed fallback, budget gate, bad-event gating), write a custom `QueryImpl` — `preInsert` / `postInsert` cannot express this. Existing examples: `withCaching` (`CachingOracle.lean`), `withPregen` (`SeededOracle.lean`), `enforceOracle` (`Enforcement.lean`).

Defining the wrapper through this chain provides structural projection and support equations,
including `proj_simulateQ_*` and `support_proj_simulateQ_*`, plus query-bound transfer. These
equations preserve any observation of the projected program, including its chosen-space measure.

See `docs/agents/oracle-comp.md` for the full table of combinators and the underlying theory.

## Layering

### 1. `AddWriterT`: raw cost semantics

The semantic core is a writer monad whose log records cost.

At this level, the key notions are:

- `AddWriterT.PathwiseCostAtMost`
- `AddWriterT.PathwiseCostAtLeast`
- `Cost[ oa ] = w`
- `Cost[ oa ] ≤ w`
- `Cost[ oa ] ≥ w`

These are **pathwise** statements: they talk about every reachable execution path.

This file also defines the stronger, output-indexed notion:

- `AddWriterT.CostsAs oa f`

This means:

- the cost of `oa` is completely determined by its output
- there is a function `f` such that every reachable run producing `a` has cost `f a`

That is stronger than a pathwise bound. It is useful when exact cost is determined by the final
result, but it is not the default semantic notion.

### 2. `QueryCost`: generic `HasQuery.Program` accounting

`HasQuery.Program spec m α` is the direct-style shape
`[HasQuery spec m] → m α`. This layer evaluates such programs against a
concrete `impl : QueryImpl spec m`, or against the writer-instrumented
implementations `impl.withAddCost` and `impl.withUnitCost`.

It exposes the public API:

- exact weighted cost:
  `QueryCost[ oa in runtime by costFn ] = w`
- weighted upper/lower bounds:
  `QueryCost[ oa in runtime by costFn ] ≤ w`
  `QueryCost[ oa in runtime by costFn ] ≥ w`
- exact / bounded unit-cost query counting:
  `Queries[ oa in runtime ] = n`
  `Queries[ oa in runtime ] ≤ n`
  `Queries[ oa in runtime ] ≥ n`
- expected weighted cost:
  `ExpectedQueryCost[ oa in runtime by costFn using val ]`
- expected unit-cost query count:
  `ExpectedQueries[ oa in runtime ]`

The intended reading is:

- `QueryCost[...]` is the general notion
- `Queries[...]` means the same thing with `costFn := fun _ ↦ 1`

### 3. Completed paths and recording costs

`CostModel.lean` uses the same charge function for `WorstCaseCostBound`, `costDist`
and `expectedCost`. The first quantifies over completed paths. The other two evaluate
the program with a writer. For unit cost pass `fun _ => (1 : ℕ)`.

#### Named measured programs

PolyFun's `PFunctor.FreeM.MeasuredProgram` (`PolyFun/PFunctor/Free/Cost/Measured.lean`) names a
free program, its deterministic answers, an input view and the operation prices. `Realizes`
equates the resulting function with the run. `CostAtMost` bounds the charge of every completed
path on every view. `BudgetedProgram` bundles these proofs for one function. `outer.comp inner`
runs both programs and passes the actual inner result to the outer program. The outer view is
computed without charge from that result. Each operation keeps its view and its price, and the
budget is the inner budget plus the outer budget. `contramap` precomposes only the input view.

Its interface at a view is an `OracleSpec`, and its program is an `OracleComp`, so oracle syntax
builds one directly. `VCVio/OracleComp/QueryTracking/MeasuredProgram.lean` relates it to query
accounting. `queryImpl` gives the answers of a view as a `QueryImpl` into `Id`.
`run_eq_evalWithAnswerFn` states the run as `evalWithAnswerFn`, and
`costAtMost_iff_worstCaseCostBound` states the budget as `WorstCaseCostBound` on every view.
`runAdd_fst_eq_run` and `CostAtMost.runAdd_le` relate the `withAddCost` run of `queryImpl` to the
run and the budget. For singleton-response interfaces, `costAtMost_of_runAdd_le` derives
the all-path budget from that one run. `simulateQ_withAddCost_comp` splits the instrumented run of
a composite into the inner run and the outer run.

These are weighted bounds in the declared order, not complete-execution or expected-cost
composition. Signed weights can cancel earlier charges and a reversed order changes an upper
bound into a lower bound. Idempotent or saturating addition may collapse repeated positive
charges, even in a canonically ordered nonnegative monoid. Operation counts require justified
counting arithmetic and a charge table, such as ordinary natural-number vectors with designated
unit charges. Zero charges and omitted work still need their own interpretation. Pure computation,
view preparation and answer evaluation remain uncharged, and `BudgetedProgram.ofFun` gives every
function a zero-operation program. Naming retains the accounting boundary for review. Naming
alone does not justify it. `Realizes` identifies the returned function, without proving a
step-by-step refinement of other host code. Existential measured programs give no running-time
guarantee. The persistent `lake exe oracle_cost_tests` regression checks the actual composed
output and both vector coordinates, alongside response-dependent query substitution.

`ResourceProfile` separates intrinsic work from capability usage. Its substitution algebra does
not by itself certify implementing handlers; changed-cost/profile refinement remains a separate
obligation. Polynomial time is a statement about a machine that implements the program, with explicit
encodings; see [the complexity design](../design/computational-complexity.md). An instruction profile
does not give one.

### 4. `ToMathlib`: generic probability facts

Expected-cost proofs should avoid hard-coding query semantics when the real theorem is purely
probabilistic.

`ToMathlib/Probability/TailSums.lean` contains the measure-theoretic tail-sum identity for
measurable Nat observables under arbitrary measures. The query-cost layer specializes it:

- `∫⁻ a, T a ∂μ = ∑' i, μ {a | i < T a}` (`MeasureTheory.lintegral_coe_nat_eq_tsum`)
- tail domination implies expectation domination

The writer, runtime, and completed-run expectations respect the chosen cost measurable space and share the
same cost-marginal integral. `CostsAs` gives an output integral under a measurable cost function
and valuation; countable output sums need actual countability and measurable singletons.
Pathwise expectation bounds need a measurable valuation. Upper bounds permit failure; lower
and exact bounds use Mathlib `IsProbabilityMeasure` on the cost marginal. Exact cost needs no
order or monotone valuation. `expectedCost_eq_mul_costMass_of_hasCost` also needs no attachment
and retains successful mass for computations that can fail; the support-based variant handles
valuations constant on reachable costs. Markov bounds observe only the cost marginal. Discarded outputs need no measurable space.

Measurably parameterized cost measures are families accepted by `evalDistKernel`.
`AddWriterT.measurable_expectedCost` certifies their measurable expected valuations. Algebraic
writer tags carry their underlying measurable space through
`ToMathlib/MeasureTheory/MeasurableSpace/TypeTags.lean`.

## Three Cost Notions

There are three distinct notions in the current API.

### Pathwise cost

Use this when the statement is about **all runs**.

Examples:

- encryption uses at most one query
- decryption uses at least zero queries
- signing uses at most `ρ * |Ω|` queries

This is the natural meaning of:

- `QueryCost[...] ≤ w`
- `Queries[...] ≤ n`

### Output-indexed cost

Use this when cost is determined by the final output.

Examples:

- a single Fiat-Shamir signing attempt queries exactly the returned commitment
- a verification procedure always makes a fixed number of queries determined by its output shape

This is expressed by:

- `UsesCostAs`
- `CostsAs`

and is mainly useful as a bridge to exact expected-cost formulas.

### Expected cost

Use this when cost is random and pathwise exact equalities are not the right public theorem.

Examples:

- Fischlin signing has expected query count at most `ρ * |Ω|`
- Fiat-Shamir-with-aborts signing has expected query count equal to a tail sum

This is expressed by:

- `ExpectedQueryCost[...]`
- `ExpectedQueries[...]`

## When To Prove Which Theorem

### Prove exact pathwise cost

Use an exact pathwise theorem when every run really has the same cost.

Examples:

- the Fiat–Shamir verifier uses exactly one query
- `TTransform` encryption uses exactly one query
- the Fischlin verifier uses exactly `ρ` queries

### Prove `UsesCostAs`

Use `UsesCostAs` when cost is a function of the output, and you want an expectation theorem of the
form “expected cost is the expectation of `val ∘ f` over outputs.”

Example:

- one `FiatShamirWithAbort` signing attempt

Do **not** force this notion onto retry loops or search procedures whose cost is not determined by
the final output.

### Prove a pathwise upper bound

Use a pathwise upper bound when branching or retrying changes the cost across runs.

Examples:

- `TTransform.decrypt` uses at most one query
- the with-aborts signer uses at most `maxAttempts` queries
- Fischlin signing uses at most `ρ * |Ω|` queries

These are the right first theorems for search loops, aborting schemes, and stopping-time style
computations.

### Prove expectation via a bridge

After a pathwise bound or a `UsesCostAs` theorem is in place, derive expectation theorems using the
generic bridge lemmas in `QueryCost.lean`.

There are two main patterns:

- `UsesCostAs` gives an exact output-expectation formula
- pathwise bounds give expectation upper/lower bounds

For natural-valued costs, the tail-sum lemmas give sharper expectation theorems.

## Notation Guide

### Weighted cost

```lean
QueryCost[ oa in runtime by costFn ] = w
QueryCost[ oa in runtime by costFn ] ≤ w
QueryCost[ oa in runtime by costFn ] ≥ w
```

### Unit-cost query counting

```lean
Queries[ oa in runtime ] = n
Queries[ oa in runtime ] ≤ n
Queries[ oa in runtime ] ≥ n
```

These are just the weighted statements specialized to `fun _ ↦ 1`.

### Expected weighted cost

```lean
ExpectedQueryCost[ oa in runtime by costFn using val ]
```

The `val` parameter interprets the weighted cost in `ENNReal`. For unit-count expectations, use:

```lean
ExpectedQueries[ oa in runtime ]
```

## Worked Examples

### Weakening a cost bound

Import `Mathlib.Tactic.GRewrite` to rewrite through `AddWriterT.PathwiseCostAtMost` and
`AddWriterT.QueryBoundedAboveBy`. Given `h : a ≤ b`, `grw [h] at hcost` weakens a certificate
with upper bound `a` to one with upper bound `b`. On a goal with upper bound `b`, use
`grw [← h]` to reduce it to the stronger obligation with upper bound `a`. The computation
stays fixed; these are implication rules, so `gcongr` also handles an implication between
the two cost predicates.

`Fischlin/CostAccounting.lean` uses this for early returns and a weighted query charge.
The rule also applies to function-valued cost vectors: `gcongr` leaves the pointwise order goal,
which can be supplied with `exact h`. Normalize equal bounds with `simpa only` when no weakening
is needed.
Lower-bound registrations remain local experiments; use `pathwiseCostAtLeast_mono` or
`queryBoundedBelowBy_mono` explicitly. The
[generalized-relation investigation](../reading/generalized-relation-automation.md) records the
tests and the promotion criteria for additional rules.

### Fiat-Shamir

See `VCVio/CryptoFoundations/FiatShamir/Sigma.lean`.

This is the clean “exact one query” example.

- signing and verification support exact unit-cost statements
- the single-query cost is also a good example of `UsesCostAs`

### Fischlin

See the modules under `VCVio/CryptoFoundations/Fischlin/` (`CostAccounting.lean` for the cost side).

This is the first substantial bounded-cost example.

- verification uses exactly `ρ` queries
- signing uses at most `ρ * |Ω|`
- the weighted theorem layer generalizes the unit-cost one

This file is the best reference for:

- weighted pathwise upper bounds
- expected weighted cost from pathwise bounds

### T-transform and U-transform

See:

- `VCVio/CryptoFoundations/FujisakiOkamoto/TTransform.lean`
- `VCVio/CryptoFoundations/FujisakiOkamoto/UTransform.lean`

These illustrate:

- exact cost theorems for simple FO-style constructions
- upper bounds for branch-sensitive decryption
- weighted multi-query accounting

### Fiat-Shamir with aborts

See:

- `VCVio/CryptoFoundations/FiatShamir/WithAbort/Cost.lean`
- `VCVio/CryptoFoundations/FiatShamir/WithAbort/ExpectedCost.lean`

This is the main stopping-time example.

The key progression is:

1. one attempt has output-determined cost
2. the full retry loop has only a pathwise upper bound
3. expected query count is expressed by a tail sum
4. the tail sum is rewritten semantically in terms of abort-prefix probabilities
5. geometric upper bounds follow from bounds on the one-step abort probability

The retry API measures the proposition-valued `signAttemptAborts` observation and the
Nat query-count marginal. Commitments, private prover states, and responses need no measurable
spaces or attachment instances. Abort-prefix powers and geometric upper bounds permit missing
mass. Exact tail probabilities and finite geometric expectations require
`IsProbabilityMeasure 𝒟[signAttemptAborts ...]`: failure is not a successful abort marker.
The shared conditional-branch API supplies the recurrence and losslessness rules.

These identities describe repeated use of the supplied handler in its monad. A persistent
random-oracle cache is state, not independent resampling; establish its abort bound in the
stateful execution rather than applying a stateless power formula to separately reset attempts.

This is the main reference for:

- tail-sum expectation theorems
- stopping-time style query bounds

## Typeclass Hygiene

The query-tracking files now try to keep theorem signatures narrow.

Preferred pattern:

- put only genuinely shared assumptions in section variable blocks
- localize lawful attachment, `LawfulMonad`, measure semantics, chosen measurable spaces,
  measurability proofs, and cost-marginal probability certificates to the declarations that
  need them; structural cost proofs require no probability interpretation
- if a proof needs extra decidability or classical choice, install it locally with `classical` or
  a local instance

Avoid:

- wide sections followed by repeated `omit ... in`
- theorem statements carrying large blocks of unused typeclass assumptions

## Implementation Pattern

When adding a new example or construction:

1. Prove the pathwise exact/bounded theorem first.
2. If cost is output-determined, add a `UsesCostAs` theorem.
3. Derive expected-cost theorems from those generic bridges.
4. If the cost is natural-valued and behaves like a stopping time, look for a tail-sum theorem
   rather than forcing a coarse worst-case expectation bound.

This keeps the theorem layer mathematically honest and makes the public API easier to read.

## Exact Fischlin signing costs

`VCVio/CryptoFoundations/Fischlin/ExpectedCost.lean` instruments the actual zero-stopping
search with `HasQuery.Program.withUnitCost`, retaining its output, additive counter, and final
random-oracle cache. A duplicate-free list of `n` challenges, initially fresh for every response,
has expected hash calls `∑ j < n, (1 - 2⁻ᵇ)^j`. Public execution equations distinguish fresh
sampling from cache hits: both count a call, while a hit preserves its cached answer.

`ExpectedSigningCost.lean` composes the actual searches at distinct repetition tags and proves
the honest signer's exact expectation `ρ * 2ᵇ * (1 - (1 - 2⁻ᵇ)^|Chal|)`. This includes zero
repetitions and a one-point hash range. The count measures hash calls; prover-local randomness,
response arithmetic, and cache lookup work have separate costs. Ordinary-import consumers in
`VCVioTest/FischlinExpectedCost.lean` also check the joint output/count/cache law for repeated
cached queries with a nonzero answer, where the fresh-search formula's hypotheses do not hold.


## Branch-uniform exact query counts

Import `VCVio.OracleComp.QueryTracking.QueryBound.Exact` for
`OracleComp.QueryBound.ExactQueryCount`. Its constructors certify zero queries for a return
and one query plus a common certified continuation count for a query node. `bind` permits
different intermediate and final result universes; `map` preserves the count.

`VCVio.OracleComp.QueryTracking.QueryBound.Exact.Sequence` provides `fin_mOfFn`, which sums
per-index counts, and `foldlM`, which multiplies a uniform step count by the list length.
Repeated addresses and repeated items retain their separate query charges.

Import `VCVio.OracleComp.QueryTracking.QueryBound.Exact.Cost` to interpret a structural
certificate using `ExactQueryCount.queryCostExactly`. It supplies unit-cost exactness on
reachable results for every interpreter with `Monad`, `LawfulMonad`, `MonadAttach` and
`LawfulMonadAttach`. Source indices and runtime may have independent universes; responses,
returned values and the natural-number writer payload are in `Type`.

`VCVio.OracleComp.QueryTracking.WriterCost.LawfulAttach` supplies the supporting one-way
writer rules. Exactness on support alone does not assert that an execution is reachable.
It also does not imply a structural certificate: a deterministic interpreter can select a
single branch of a program whose other branches perform different numbers of queries.
With an empty response type, even structural counts need not be unique. Use the structural
certificate when every syntactic response branch must have a common count, and the existing
pathwise cost API when reasoning about an interpreter's reachable executions.
