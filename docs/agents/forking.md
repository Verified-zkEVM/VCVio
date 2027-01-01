# Forking Lemmas

Three forking developments live in this repository, beside the black-box rewinding framework of
[`VCVio/CryptoFoundations/Rewinding/`](../../VCVio/CryptoFoundations/Rewinding/). They differ in
what gets pre-sampled and in the shape of the bound they deliver. The coordinate-wise development
proves its bounds in a table model, and its extractor, Figure 11 of Fenzi–Moghaddas–Nguyen, is
also a black-box finder in the rewinding framework (`OracleComp.coordFinder`): its cost is a count
of genuine acceptance-oracle calls, and its guarantees transfer to frozen reruns of a prover. See
[crypto.md](crypto.md) for the surrounding primitive and reduction machinery.

## Which one to reach for

| | Pre-samples | Bound shape | File |
|---|---|---|---|
| **Seeded** (Bellare–Neven) | every oracle answer, into a `QuerySeed` | `acc²/q − acc/h` | [`VCVio/CryptoFoundations/SeededFork.lean`](../../VCVio/CryptoFoundations/SeededFork.lean) |
| **Replay** (cursor-native) | only the forked oracle family | `acc²/q − acc/h` | [`VCVio/CryptoFoundations/ReplayFork.lean`](../../VCVio/CryptoFoundations/ReplayFork.lean) |
| **Coordinate-wise** (table model) | the whole acceptance table | `ε − κ ≤ p`, `κ = ℓ(k−1)/N` | [`VCVio/CryptoFoundations/CoordinateFork.lean`](../../VCVio/CryptoFoundations/CoordinateFork.lean) |
| **Coordinate-wise** (finder) | nothing: a black-box finder | `ε ≤ κ + (1 − κ) p`, `κ = ℓ(k−1)/N` | [`VCVio/CryptoFoundations/CoordinateFork/Finder.lean`](../../VCVio/CryptoFoundations/CoordinateFork/Finder.lean) |
| **Block** (finder, alphabet and threshold per coordinate) | nothing: a black-box finder | `ε ≤ κ + (1 − κ) p`, `κ = ∑ⱼ (kⱼ−1)/Nⱼ` | [`VCVio/CryptoFoundations/CoordinateFork/BlockFinder.lean`](../../VCVio/CryptoFoundations/CoordinateFork/BlockFinder.lean) |
| **Threshold tree** (Attema–Cramer–Kohl) | nothing: a black-box finder | `ε ≤ κ + (1 − κ) p`, `κ = 1 − ∏(1 − (kᵣ−1)/Nᵣ)` | [`VCVio/CryptoFoundations/Rewinding/ThresholdFinder.lean`](../../VCVio/CryptoFoundations/Rewinding/ThresholdFinder.lean) |

Seeded and replay share a generic core in
[`VCVio/OracleComp/Constructions/Fork/Basic.lean`](../../VCVio/OracleComp/Constructions/Fork/Basic.lean): the
conditional-square step, the fact that completing a retained occurrence resamples the focused
answer as a fresh query, and the collision bound on the two focused answers. Both end in
`ENNReal.mul_tsub_inv_le_sum_sq_sub_div` from
[`ToMathlib/Data/ENNReal/SumSquares.lean`](../../ToMathlib/Data/ENNReal/SumSquares.lean).

**The coordinate-wise table bound uses none of that.** Its loss is affine in the accepting
probability rather than quadratic. No Cauchy–Schwarz step and nothing from `SumSquares` is used.
Fenzi–Moghaddas–Nguyen (eprint 2023/846 §7) obtain this shape with an expected-query oracle
extractor; the present formalization proves all three of its clauses — the output, the success
probability and the expected number of oracle calls — of the paper's own algorithm, against a
fixed acceptance table. Stated as a finder (`OracleComp.isFinder_coordFinder`), the success and
cost clauses transfer to frozen reruns of a prover (`Rewinding.ResetPolicy.finder_bounds`).

## Block forking

`OracleComp.blockFinder` is a generalization of Figure 11 to a challenge `(j : ι) → S j` with an
alphabet `S j` and a threshold `k j` at every coordinate. It draws the neighbours of a uniform
centre at each coordinate without replacement (`Rewinding.blockChildren`, run on
`OracleComp.neighbourPool`), and returns a block star
(`CoordinateWise.IsBlockSpecialSound`): a centre and, at every `j`, `k j - 1` accepted challenges
that differ from it at `j` and nowhere else. `OracleComp.isFinder_blockFinder` gives the finder
contract at error `∑ j, (k j - 1) / |S j|` and cost `1 + ∑ j, (k j - 1)`. The counting lives in
[`ToMathlib/Combinatorics/CoordinateWise.lean`](../../ToMathlib/Combinatorics/CoordinateWise.lean),
whose column counts take an alphabet per coordinate: a column that holds fewer than `k j` accepted
challenges holds at most `k j - 1` of them, and all of its challenges are outside the good set
(`CoordinateWise.div_card_filter_le_affine_pi`). The bounds for one alphabet and one threshold are
its constant case, and so is the loop: `OracleComp.coordFinder k` is the block finder at one
alphabet and the constant threshold `k`, `OracleComp.blockForkOpAt_const` identifies the block loop
with `coordForkOpAt`, and the success and cost results of `coordForkOp` and the contract
`OracleComp.isFinder_coordFinder` are derived from the block ones. A call site with one alphabet
names it, as in `blockFinder (S := fun _ => S)`, since Lean does not infer a constant family.
At width one, `blockChildren` is the step of the threshold round of Attema–Cramer–Kohl after its
first draw: the threshold round draws the centre from its pool by index and then runs the block step
on the rest of the pool (`Rewinding.thresholdChildren_eq_blockChildren`). The block finder instead
draws its centre uniformly from the whole challenge space and takes its pools from `neighbourPool`,
so no theorem identifies the laws of `blockFinder (ι := Fin 1)` and the threshold finder.

The block finder, `coordFinder` and `blockChildStep` are computable given a computable sampler of
the challenges. `blockChildren` runs the coordinates with `FinEnum.mPi`, in the order of the
`[FinEnum ι]` instance, and `OracleComp.altPool` lists each alphabet in the order of its
`[FinEnum (S j)]` instance. A theorem takes `[Fintype ι]` or `[∀ j, Fintype (S j)]` beside these
only when its statement has a sum, a product or a cardinality over that type: the `Fintype`
instance a `FinEnum` instance gives is not definitionally the caller's own, so a statement over it
would not match a caller's `∑` or `Fintype.card`. The table loops `blockForkOpAt` and
`coordForkOpAt` sequence with the same instances, which is what the program equalities
`runFinder_blockFinder` and `blockForkOpAt_const` need; they stay noncomputable through
`drawUntil`. The sampler for the whole challenge is an argument: `FinEnum.SampleableType` supplies
a computable one for a nonempty dependent product through `Pi.finEnum`, and
`SampleableType.piOfFintype` a noncomputable one from `Fintype` alone.

### Probabilistic children

In a multi-round finder the child of a challenge is itself a randomized search over the later
rounds. `OracleComp.blockChildStep child k` draws a uniform centre and runs `Rewinding.blockChildren`
with children `child c : ProbComp (Option W × ℕ)` that report a result and a cost.
`OracleComp.prEvent_child_le_blockChildStep` is its success clause: if a uniformly drawn child
succeeds with probability `ε`, the step succeeds with a probability `p` such that
`ε ≤ κ + (1 - κ) p`, at the same `κ = ∑ j, (k j - 1) / |S j|` as the acceptance-oracle finder.
The proof draws every child in advance: with probabilistic children the block step has the law of
the step run on a table of independent results of all children
(`Rewinding.blockChildren_eager_table`, in
[`Rewinding/BlockEager.lean`](../../VCVio/CryptoFoundations/Rewinding/BlockEager.lean)), so the
counting bound holds for every table and the success clause is its expectation. The eager form
needs the marginals of `FinEnum.mPi` along disjoint lists of indices (`FinEnum.mPi_map_lists`, in
[`OracleComp/EvalDist/PiSampling.lean`](../../VCVio/OracleComp/EvalDist/PiSampling.lean)).
`OracleComp.expectedCalls_blockChildStep_le` is the cost clause: the step costs at most
`1 + ∑ j, (k j - 1)` times the children's average expected cost. On a table, the step costs the
centre's entry and, if it succeeds, the expected weight of every pool's draws
(`Rewinding.expectedCalls_blockChildren_table`). Each accepted centre's draws at coordinate `j` are
bounded by `ProbComp.drawWeight_le_split`, and summing over the centres is the weighted column
count `CoordinateWise.sum_accept_column_weight_le`, so the draws of all accepted centres at `j`
inspect at most `k j - 1` times the total weight (`OracleComp.sum_drawWeight_neighbourPool_le`).

### The multi-round block finder

`OracleComp.blockTreeFinder n ι S k` recurses on `n` rounds, each a block with coordinates `ι r`,
alphabets `S r i` and thresholds `k r i`. Every round draws a uniform centre and runs
`Rewinding.blockChildren` with the finder on the later rounds as the child, and a node has the
centre and its collected neighbours as children, `blockArity (k r) = ∑ j, (k r j - 1) + 1` in all.
`OracleComp.isTreeFinder_blockTreeFinder` is its tree-finder contract: block stars at every node
(`OracleComp.blockNodeOk`), error `1 - ∏ r, (1 - κ r)` (`OracleComp.blockTreeError`, at most
`∑ r, κ r` by `OracleComp.blockTreeError_le_sum`) for the round errors `κ r`, and cost
`∏ r, blockArity (k r)`. One round of the counted finder
is the block step with probabilistic children (`OracleComp.runFinder_blockTreeFinder_succ`), so the
induction uses the success and cost clauses above. The finder takes `[∀ r, FinEnum (ι r)]` and
`[∀ r i, FinEnum (S r i)]`: the children of a node are listed in the order of the coordinates'
`FinEnum` instance (`OracleComp.blockChildList`), and it is computable given computable samplers of
the challenges. It draws its centres uniformly over the challenges rather than by index into a
pool.

## Quadratic forks: seeded vs replay

Seeding draws a list of answers for each requested family. Replay runs the program
once, selects a call from its output, and completes the residual at that call a second time.
All queries before the cut are shared. Queries from the cut onward, including ambient
randomness, run again. The Fiat–Shamir consumer in
[`VCVio/CryptoFoundations/FiatShamir/Sigma/Fork.lean`](../../VCVio/CryptoFoundations/FiatShamir/Sigma/Fork.lean)
uses replay. A Hoare-triple wrapper for the seeded form is in
[`VCVio/ProgramLogic/SeededFork.lean`](../../VCVio/ProgramLogic/SeededFork.lean).

Replay's shared prefix is intrinsic: `PFunctor.FreeM.Cursor.ForkView` bundles one occurrence
context with two completions, so the prefix cannot drift — it is a field of the type both
completions are indexed by. Its one side condition, `PathCfReachable`, says that whenever the
selector fires it names a query the run actually made.

The executable locator counts down to the chosen call. `contextFork_eq_forkBy` identifies
the entire classified program with PolyFun's stopping-rule fork, including the case of
a missing call. `contextFork_success_paths` retains the common cursor. The additive
bound `sum_sq_prEvent_le_contextFork` needs only a cap on the mass of each answer at that
call. For uniform answers the cap is the reciprocal of the answer count.

For an arbitrary answer law, `sum_sq_prEvent_le_contextFork_add_viewCollision`
retains the probability that the two answers agree and both outputs select that
occurrence. `prEvent_contextForkViewCollision_eq_replyAgreement` identifies each
such probability with PolyFun's `replyAgreement`. Reachability excludes pairs
of leaves from the event. With one always-selected query of bias three quarters,
the agreement probability is five eighths, below the cap of three quarters.

For Fiat–Shamir, `runTrace_target_eq_of_mem_contextFork` pulls the fork back through the
final verification map. At the challenge cursor, the simulator has already chosen the cache
miss. Its two completions agree on the log through that miss, hence on the selected target.
For callers starting with two logs, `runTrace_queryLog_take_eq` recovers a cursor from
their shared prefix.

For fixed indices, `map_locateAndForkAt_eq_forkUntil` transports observations that
reject an absent call. The pair event has this property by reachability. The guarded
event has it unconditionally because a terminal fork cannot diverge.
`wpFold_lintegral_forkBy_eq_forkUntil` then identifies its probability with the
corresponding component of the dynamically selected fork.

### What a replay must retain

[`loggedFork`](../../VCVio/CryptoFoundations/ReplayFork/Logged.lean) logs the first run.
When the selector names a call, it puts every answer strictly before that occurrence into
per-position queues. It then runs the same program from the root. Logging sits inside
`seededOracle`, so the second log includes supplied answers. The selected request and the
remaining suffix use live calls. A missing selection or occurrence ends the experiment
after one run. A collision still executes the whole suffix.

`loggedFork_eq_contextFork` proves equality of oracle computations through PolyFun's
`forkByTrace_eq_forkBy`. It preserves support and live query bounds before choosing an
answer law. `contextFork_map` projects both outputs when the selector factors through the
projection.

In [the core replay API](../../VCVio/CryptoFoundations/ReplayFork.lean),
`classifyFork` applies PolyFun's `selectedPair`. The identity `contextFork_fold`
computes success under any answer measure as a sum of `replayValue` terms. Each
multiplies conditional continuation values at different replies under a shared
prefix. A missing occurrence contributes zero. Both the equal-answer and atom-cap
bounds use this identity. Only the bounds require selector reachability.

The [three-bit regression](../../VCVioTest/Forking/ReplaySeparation.lean) makes one
private draw, one public challenge and one more private draw. Its public output is the
challenge and the selection bit. Selecting on the first private bit or on the last one
gives the same output law for every stateless interpretation. With fair bits the two
fresh replay probabilities are 1/4 and 1/8. Reusing the private tape gives 1/4 in both
cases. The regression proves that even the full one-run interpretation together
with that fixed-tape probability cannot determine fresh success. The full typed
request trace includes the private draws and distinguishes their order.

## Coordinate-wise forking

The setting is a challenge *vector* `c : ι → S` rather than a single challenge. A set of challenges
is coordinate-wise `k`-special sound when some central vector has, in every coordinate, `k − 1`
neighbours differing from it in that coordinate and only there — and the set has exactly
`ℓ(k−1)+1` members. That is `SS(S, ℓ, k)` of the paper, formalized in
[`ToMathlib/Combinatorics/CoordinateWise.lean`](../../ToMathlib/Combinatorics/CoordinateWise.lean):

```lean
def IsCoordSpecialSound (k : ℕ) (X : Finset (ι → S)) : Prop :=
  HasCoordNeighbours k X ∧ X.card = Fintype.card ι * (k - 1) + 1
```

The cardinality is not an extra assumption pulling its weight: `le_card_of_hasCoordNeighbours`
shows the neighbour condition already forces it as a lower bound, because a vector differing from
the centre in only one coordinate determines that coordinate.

### The organizing idea: acceptance tables

The local computation samples an entire table and `c₀`, then selects `k − 1` accepting neighbours
per coordinate. It succeeds exactly when `c₀` accepts and every column of `c₀` holds at least `k`
accepting values. Success is therefore a deterministic predicate on `c₀` given the *acceptance table*
`ρ : (ι → S) → Bool`, and the table-model probability calculation collapses to a counting inequality
(`sub_div_le_div_card_filter`) with no probability monad in sight.

In this model, randomized behavior is represented by a distribution over complete tables, and the
*Averaging* section of
[`CoordinateFork.lean`](../../VCVio/CryptoFoundations/CoordinateFork.lean) averages the counting
bound over an *arbitrary* such distribution:

```lean
theorem sub_div_le_lintegral_card_goodSet [Nonempty S] (D : m ((ι → S) → Bool)) (k : ℕ)
    [IsProbabilityMeasure 𝒟[D]] :
    acceptRatio D - (Fintype.card ι : ℝ≥0∞) * (k - 1 : ℕ) / Fintype.card S ≤ forkSuccOf k D
```

It is stated for a general monad, since nothing in the averaging argument is specific to
`ProbComp`. Only the marginals of `D` appear on the left, so no independence hypothesis is needed.
Note the converse is *not* true: `forkSuccOf k D` depends on all of `D`, so fixing a particular
coupling of the table entries is a modelling decision about the extractor's randomness, not a
theorem. The test file
[`VCVioTest/Forking/CoordinateFork.lean`](../../VCVioTest/Forking/CoordinateFork.lean) exhibits two
couplings with equal marginals and different `forkSuccOf`.

### Transcripts

The core is `Bool`-valued, but the paper's extractor outputs *pairs* `(cᵢ, yᵢ)`. That is a layer on
top rather than a generalization: a response table `τ : (ι → S) → Y` and a verifier
`V : (ι → S) → Y → Bool` induce the acceptance table `fun c => V c (τ c)`, so `coordForkT` is
`coordFork` composed with `acceptTable`, `coordFork_acceptTable` exhibits the two as the same
computation up to relabelling, and `sub_div_le_prEvent_goodTranscripts_coordForkT` carries the
bound over to `GoodTranscripts` — `ℓ(k-1)+1` accepting transcripts whose challenges are
`SS(S, ℓ, k)`. The `ToMathlib` counting core never sees `Y`.

### Fixed-statement extraction

[`VCVio/CryptoFoundations/CoordinateFork/SpecialSoundness.lean`](../../VCVio/CryptoFoundations/CoordinateFork/SpecialSoundness.lean)
states the fixed-statement, extensional clause of Definition 2.29 against a `SigmaProtocol` whose
challenge type is `ι → S`:

```lean
def CoordSpeciallySoundAt
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState (ι → S) Resp rel) (k : ℕ)
    (ext : Stmt → Commit → Finset ((ι → S) × Resp) → ProbComp Wit) (x : Stmt) : Prop :=
  ∀ pc T, (∀ p ∈ T, σ.verify x pc p.1 p.2 = true) →
    IsCoordSpecialSound k (T.image Prod.fst) → ∀ w ∈ support (ext x pc T), rel x w = true
```

The extractor is a **parameter**, not a field: `SigmaProtocol.extract` is hardwired to arity two, so
a `k`-ary extractor cannot be one. `HVZK` takes `simTranscript` as a parameter for the same reason.
`coordSpeciallySoundAt_two_of_speciallySoundAt` is the bridge back for extractors that do factor
through a pair.

[`CoordinateFork/Extraction.lean`](../../VCVio/CryptoFoundations/CoordinateFork/Extraction.lean)
composes that with the fork to give **the table-model form of Lemma 2.31 at `μ = 1`**: the prover
enters as a distribution of response tables, not as a rewound prover (see
[Against a rewound prover](#against-a-rewound-prover)). The extractor it names is
`coordExtractOp`: run Figure 11 carrying the prover's responses (`OracleComp.coordForkOpT`), then
hand the accepting transcripts to `ext`. All three of Lemma 7.1's clauses are about that one
computation —

* `OracleComp.coordForkOpT_success`: the fork produced `ℓ(k−1)+1` verifier-accepting transcripts
  whose challenges form an `SS(S, ℓ, k)` set;
* `sub_div_le_prEvent_extracted_coordExtractOp`: the event `Extracted rel x` — *a valid witness was
  returned* — has probability at least `ε − ℓ(k−1)/|S|`. Aborting runs fail that event, so it is
  not a termination bound;
* `lintegral_cost_coordExtractOp_le`: at most `1 + ℓ(k−1)` table lookups in expectation.

`coordExtract` over the total-lookup core `coordForkT` is kept alongside: the counting argument is
proved about the core, and the averaging over the prover's first message is stated through it.
`coordExtractCommit` does that averaging — the prover samples a pair `(pc, τ)`, a commitment
together with the response table its now-fixed coins commit it to, and
`sub_div_le_prEvent_extracted_coordExtractCommit` gives the same bound with `ε` read off the whole
experiment (`verifyProb`). The loss is unchanged, because averaging a pointwise bound over the
first message costs nothing.

A full Definition 2.28/2.31 result would additionally need the security-parameter experiment, the
joint bad event, an oracle-query cost semantics, and an expected-polynomial-time proof.

### Realizing a table by an adversary

[`CoordinateFork/Realizability.lean`](../../VCVio/CryptoFoundations/CoordinateFork/Realizability.lean)
closes the gap between "a distribution of response tables" and "an adversary". For
`A : (ι → S) → ProbComp Y`, `indepTable A := Fintype.mPi A` pre-samples **independent** randomness
at every challenge, and

```lean
theorem acceptRatio_acceptTable_indepTable (V) (A) :
    acceptRatio (acceptTable V (indepTable A)) = advSucc V A
```

identifies the accepting ratio the table bound consumes with `ε_V(A)`, the adversary's own success
probability on a uniform challenge. The transfer is cheap precisely because
`le_lintegral_card_goodSet` reads only the *marginals* of the table distribution, so realizing some
distribution with the adversary's marginals is all it needs. No side condition appears: a
`ProbComp` always carries full mass (`OracleComp.prEvent_true_eq_one`), so the hypothesis the
general marginal lemma requires is automatic.

**`indepTable` is not a rewound prover, and the file does not claim it is.** A prover holding one
coin tape answers two challenges with values that share those coins; `Fintype.mPi` gives the two
answers independent coins. The two constructions agree on every single-challenge marginal and
differ on the joint law — an adversary in
[`VCVioTest/Forking/CoordinateFork.lean`](../../VCVioTest/Forking/CoordinateFork.lean) ignores its
challenge and returns one fair bit, and two challenges accept together with probability `1/2` under
a shared tape against `1/4` here. Only the marginals feed the transfer above, which is why the
transfer holds and why it licenses nothing about rewinding.

The independent-product machinery underneath is generic and lives below the crypto layer:
[`VCVio/EvalDist/IndepProduct.lean`](../../VCVio/EvalDist/IndepProduct.lean) gives `Fin.mOfFn` and
`Fintype.mPi` their joint events (`prEvent_forall_coord_mPi`) and coordinate marginals, and
[`VCVio/EvalDist/IndepProductMeasure.lean`](../../VCVio/EvalDist/IndepProductMeasure.lean)
identifies their denotation with Mathlib's `Measure.pi`. The marginal is an equality only under a
full-mass hypothesis; `prEvent_coord_mOfFn_le` is what survives without it, and a negative control
in the test file shows the difference is real.

### What is and is not proved

Lemma 7.1 is a three-conjunct existential over *an oracle algorithm with oracle access to the
adversary*. Against a fixed acceptance table all three conjuncts are proved, of the paper's own
algorithm, and `OracleComp.isFinder_coordFinder` packages them as the black-box finder contract:

| Clause | Status | Theorem |
|---|---|---|
| output structure | proved | `coordForkOp_success`, `coordForkOpT_success` |
| success probability | proved, affine | `sub_div_le_prEvent_isSome_coordForkOp`, `CoordinateWise.div_card_filter_le_affine` |
| expected oracle calls | proved | `lintegral_cost_coordForkOp_le`, with `OracleComp.runFinder_coordFinder` |

A fixed acceptance table is the setting §7.1 needs: its own analysis reasons about
`Xᵢ = |{x ∈ S : V (C x) (A (C x))}|` and uses `Pr[V = 1 ∣ Xᵢ = l] = l/N`, and both presuppose that
`A` is a *function* of the challenge, so that "how many values of coordinate `i` would have been
accepted" is well defined at all. Such an `A` is exactly a response table.

What is **not** covered:

- **No transcript extraction against a rewound prover.** The finder's calls are genuine
  acceptance-oracle calls (`OracleComp.runFinder_coordFinder` identifies them with the loop's
  lookups), and frozen reruns carry its success and cost to a prover. Recovering the prover's
  *responses* on the found challenges is `Rewinding.recover`, which is generic in the finder and
  is not specialized here; see *Against a rewound prover* below.
- **No security parameter.** `CoordSpeciallySoundAt` is the extensional, fixed-statement clause of
  Definition 2.29 — no polynomial-time requirement, no joint bad event, no asymptotics. So this is
  not Definition 2.28.
- **`indepTable` is not a rewind coupling**, as above.
- **Multi-round is deferred**, see below.

One place the formalization is *stronger* than the source. FMN's union bound reads
`Pr[Γ=1] − Σᵢ Σⱼ j/N`, dropping the weights `Pr[Xᵢ = j]`; as printed that sums to `ℓk(k−1)/2N`,
which does not give the claimed `ℓ(k−1)/N` for `k > 2`. Keeping the weights does, since
`Σⱼ Pr[Xᵢ = j]·(j/N) ≤ (k−1)/N`, and that is what `CoordinateWise.sub_div_le_div_card_filter`
proves. The Lean statement is the paper's; the proof repairs the printed step.

### The resampling loop

`coordForkCore` in [`CoordinateFork.lean`](../../VCVio/CryptoFoundations/CoordinateFork.lean) is a
*total lookup*: it reads a whole column and keeps the first `k − 1` accepting values in enumeration
order. That is not what Figure 11 does. `coordForkOp` is:

```lean
noncomputable def coordForkOpAt (k : ℕ) (ρ : (ι → S) → Bool) (c₀ : ι → S) :
    ProbComp (Option (Finset (ι → S)) × ℕ) :=
  if ρ c₀ then do
    let d ← FinEnum.mPi (coordDraws k ρ c₀)
    let cost : ℕ := 1 + ∑ j, (d j).length
    if ∀ j, ((d j).filter fun x => ρ (Function.update c₀ j x)).length = k - 1 then
      return (some (coordFamily c₀ (collected ρ c₀ d)), cost)
    else return (none, cost)
  else return (none, 1)
```

The two agree on everything the bound sees. `prEvent_isSome_coordForkOp` proves the loop succeeds
with exactly the core's probability — which column order it happened to draw is irrelevant, because
it stops only on success or on exhaustion (`countP_of_mem_support_drawUntil` is what pins that
down) — and `coordForkOp_success` proves a successful run returns a coordinate-wise `k`-special
sound set of accepting challenges. The core reaches that conclusion through `coordFamily_success`,
which asks only for `k − 1` accepting replacements per coordinate and does not care which ones. The
loop reaches it as the constant case of the block loop: `coordForkOpAt_success` rewrites with
`blockForkOpAt_const` and reads `blockForkOpAt_success`, whose output is a block star by
`CoordinateWise.isBlockSpecialSound_neighbourFamily`.

`coordForkOpT` is the same loop carrying the prover's responses, so its output clause is about
*transcripts*; it is what `CoordinateFork/Extraction.lean` names as the extractor.

The cost clause is `lintegral_cost_coordForkOp_le`: the loop looks at one table entry for the
sampled challenge and, averaged over that challenge, at most `k − 1` more per coordinate. Its
counting step is `CoordinateWise.card_mul_sum_div_columnCount_le` — give every accepting challenge
weight `w` divided by its own column count, and each column contributes at most `w` whatever its
count, because a column with `l` accepting values gives each of them `w / l`. At `w = (k−1)|S|` the
weight is exactly the expected number of draws that coordinate's resampling makes.

`coordForkOpW` is the same loop with each entry examined *charged* `Γ` rather than counted, and
`lintegral_weight_coordForkOpW_le` bounds the expected charge by `(1 + ℓ(k−1))` times the average
charge of one entry. That is the form the multi-round recursion consumes.

### As a black-box finder

[`CoordinateFork/Finder.lean`](../../VCVio/CryptoFoundations/CoordinateFork/Finder.lean) states
Figure 11 against the Boolean acceptance oracle of the rewinding framework. `coordFinder k` draws
`c₀`, asks the oracle about it, and collects each coordinate's `k − 1` accepting neighbours with
`Rewinding.collectChildren`, the threshold finder's draw-without-replacement loop.
`runFinder_coordFinder` proves that, against any fixed acceptance function, the finder's output and
its count of oracle calls have exactly the law of `coordForkOp`, so every lookup above is an oracle
call. `isFinder_coordFinder` then states the contract `Rewinding.IsFinder`:

* every returned set is coordinate-wise `k`-special sound and accepting;
* success is affine, `ε ≤ κ + (1 − κ) p` with `κ = ℓ(k−1)/N`
  (`CoordinateWise.div_card_filter_le_affine`). This is stronger than the paper's `ε − κ ≤ p`: a
  sparse column contributes at most `k − 1` accepting challenges and all `N` of its challenges lie
  outside the successful set, so the sparse columns are charged against the complement of the
  successful set;
* at most `1 + ℓ(k−1)` oracle calls in expectation, rejected calls included.

`IsFinder` is the contract `Rewinding.IsTreeFinder` specializes; the threshold finder of
Attema–Cramer–Kohl returns trees of challenge vectors, and this one returns stars. On one round the
two agree in error and cost; on `ℓ` coordinates the threshold finder's error
`1 − (1 − (k−1)/N)^ℓ` is smaller, at a cost of `k^ℓ` calls against `1 + ℓ(k−1)`.

### Multi-round, and §8.1: deferred

§7.2's `μ`-round recursion and §8.1's abstract sampling game are **not** in this development. They
exist, finished, on `dtumad/coordinate-fork-multiround`, and land separately. What they contain,
so that nobody re-derives it:

- The multi-round fork and its weighted variant recurse Figure 11 over `μ` rounds, with the
  success clause
  `ε − μℓ(k−1)/N`, an output clause producing a level-`μ` challenge tree
  (`ToMathlib/Combinatorics/ChallengeTree.lean` is its combinatorial projection, kept here), and a
  weighted bound `(1 + ℓ(k−1))^μ`. That last one is the paper's `(ℓ(k−1)+1)^μ`, and it comes from
  the weighted single-round bound plus the tower property — **not** from Wald's identity, which is
  what one expects to need and does not.
- It is nonetheless a **charge on an eagerly pre-sampled table**, not an oracle-query count.
  The weighted variant runs a recursive extraction at *every* first challenge through `Fintype.mPi` and
  returns only the charges of the entries the outer fork selects; at `ℓ = 1`, four challenge
  values, depth two and an always-rejecting table, the eager recursion performs sixteen base-level
  calls while the returned charge is one. Identifying the charge with the paper's query count needs
  a lazy extractor and a joint output/cost correspondence, and that is the reason the multi-round
  material is not being landed as "Lemma 7.2".
- Worth recording: FMN's own Lemma 7.2 derives `(ℓ(k−1)+1)^μ` by multiplying two expectations in
  one sentence, with no justification. The formalized bound is about a different object than the
  paper's, but it is *proved*, where the paper's is asserted.
- §8.1's sampling game proves both halves of Lemma 8.1 and, unlike the paper, without the
  `N/(N−k+1)` factor that FMN import from Attema–Fehr–Klooß — that factor is `≥ 1`, so dropping it
  strengthens the bound, and what remains follows from §7's own column counting.

### Draw counts

The inner loop of FMN's Figure 11 resamples one challenge coordinate *without replacement* until
`k − 1` further accepting values are found, or the coordinate is exhausted.
[`VCVio/OracleComp/Constructions/WithoutReplacement.lean`](../../VCVio/OracleComp/Constructions/WithoutReplacement.lean)
is that loop as a `ProbComp`, and

```lean
theorem lintegral_evalDist_length_drawUntil (accept : S → Bool) (n : ℕ) :
    ∀ (r : ℕ) (l : List S), l.length = n →
      (∫⁻ n, (n : ENNReal) ∂𝒟[List.length <$> drawUntil accept r l])
        = NegHypergeom.expectedDraws n (l.countP accept) r
```

identifies its expected number of draws with the negative hypergeometric recursion in
[`ToMathlib/Probability/NegativeHypergeometric.lean`](../../ToMathlib/Probability/NegativeHypergeometric.lean).
The pool is a `List` rather than a `Finset` so that a draw is an *index*: that keeps the loop in
`ProbComp` with no failure branch and lets it terminate on the pool's length.

Exhaustion needs no separate treatment. The classical closed form `r(M+1)/(G+1)` requires `r ≤ G`,
and below that it is not merely unproved but false — the test file
[`VCVioTest/Forking/WithoutReplacement.lean`](../../VCVioTest/Forking/WithoutReplacement.lean)
exhibits a pool of one where the loop stops after one draw and the formula reads two. What survives is `NegHypergeom.expectedDraws_le`, the same expression as an *upper* bound with
no hypothesis relating `r` to `G`; above the base cases its induction step is still the same
equality. That single inequality covers the finishing and the exhausting case at once, which is
exactly what the paper's `E[Tᵢ] ≤ k − 1` step needs: at `Xᵢ = l < k` the loop drains the coordinate,
and `(k−1)N/l` already exceeds the `N − 1` values available.

Hoare-triple wrappers for these bounds, matching what
[`VCVio/ProgramLogic/SeededFork.lean`](../../VCVio/ProgramLogic/SeededFork.lean) does for the
seeded fork, are deferred with the multi-round material.

Non-vacuity, payload-sensitivity, coupling, boundary, shared-tape and bad-extractor checks live in
[`VCVioTest/Forking/CoordinateFork.lean`](../../VCVioTest/Forking/CoordinateFork.lean) and
[`VCVioTest/Forking/CoordSpecialSoundness.lean`](../../VCVioTest/Forking/CoordSpecialSoundness.lean);
both are built by `lake test`.

## Downstream: ArkLib

[ArkLib](https://github.com/Verified-zkEVM/ArkLib) is a *downstream* consumer — its `lakefile.toml`
pins an earlier VCVio release — so anything the coordinate-wise material is to be used for has to be
shaped for export, not imported back. A survey
of it in August 2026 found the following; none of it is acted on here beyond the code shape.

**There is a named consumer waiting.** `ArkLib/Commitments/Functional/Hachi/InnerOuter/Security.lean`
proves the Greyhound/Hachi inner-outer Ajtai commitment's weak binding by reduction to Module-SIS,
and states as its core theorem that *two verified weak openings that differ yield a Module-SIS
witness* — explicitly "independent of how those facts were obtained ...
reused by the CWSS argument for the evaluation protocol, where the two weak openings are
reconstructed from special-soundness transcripts". ArkLib's own notes list the other half as an open
gap. Its openings carry one challenge per block, so the instantiation is `ι` the block index, `S`
the challenge set, `k = 2`.

That is why `IsCoordSpecialSoundTranscripts` mentions only a `Bool`-valued verifier, and why
`IsCoordSpecialSoundTranscripts.exists_pair` exists: the pair *is* the reduction's input. Two
things such an instantiation would still need are recorded in
[`CoordinateFork/SpecialSoundness.lean`](../../VCVio/CryptoFoundations/CoordinateFork/SpecialSoundness.lean)
— a `Fintype`/`SampleableType` on the challenge set (which must be the set actually sampled from,
so that `|S|` in the `ℓ(k−1)/|S|` loss is the right number), and a conversion at the `ℝ≥0∞` / `ℝ≥0`
boundary.

**ArkLib's rewinding layer is empty**, so none of this duplicates work there.
`OracleReduction/Security/SpecialSoundness.lean` is an arity-tree skeleton and data scaffolding with
no soundness predicate and no extractor; `Security/Rewinding.lean` is a stub. Its arity-tree data is
the natural meeting point for the challenge trees of
[`ChallengeTree.lean`](../../ToMathlib/Combinatorics/ChallengeTree.lean). What ArkLib does have is
the *straightline* side — completeness, soundness and knowledge soundness against straightline
extractors, round-by-round soundness with state functions, and state-restoration soundness — all
with `ℝ≥0` errors.

**Two upstreaming backlogs point here.** `ArkLib/ToVCVio/` is a handful of small `OracleComp` /
`EvalDist` / `SubSpec` / `simulateQ` / `Vector.mapM` support lemmas, sorry-free, staged by name for
this repo. `ArkLib/Data/Probability/Instances.lean` carries an explicit to-do to move most of its
contents here; its uniform-splitting and marginalization theorems overlap
[`EvalDist/IndepProduct.lean`](../../VCVio/EvalDist/IndepProduct.lean).

**Lattice overlap, noted only.** ArkLib carries a large, nearly sorry-free cyclotomic-ring library
— `Rq`, Lyubashevsky–Seiler and Micciancio–Young norm bounds, Galois trace, subfield packing,
Module-SIS — overlapping `LatticeCrypto/Ring/`. This repo cannot import ArkLib without a cycle, and
the two libraries serve different ends (FIPS schemes here, proof systems there), so merging them is
a separate question.

## Why §7 introduces its own extractor

Coordinate-wise `k`-special soundness is a special case of Attema–Fehr–Resch's `Γ`-out-of-`C`
special soundness ([AFR23], eprint 2023/818). Their Lemma 5 gives the generic extractor an
expected-query **upper** bound `2 * tᵧ - 1` — linear in `tᵧ`, and the only bound on extraction cost
that paper states in either direction. The local formalization proves that the relevant `tᵧ` is
exponential in `ℓ`, so the hypothesis of their knowledge-soundness theorem, that `tᵧ` is polynomial
in the statement size, fails here and their result does not apply:
[`ToMathlib/Combinatorics/MonotoneStructure.lean`](../../ToMathlib/Combinatorics/MonotoneStructure.lean)
formalizes the bound:

```lean
theorem pow_add_one_le_tValue [Nontrivial S] [Nonempty ι] :
    Fintype.card S ^ (Fintype.card ι - 1) + 1 ≤ tValue (coordStructure 2) (∅ : Finset (ι → S))
```

The argument is pure `Finset` combinatorics with no probability: the slice of challenges fixing one
coordinate contains no `SS(S, ℓ, 2)` set, because two challenges differing only in that coordinate
cannot both lie in it — but adjoining a single challenge off the slice creates one. So every
untaken slice element stays useful, and then one element off the slice is useful again.

This is a statement about the *guarantee*, not about the generic extractor's actual running time:
substituting a lower bound on `tᵧ` into an upper bound on runtime bounds nothing, and neither the
generic extractor nor its cost is formalized here. FMN's §7.3 states the conclusion the stronger
way; the defensible reading, and the one these docstrings take, is that the route through
`Γ`-out-of-`C` special soundness is closed rather than that the generic extractor is slow.

## Against a rewound prover

The rewinding framework supplies the operational account the table model abstracts: a
`Rewinding.ResetPolicy` reruns a prover from the beginning with its private randomness frozen
(`Rewinding/FixedTape.lean`), and `Rewinding.ResetPolicy.finder_bounds` carries any finder's success
and cost bounds to an acceptance oracle implemented by such reruns, with the acceptance rate read
as the prover's honest acceptance probability averaged over challenges (`finder_bounds_honest`).
So `isFinder_coordFinder` already bounds Figure 11 against a real prover.

The last step of extraction is transcript recovery: a finder returns challenges, and a witness
extractor needs the prover's responses on them. `Rewinding.recover` runs any finder against frozen
reruns, caches the output of every run it makes, and hands the extractor the transcripts at the
points of the finder's output (`Rewinding.ResetPolicy.recover_bounds_honest`).
[rewinding.md](rewinding.md) describes it. `CoordinateFork/Extraction.lean` still extracts in the
table model, where the responses are a table.
