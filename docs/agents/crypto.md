# Crypto Primitives and Reductions

For the `LatticeCrypto/` directory layout, scheme entry points, and proof-vs-concrete split,
see [`docs/agents/lattice.md`](lattice.md).

## Crypto Primitive Structures

### Asymmetric encryption (`AsymmEncAlg`)

```lean
structure AsymmEncAlg (m : Type → Type u) [Monad m] (M PK SK C : Type) where
  keygen : m (PK × SK)
  encrypt : (pk : PK) → (msg : M) → m C
  decrypt : (sk : SK) → (c : C) → m (Option M)
```

`TTransform.OW_PCVA_Advantage_le` is the security of the T transform of Fujisaki and Okamoto in the
random oracle model (HHK17, Theorem 3.1). It bounds the OW-PCVA advantage by the OW-CPA advantage of
the named reduction `TTransform.owCpaReduction`, the correctness error `deltaCorrect` and the spread
`gammaSpread`.

### Symmetric encryption (`SymmEncAlg`)

```lean
structure SymmEncAlg (m : Type → Type u) [Monad m] (M K C : Type) where
  keygen : m K
  encrypt : K → M → m C
  decrypt : K → C → m (Option M)
```

### Signatures (`SignatureAlg`)

```lean
structure SignatureAlg (m : Type → Type v) [Monad m] (M PK SK S : Type) where
  keygen : m (PK × SK)
  sign (pk : PK) (sk : SK) (msg : M) : m S
  verify (pk : PK) (msg : M) (σ : S) : m Bool
```

`sigAlg.runWithSigningOracle pk sk oa` runs `oa : OracleComp (spec + (M →ₒ S)) α` with signing
queries answered under `sk` and `spec` queries passed through. It returns the output together
with the log of signed `(message, signature)` pairs. `MacAlg.runWithTaggingOracle` is the MAC
analogue.

For an end-to-end EUF-CMA reduction worked through the framework (Σ-protocol →
Fiat-Shamir transform → managed-RO NMA → replay forking → DLog), see
[`VCVio/Schemes/Schnorr/Signature.lean`](../../VCVio/Schemes/Schnorr/Signature.lean) and the
[Schnorr signature walkthrough](end-to-end-examples.md#schnorr-signature-euf-cma).
The Schnorr-specific σ-protocol facts that feed in live in
[`VCVio/Schemes/Schnorr/SigmaProtocol.lean`](../../VCVio/Schemes/Schnorr/SigmaProtocol.lean).

`AggregateSignatureAlg` extends `SignatureAlg` with `aggregate` and `aggregateVerify` over
key–message lists, the interface of Boneh, Gentry, Lynn and Shacham. Its chosen-key game
(`AggregateSignatureAlg.unforgeableExperiment`, `unforgeableAdvantage`) accepts a valid aggregate
that names the honest key with a message never signed under it; in the random-oracle model,
`UnforgeableAdversary.RomQueryBound` adds a bound on the forgery's length to the hash and signing
budgets. Aggregate BLS (`VCVio/Schemes/BLS/Aggregate/`) instantiates it.
`AggregateSignatureAlg.Synchronized` is the certified-key game for synchronized aggregate
signatures: messages carry a period, the adversary supplies its co-signers' secret keys and places
them before and after the honest key, and a win also requires at most one signing request per
period. It takes the scheme's key derivation as an argument. From empty history that condition is
the single-signer guard `SyncSignatureAlg.AllEpochsFresh` on the request trace
(`allEpochsFresh_emptyHistory_iff_onePerPeriod`). Synchronized Pointcheval–Sanders (`VCVio/Schemes/SynchronizedPS/`) instantiates it.

### Keyed functions and shared oracles

Use `PRFScheme` for a deterministic function of the secret key and input. The ideal handler
caches the answer to a repeated input. `PRFScheme.Ambient` also publishes the public part of
key generation. Its evaluator and adversary see the same sampled table. The ideal candidate
keeps its own cache. Supply the distribution on tables explicitly.

When both a construction and a primitive are public, use
[`Indifferentiability.real` and `ideal`](../../VCVio/CryptoFoundations/Indifferentiability.lean).
The simulator's state persists across requests. Price the simulator's internal calls on the
ideal side and the construction's on the real side. Pick one runtime for each remaining
interface, such as `ProbCompRuntime.rom`.

### Commitment schemes (`CommitmentScheme`)

```lean
structure CommitmentScheme (PP M C D : Type) where
  setup : ProbComp PP
  commit (pp : PP) (m : M) : ProbComp (C × D)
  verify (pp : PP) (m : M) (c : C) (d : D) : Bool
```

Defined in
[`VCVio/CryptoFoundations/CommitmentScheme.lean`](../../VCVio/CryptoFoundations/CommitmentScheme.lean)
together with `PerfectlyCorrect`, `PerfectlyHiding`, `hidingGame`,
`bindingExperiment`, and `extractExperiment`. The standard-model `binding ≤ keyed-CR ≤
birthday` bridge from a `KeyedHashFamily` lives in
[`VCVio/CryptoFoundations/HashCommitment.lean`](../../VCVio/CryptoFoundations/HashCommitment.lean)
as `bindingAdvantage_toCommitment_le_keyedCRAdvantage`.

For an end-to-end ROM proof of binding, extractability, and hiding for the
textbook `Commit(m) = (H(m, s), s)` scheme — exercising `cachingOracle`,
`loggingOracle`, the birthday bound, and identical-until-bad — see
[`Examples/CommitmentScheme.lean`](../../Examples/CommitmentScheme.lean)
and the
[ROM commitment scheme walkthrough](end-to-end-examples.md#rom-commitment-scheme).

### Challenge-verify protocols and sigma protocols (`ChallengeVerifyProtocol`, `SigmaProtocol`)

```lean
structure ChallengeVerifyProtocol (m : Type → Type u)
    (Stmt Wit Commit PrvState Chal Resp : Type) (rel : Stmt → Wit → Bool) where
  commit (stmt : Stmt) (wit : Wit) : m (Commit × PrvState)
  respond (stmt : Stmt) (wit : Wit) (prvState : PrvState) (chal : Chal) : m Resp
  verify (stmt : Stmt) (commit : Commit) (chal : Chal) (resp : Resp) : Bool

structure SigmaProtocol (m : Type → Type u)
    (Stmt Wit Commit PrvState Chal Resp : Type) (rel : Stmt → Wit → Bool)
    extends ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel where
  sim (stmt : Stmt) : m Commit
  extract (chal₁ : Chal) (resp₁ : Resp) (chal₂ : Chal) (resp₂ : Resp) : m Wit
```

`ChallengeVerifyProtocol` is the bare commit-challenge-response interaction; take it when the
extractor is irrelevant. `SigmaProtocol` adds the simulator and extractor as data, so consumers
such as the Fischlin transform and the Fiat-Shamir Σ-layer can run them. Dot notation resolves
through the parent projection, so a `SigmaProtocol` uses the interaction properties directly.

The monad `m` carries the participants' computations: `m := ProbComp` is the usual protocol whose
only randomness is uniform sampling, while a general `m` lets the prover query oracles.
Probability-bearing properties (`PerfectlyComplete`, `HVZK`, `PerfectHVZK`,
`simCommitPredictability`, `simChalUniformGivenCommit`) are stated against the measure semantics
`[EvalDistSemantics m]`: `𝒟[…]` events, `measureETVDist` on the discrete transcript σ-algebra,
`=ᵈ` and `Pr{…}[…]`. Lemmas about them add `[LawfulEvalDistSemantics m]` where they need it;
`perfectHVZK_iff_hvzk_zero`, with `[LawfulMonad m]`, uses it to read `=ᵈ` as equal measures. The
support-bearing `SpeciallySound` uses `[MonadAttach m]`. The Fiat-Shamir and Fischlin
developments instantiate `m := ProbComp`, where the definitions are the ordinary `ProbComp`
statements and need no bridge.
Caveat for oracle-querying provers: the measure semantics of `OracleComp spec` draws a fresh
independent answer per query, so a shared random oracle (equal inputs must get equal answers)
must be interpreted through the caching layer (`OracleSpec.cachingOracle` /
`OracleSpec.withCacheOverlay`) before taking its denotation. `PerfectlyComplete` quantifies over
the verifier's challenge pointwise, so it needs no sampling structure on `m`; at `m := ProbComp`
it is equivalent to the sampled form (`perfectlyComplete_iff_evalDist_uniform_challenge_eq_one`,
directions `PerfectlyComplete.evalDist_uniform_challenge_eq_one` and
`perfectlyComplete_of_evalDist_uniform_challenge_eq_one`). The transcript-facing properties
(`realTranscript`, `HVZK`, `PerfectHVZK`) draw the challenge as `liftM ($ᵗ Chal)` and so ask for
`[SampleableType Chal] [MonadLiftT ProbComp m]`; at `m := ProbComp` that is definitionally the
plain `$ᵗ Chal` (`realTranscript_probComp`). The Fiat-Shamir transform takes the Σ-protocol's
monad `mσ` separately from the signature scheme's monad and only asks for `[MonadLiftT mσ m]`.
`PerfectlyComplete`, `HVZK`, `UniqueResponses`, and `realTranscript` live on
`ChallengeVerifyProtocol`; `SpeciallySound` lives on `SigmaProtocol`, since it consumes `extract`.

Every `ProbComp`-valued `ChallengeVerifyProtocol` coerces to `IdenSchemeWithAbort` via
`toIdenSchemeWithAbort` (wraps `respond` with `some`).

### Identification scheme with aborts (`IdenSchemeWithAbort`)

```lean
structure IdenSchemeWithAbort
    (Stmt Wit Commit PrvState Chal Resp : Type) (rel : Stmt → Wit → Bool) where
  commit (stmt : Stmt) (wit : Wit) : ProbComp (Commit × PrvState)
  respond (stmt : Stmt) (wit : Wit) (prvState : PrvState) (chal : Chal) :
    ProbComp (Option Resp)
  verify (stmt : Stmt) (commit : Commit) (chal : Chal) (resp : Resp) : Bool
```

The key difference from `SigmaProtocol` is that `respond` returns `Option Resp` (abort on `none`).
Unlike `ChallengeVerifyProtocol`, it is stated over `ProbComp` only. Used by ML-DSA and the
Fiat-Shamir with Aborts transform.

### Key difference: monad-parametric algorithm surfaces

- `SymmEncAlg`, `AsymmEncAlg`, `SignatureAlg`, `ChallengeVerifyProtocol` and `SigmaProtocol` are
  plain structures over an abstract monad `m`, taken as their first argument.
- Instantiate them with `ProbComp`, `OracleComp spec`, `OptionT (OracleComp spec)`, or another monad at the security surface that needs those effects.
- For signatures, check the type of the experiment before choosing a monad. The ordinary transcript
  takes `SignatureAlg (OracleComp spec)`. An algorithm in `OptionT (OracleComp spec)` needs
  an explicit interpretation of failure before it can enter this game.
- To let the client continue after rejection, use `SigningView` with an `Option` reply.
  A missing reply, aborting the computation, and returning a fallback signature produce
  different experiments. State which requests count for freshness and for the budget.
- For private evolving signing state see `SignatureAlg.statefulTranscriptExperiment`, built on
  `SignatureAlg.runWithStatefulSigner`, which also returns the final state for a later phase.
  `statefulTranscriptExperiment_const` recovers ordinary signing. Apply the ordinary or strong
  win predicate to the transcript. Both use the log of replies.
  Use `isChargeBound_runWithStatefulSigner` with `Sum.elim c price` to charge the client's
  ambient requests at `c` and each signing request at `price msg`. Prove the price covers
  signing from every state. The transcript theorem `isChargeBound_statefulTranscriptExperiment`
  adds the key generation and verification budgets.
- Probability and failure semantics are supplied by the surrounding experiment or semantic class, not by parent classes on the algorithm structure.

### Instantiation pattern

```lean
@[simps!] def myAlg : AsymmEncAlg ProbComp M PK SK C where
  keygen := do ...
  encrypt pk msg := do ...
  decrypt sk c := do ...
```

## Security Experiments

### Naming

- The adversary type of a notion is `<Notion>Adversary`, as in
  `SignatureAlg.UnforgeableAdversary`. Inside a namespace named after the notion it is plain
  `Adversary`, as in `SIS.Adversary`.
- A notion has one token, used in every name that refers to it: uppercase in types and lowercase
  in definitions and lemmas (`UnforgeableAdversary`, `unforgeableExperiment`,
  `unforgeableAdvantage`). An underscore acronym keeps its capitals everywhere (`IND_CPA_Game`,
  `IND_CPA_Advantage`).
- An experiment is a program, for example of type `OracleComp spec Bool`, not a measure, and its
  name ends in `Experiment`. When a notion has several worlds, the world word comes first:
  `prfRealExperiment` and `prfIdealExperiment`. The world words are Real and Ideal, with Random
  in place of Ideal for a real-or-random notion (`ddhRandomExperiment`).
- `<notion>Game` is the hidden-bit experiment, which samples a fair bit and returns whether the
  adversary guessed it, as in `CommitmentScheme.hidingGame`.
- Inside a namespace named after the notion, the experiment is plain `experiment` and the
  hidden-bit game plain `game`, as in `SIS.experiment` and `NoisyLearning.game`.
- Hybrids and intermediate games of a proof are `game0`, `game1`, … or `hybrid…`, declared inside
  the proof's namespace, as in `KEMDEM.hybrid`.
- The advantage is `<notion>Advantage` in the scheme or problem namespace, or plain `advantage`
  inside a namespace named after the notion (`NoisyLearning.advantage`). It is `ℝ≥0∞`-valued.
  When the experiment runs in a generic monad, the advantage takes the runtime and evaluates the
  experiment with `runtime.evalDist`: `SignatureAlg.unforgeableAdvantage runtime adv` is
  `runtime.evalDist (unforgeableExperiment adv) {true}`. A `ProbComp` experiment is evaluated
  with `𝒟[…]`, as in `DiffieHellman.ddhAdvantage`.
- Correctness and completeness experiments are lowercase `correctnessExperiment` and
  `completenessExperiment`, as in `AsymmEncAlg.correctnessExperiment`.

### `BoundedAdversary`

```lean
structure BoundedAdversary {ι : Type u} [DecidableEq ι]
    (spec : OracleSpec ι) (α β : Type u) where
  run : α → OracleComp spec β
  qb : ι → ℕ
  qb_isQueryBound (x : α) : IsPerIndexQueryBound (run x) (qb)
  activeOracles : List ι
  mem_activeOracles_iff (i : ι) : i ∈ activeOracles ↔ qb i ≠ 0
```

### Advantage functions

Every advantage is `ℝ≥0∞`-valued and is a function of the measures `runtime.evalDist` assigns to the
experiments. The advantage of a hidden-bit guessing game is the `Measure.boolBias` of its measure,
`absDiff (μ {true}) (μ {false})`, which for a total game is twice the distance of the success
probability from `1 / 2` (`Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure`). The
advantage of a distinguisher between two worlds is the `Measure.boolDist` of their measures,
`absDiff (μ {true}) (ν {true})`. A search or forgery advantage is a success probability
`runtime.evalDist exp {true}`, which is `𝒟[exp] {true}` for `ProbComp`. `ENNReal.absDiff` is the
extended distance on `ℝ≥0∞` (`ENNReal.absDiff_eq_edist`), so neither direction of the gap is
lost to truncation; `Measure.toReal_boolDist` and
`Measure.toReal_boolBias` give the absolute real difference when a proof needs real arithmetic. A
one-sided gap, such as the difference of two success probabilities without absolute value, is a
real-valued lemma rather than an advantage.

### Random oracle model

An experiment in the random oracle model is an `OracleComp (unifSpec + hashSpec)` computation.
Its handler is `hashSpec.romImpl` in `StateT hashSpec.QueryCache ProbComp`: uniform queries pass
through to `ProbComp`, and hash queries are answered by the lazily sampled random oracle
`hashSpec.randomOracle`, whose cache is the state. Its runtime is `ProbCompRuntime.rom hashSpec`,
which starts from the empty cache; `ProbCompRuntime.rom hashSpec cache` starts from `cache` and
so programs the oracle at the cached points. `romImpl` is reducibly
`unifFwdImpl hashSpec + hashSpec.randomOracle`, so the `roSim` lemmas, stated for
`unifFwdImpl hashSpec + ro` with a general hash handler `ro`, apply to it.

A computation `oa : OracleComp hashSpec α` that uses only the hash oracle can also run against
`hashSpec.cachingOracle` under uniform answer measures, as in games written with
`OracleSpec.withCacheOverlay`. `OracleSpec.simulateQ_romImpl_liftComp_run_evalDistEq` shows that
lifting `oa` into `unifSpec + hashSpec` and running it under `romImpl` gives the same joint law of
output and final cache, from any initial cache. `ProbCompRuntime.rom_evalDist_liftComp` restates
this for the runtime, so a bound proved for the cache overlay holds in `ProbCompRuntime.rom`.

### KEM–DEM hybrid composition

`VCVio.Schemes.KEMDEM.Measure` defines the preparation, encapsulation, and final
observation games independently of probability. `KEMDEM.bias_compose_le` proves the
composition bound on output measures. Both KEM message branches use `evalDist_kemGame`;
`evalDist_demGame` performs independent-key interchange. Supply a fair coin, a lossless key
sampler, and total Boolean hybrid outputs explicitly. Preparation and encapsulation effects
retain their order. `KEMScheme.ind_cpa_one_time_bias_advantage_compose_with_dem_le` in
`KEMDEM.lean` calibrates the bound to a `ProbCompRuntime` under explicit runtime coherence
hypotheses.

`ToMathlib.MeasureTheory.Measure.Bool` provides Boolean event distance and bias algebra.
`Measure.boolBias_bind_coin` requires total branches: missing mass is distinct from returning
`false`, so the assumption cannot be dropped.

### DEM IND-CPA

`VCVio.CryptoFoundations.DataEncapMech` defines two left-or-right games for a `DEMScheme` under a
uniform key. The one-time game `DEMScheme.IND_CPA_OneTime_Game` is the one the KEM–DEM
composition uses. The multi-query game `dem.IND_CPA_Game runtime leak adv` gives the
adversary the DEM's own oracles and the shared challenge oracle `LeftOrRight.oracle` of
`VCVio.CryptoFoundations.LeftOrRight`, built from `dem.encrypt k`, a leakage function `leak` and
the hidden bit: a pair with equal leakage is encrypted, any other pair is answered `none`.
Encryption budgets are `DEMScheme.IND_CPA_Adversary.MakesAtMostQueries`.
`IND_CPA_OneTime_Advantage_eq_IND_CPA_Advantage` is the exact equality between the one-time
advantage and the multi-query advantage, without leakage, of the one-query adversary
`IND_CPA_OneTime_Adversary.toMultiQuery`.
`DEMScheme.toSymmEncAlg dem runtime` reads the DEM as a `SymmEncAlg` whose `keygen` samples the
key uniformly. The multi-query game is the `SymmEncAlg` CPA game of this scheme: experiment, game
and advantage agree by `rfl` (`IND_CPA_Advantage_toSymmEncAlg`), and so do the encryption budgets
(`IND_CPA_Adversary.makesAtMostQueries_toSymmEncAlg_iff`).

`VCVio.CryptoFoundations.DataEncapMech.RealOrRandom` defines the one-time real-or-random game
`DEMScheme.oneTimeRealOrRandomGame`, which encrypts either the adversary's message or a uniform
one. Both one-time advantages are `boolBias` of a fair hidden-bit game, that is, the distance
between the two branches, so the constants carry no factor from the bias normalization.
`oneTimeRealOrRandomAdvantage_eq_IND_CPA_OneTime_Advantage` is an exact equality with no runtime
hypotheses. `IND_CPA_OneTime_Advantage_le_oneTimeRealOrRandomAdvantage_add` bounds the
left-or-right advantage by the sum of two real-or-random advantages and takes the runtime
coherence hypotheses of the KEM–DEM adapter.

### Independent PRF instances

Import `VCVio.CryptoFoundations.PRF.MultiKey` for a reader that queries pairs of names and
inputs. The handler `PRFScheme.firstUseImpl` draws a key when the reader first uses a name and
keeps it for later calls. `firstUseReal` runs it from the empty state, and `firstUseAdvantage`
compares that run with `prfIdealExperiment`. All three unfold, so a game of your own can be
rewritten into them. Names and inputs can range over infinite types. Use `UsesNames A n` for a cap
on distinct names at every prefix. It follows from a public-call budget by
`usesNames_of_isQueryBoundP`, or from a finite set of permitted names by `usesNames_of_set`.

`firstUse_advantage_le_sum` uses one `firstUseStep` per position in order of first use.
For example, the sequence of names 7, 4, 7 uses two positions and makes three calls. Step zero
forwards both calls to name 7. `firstUseStep_bound` preserves the original candidate-call cap.
`firstUse_advantage_le_mul` takes a common bound on these particular reductions.
Check their running time separately before making an asymptotic claim.

For a finite family, `PRFScheme.multiKey` draws every key in advance. `prfAdvantage_multiKey`
says that its advantage equals `firstUseAdvantage`, so rewrite with it and apply the bounds above.
The loss is then the number of names used, or the size of the family through `usesNames_card`.

### Forking bounds and measure semantics

`VCVio/CryptoFoundations/SeededFork.lean` and `ReplayFork.lean` prove the
seeded and context-fork success bounds as `Pr{…}` bounds on the
`Option.isSome` event under uniform answer measures
(`OracleSpec.UniformAnswerMeasure`). `FiatShamir/Sigma/Fork.lean` specializes the
replay bound to the managed random-oracle trace, with the measure instances of
`wrappedSpec` taken as hypotheses so each caller fixes its own discrete answer
spaces.

[Logged extraction](../../VCVio/CryptoFoundations/FiatShamir/Sigma/LoggedExtraction.lean)
uses two records for different purposes. The managed oracle's miss log determines
the selected occurrence. Each leaf retains that index, the target, the response and
the target's live cache entry. The outer query log supplies every pre-cut answer
when the prover runs again. `loggedFork_extractionView_success` gives the common
target and two verified responses to distinct challenges. The projected extractor
agrees as a program with `knowledgeExtractor`. The same lower bound and the
`2 * (Q + 1)` bound on fresh challenges follow. This counts oracle calls and
makes no running-time or memory claim. See [replay](forking.md#what-a-replay-must-retain).

The stateful Fiat–Shamir chain in `FiatShamir/Sigma/Stateful/Chain.lean` classifies each
logged handler step with the private `ForkStateStep` relation before proving invariants.
Its cache/log preservation lemmas use no sampling assumptions; both whole-run invariant
proofs reuse the same support-case normalization. Preserve the distinction between a fresh
oracle reply and a signing insertion: signing records the message and changes the adversary
cache, while a fresh oracle reply updates both caches and the live query log.

## Hardness Assumptions

### Discrete Log Assumptions (DLog / CDH / DDH)

Requires `[Field F] [Fintype F] [DecidableEq F] [SampleableType F]` and
`[AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]`
plus a fixed generator `g : G`.

Uses additive / EC-style notation: `a • g` means scalar multiplication (textbook `g^a`).

| Problem | Adversary type | Experiment |
|---------|---------------|------------|
| DLog | `DLogAdversary F G` (= `G → G → ProbComp F`) | `dlogExperiment g adversary` |
| CDH | `CDHAdversary F G` (= `G → G → G → ProbComp G`) | `cdhExperiment g adversary` |
| DDH | `DDHAdversary F G` (= `G → G → G → G → ProbComp Bool`) | `ddhGame g adversary` |

`CDHAdversary` and `DDHAdversary` carry a phantom `_F` parameter so Lean can infer the scalar field at call sites.

Defined in `VCVio/CryptoFoundations/HardnessAssumptions/DiffieHellman.lean`.

### Hard Relations

```lean
structure GenerableRelation (X W : Type) (r : X → W → Bool) where
  gen : ProbComp (X × W)
  gen_sound (x : X) (w : W) : (x, w) ∈ support gen → r x w
```

Note: the relation is `r : X → W → Bool` (not `Prop`). If a reduction needs
uniform marginal guarantees, state them as separate hypotheses or structure fields.

## Building a Reduction

A reduction proves: if adversary A breaks scheme S, then adversary B breaks assumption H.

### Blueprint

1. **Define the reduction adversary** that takes a challenge from H and embeds it into S:

```lean
def myReduction (adversary : ...) : DDHAdversary F G := fun g A B T => do
  -- embed DDH challenge (g, A = a•g, B = b•g, T) as scheme parameters
  let result ← adversary ...
  return result
```

2. **Prove the probability identity**: show that the reduction's advantage equals (or bounds) the scheme adversary's advantage.

3. **Key technique**: hybrid arguments for multi-query reductions.

### Name the reduction in the theorem statement

State a reduction theorem for a specific reduction, written as a definition of the source
adversary:

```lean
theorem signature_euf_cma ... :
    eps * (eps / (qH + 1) - challengeSpaceInv F) ≤
      𝒟[dlogExperiment g (dlogReduction F G g M adv qH)] {true}
```

Do not quantify over the target adversary:

```lean
-- Do not write this.
theorem signature_euf_cma ... :
    ∃ reduction : DLogAdversary F G,
      eps * (eps / (qH + 1) - challengeSpaceInv F) ≤ 𝒟[dlogExperiment g reduction] {true}
```

The existential form holds for every source adversary, so it says nothing about the scheme.
The reasons are specific to how adversaries are represented here.

- **Adversary types carry no resource bound.** `DLogAdversary F G`, `X → ProbComp W`,
  `PRFScheme.PRFAdversary D R`, and `OracleComp spec α` contain every computation of that type,
  including exhaustive search. Against a computational assumption at concrete parameters, some
  such adversary has advantage `1` or close to it: search recovers a discrete log, an MLWE
  secret, or a PRF key.
- **Lean is classical.** A term may choose a witness with `Classical.choice`, so the unbounded
  adversary does not even need to search. For a `GenerableRelation`, `gen_sound` gives a
  witness for every statement in the support of `gen`, and the reduction
  `fun x => pure (if h : ∃ w, r x w then h.choose else default)` wins `hardRelationExperiment` with
  probability exactly `1`. Any bound of the form `∃ B, f ≤ 𝒟[hardRelationExperiment hr B] {true}`
  with `f ≤ 1` is then provable without looking at the scheme.
- **No existing check catches it.** The vacuous theorem is true, `sorry`-free, and depends only
  on the standard axioms, so `#print axioms` does not flag it. Checking that the hypotheses are
  satisfiable ([gotcha 14](gotchas.md#14-hypothesis-satisfiability-is-a-proof-obligation)) does
  not help either, because the defect is in the conclusion.

The same applies to every object that the security argument requires to be efficient or
independent of a secret:

- simulators: `∃ sim ζ_zk, HVZK sim ζ_zk` holds with `ζ_zk := 1`, since
  `measureETVDist ≤ 1`;
- extractors, distinguishers, collision finders, and preimage finders.

Name each one with a definition (`cmaReduction`, `hvzkSimulator`,
`unlinkToMultiplePRFReduction`) and state the bound for that definition.

The same reasoning applies to hypotheses. A premise `∀ adv, Adv adv ≤ ε` that ranges over an
adversary type holds only when `ε` is at least what exhaustive search achieves, so a theorem that
assumes it says nothing at the parameters it is meant for. Query budgets do not change this,
because they do not bound local computation: an adversary that searches a PRF key computed outside
the oracle fits every budget. Assume the bound for the named distinguisher instead, as in
`hε : prfAdvantage prf (hidingDistinguisher … adv) ≤ ε` for the adversary at hand, and state the
conclusion for that adversary.

The exception is security that is statistical in the pure random oracle model: the oracle is
sampled when the experiment runs, the adversary's only access to the secrets is through oracle
queries (and its own coins), and its oracle queries are bounded. Merkle-tree commitments are the
standard case: Chiesa–Yogev (*Building Cryptographic Proofs from Hash Functions*, Version 1.2) work
in this model, with adversaries computationally unbounded and query-bounded. There a bound over
every query-bounded adversary is meaningful, as in
[`VCVio/CryptoFoundations/VectorCommitment/Hiding.lean`](../../VCVio/CryptoFoundations/VectorCommitment/Hiding.lean).
A computational assumption still requires the named reduction.

A named reduction also makes the next steps possible. Its query count or cost can be proved as
a separate lemma about the same definition. The asymptotic lemmas in
[`VCVio/CryptoFoundations/Asymptotics/Security.lean`](../../VCVio/CryptoFoundations/Asymptotics/Security.lean),
such as `SecurityGame.secureAgainst_of_reduction`, take the reduction as a function
`reduce : Adv → Adv'` with an efficiency hypothesis `isPPT A → isPPT' (reduce A)`. That hypothesis
cannot be stated for an adversary that exists only inside an existential.

When the reduction is not implemented yet, do not fall back to `∃`, and do not land a `sorry`
placeholder either: `lake exe axiomsweep --check` rejects every `sorryAx` dependency. Keep the
statement on its branch until the reduction is defined and the bound proved.

`∃` remains appropriate for mathematical objects that the argument does not need to be efficient,
such as a witness in a relation, an index in a support, or a key pair in the image of key
generation.

### Hybrid Argument Pattern

For a hand-written q-query IND-CPA → DDH hybrid proof:

1. Define `hybrid adversary k`: first `k` queries use real encryption, rest use random
2. `hybrid adversary 0 = IND-CPA random`, `hybrid adversary q = IND-CPA real`
3. Per-step reduction: `stepDDHReduction adversary k` maps DDH challenge to hybrid k vs k+1
4. Telescope: `advantage ≤ q * max_per_step_advantage`

`Examples/ElGamal/Basic.lean` currently obtains its q-query bound by instantiating
the generic one-time IND-CPA lift in `VCVio/CryptoFoundations/AsymmEncAlg/INDCPA/GenericLift.lean`.
Its one-time advantage at the `ProbComp` runtime is the distance between the two fixed-branch
experiments (`AsymmEncAlg.IND_CPA_OneTime_Advantage_eq_boolDist`), as the many-time advantage is
the distance between the all-left and all-right games (`IND_CPA_Advantage_eq_boolDist_LR`). The
game admits any pair of messages; a scheme that leaks, say, the message length is secure only
against adversaries admissible for that leakage (`IND_CPA_OneTime_Adversary.IsAdmissible`).

### Oracle Wiring for Stateful Reductions

Use `StateT` for reductions that need to track state (e.g., query counter, cache):

```lean
def myQueryImpl (challenge : ...) :
    QueryImpl spec (StateT MyState ProbComp) where
  toFun t := do
    let st ← get
    -- branch on state to embed challenge
    ...
```

## Asymptotic Security

Defined in `VCVio/CryptoFoundations/Asymptotics/`.

### Negligible functions (`Negligible.lean`)

```lean
def negligible (f : ℕ → ℝ≥0∞) : Prop := SuperpolynomialDecay atTop (fun x ↦ ↑x) f
```

Closure properties: `negligible_add`, `negligible_const_mul`, `negligible_sum`,
`negligible_list_sum`, `negligible_of_le`, `negligible_pow_mul`, `negligible_polynomial_mul`.
If `h : negligible ε` and `hq : Cslib.PolynomiallyBounded q`, then
`h.polynomiallyBounded_mul hq` absorbs a query count or parameter size as a loss factor.
`negligible_coe_nnreal_iff` transports CSLib's finite-valued notion directly.
For extended values, `negligible_iff_eventually_ne_top_and_toNNReal` also requires
eventual finiteness, since `toNNReal` sends infinity to zero.
Geometric decay is negligible (`negligible_pow_of_lt_one`, `negligible_two_rpow_neg_mul`), and a
constant is negligible only at `0` (`negligible_const_iff`, `not_negligible_one`).

### `SecurityGame` (`Security.lean`)

`SecurityGame Adv` stores an advantage function rather than an experiment, so the same
meta-theorems apply to success, bias and distinguishing advantages. Build one by giving the
notion's `ℝ≥0∞`-valued advantage at each security parameter.

```lean
structure SecurityGame (Adv : Type*) where
  advantage : Adv → ℕ → ℝ≥0∞
```

- `SecurityGame.secureAgainst isPPT`: every adversary satisfying `isPPT` has negligible advantage.
- The predicate `isPPT` is abstract — specialize to `PolyQueries` or custom efficiency notions.

### Key reduction/game-hopping lemmas

| Lemma | Use |
|-------|-----|
| `secureAgainst_of_reduction` | Tight reduction: `adv(A) ≤ adv(reduce A)` |
| `secureAgainst_of_poly_reduction` | Polynomial-loss: `adv(A) ≤ p(n) · adv(reduce A)` |
| `secureAgainst_of_close` | Game hop: `adv_g₁(A) ≤ adv_g₂(A) + ε(n)` |
| `secureAgainst_of_hybrid` | Chain of `k` games differing by `ε` each |

The tight and polynomial-loss reductions have cost-aware forms,
`secureAgainst_of_reduction_withCost` and `secureAgainst_of_poly_reduction_withCost`
(`Asymptotics/ReductionCost.lean`). They take a `ReductionWithCost`, whose cost transform must
map the source efficiency class into the target one (`CostClassMap`).

## Query charges

Pass `c : spec.Domain → ω` to the structural budget and the instrumented run.
See [query tracking](query-tracking.md) for simulation rules and the progress assumption
needed to turn a completed-path bound into a prefix bound.

| Definition | Purpose |
|------------|---------|
| `oa.IsChargeBound c B` | Every prefix costs at most `B` |
| `WorstCaseCostBound oa c B` | Every completed path costs at most `B` |
| `costDist oa c` | Joint program returning the output and accumulated charge |
| `expectedCost oa c val` | Expected value of the charge |
| `ExpectedCostBound oa c val B` | Expected value is at most `B` |

Key results: `fst_map_costDist` (instrumentation is transparent),
`prEvent_costDist_gt_le_expectedCost_div` (Markov's inequality).

## Common Gotchas

1. **Avoid `guard`**: use `return (b == b')` or `return decide (r x w)` instead. `guard` requires `OptionT` / `Alternative`.

2. **`SymmEncAlg` vs `AsymmEncAlg`**: both are monad-parametric, but symmetric schemes carry a single key type while asymmetric schemes split public and secret keys. Pick the monad at the experiment boundary.

3. **`ddhGame` uses `$ᵗ Bool`**: the game samples a bit `b`, returns real or random based on `b`, then checks `b == b'`.
