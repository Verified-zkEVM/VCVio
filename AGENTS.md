# VCVio — AI Agent Guide

Machine-checked cryptographic proofs in Lean, built on Mathlib.

## Fast Start

1. Run `lake exe cache get && lake build`.
2. Read `Examples/OneTimePad/Basic.lean` for a compact modern proof (correctness and privacy).
3. Choose the work area by task: use `VCVio/` for oracle/probability/program-logic work, `LatticeCrypto/` for lattice schemes and reductions, and `LatticeCryptoTest/` for vectors or differential tests.
4. If `𝒟` lemmas fail unexpectedly, check for `[OracleSpec.AnswerMeasure spec]`
   and a measurable space on the result type; oracle answer types need none. The
   concrete `unifSpec` and `coinSpec` have global uniform-measure instances; other
   specs need a chosen interpretation.

`AGENTS.md` is the canonical guide. `CLAUDE.md` is a symlink to this file.

## Choosing a query budget

Use a charge `c : spec.Domain → ω` for both proofs and instrumentation. Start with
`p.IsChargeBound c B` for a prefix budget, and `QueryImpl.withAddCost` to record a run.
An unanswered call spends prefix budget and yields no completed path. For predicate counts,
stateful budgets and expected costs see [query tracking](docs/agents/query-tracking.md).
A query bound alone says nothing about [polynomial time](docs/design/computational-complexity.md).

## Attribution, Headers, And Docstrings

Follow [`CONTRIBUTING.md`](CONTRIBUTING.md) for the repo's explicit attribution policy.

- New Lean files should use the standard copyright / license / authors header and a module docstring.
- For ordinary Lean source files, use the standard prologue layout: header, blank line, `module`, public imports, blank line, module docstring.
- CI requires module docstrings in tracked Lean modules of the root package's six proof and
  three test libraries listed in `scripts/check-module-docstrings.py`. The check excludes
  generated umbrella modules at the repository root, `VCVioFrontier/`, and `Interop/`.
- Docstrings must be intrinsic and descriptive. Cross-reference live sibling definitions when helpful, but do not mention removed or renamed declarations, change history, or use reactive wording such as "replaces" or "renamed from".
- Preserve existing headers on routine edits.
- Only rewrite attribution when a file is genuinely new or materially replaced.
- Do not add a separate AI-attribution line.
- For inline section breaks within a Lean file, use Mathlib-style doc-comment headers `/-! ## Title -/` (or the multi-line `/-! ## Title \n\n explanation -/` form). **Do not use ASCII banners** such as `-- ====...===` flanking a `-- § Title` line. The `/-!` form is rendered by `doc-gen4`; ASCII banners are not, and they make the file feel artificially partitioned. If a section is large enough to want a loud header, it is usually large enough to want its own `namespace` or its own file. See *Section Headers Within A File* in [`CONTRIBUTING.md`](CONTRIBUTING.md).

## Module Scopes

Active Lean libraries and tests use Lean's module system. Put declarations in a `public section`;
use `public meta section` for tactic and elaborator code. Existing ordinary source files use
`@[expose] public section` so pre-migration downstream definitional equalities remain available; new
files use plain `public section` and expose individual definitions with `@[expose]` where unfolding
is part of the intended API. The per-library count of broadly exposed files is a ceiling
(`scripts/check-expose-boundary.sh`, baseline `scripts/expose_boundary_baseline.tsv`): converting a
file lowers it, and raising it needs an explicit baseline change under review. Executable and
runtime implementation modules should use opaque `public section` when callers do not need to
unfold their definitions.

- Use `public import` for dependencies that form part of the module's transitive public surface and
  `public meta import` for exported tactic/elaborator dependencies.
- Use plain `import` for implementation-only dependencies. A proof module may use `import all` to
  access an unexposed implementation from the same dependency when proving its public API.
- Do not enable `backward.privateInPublic` or `backward.proofsInPublic`; resolve visibility and
  proof-metavariable issues directly.
- The `Interop/` sub-projects follow this policy; the modules hax extracts keep the form the tool
  emits.

Section `variable` lines carry an instance assumption only when the theorems in scope share it:
Lean auto-includes an instance-implicit section variable in every theorem mentioning its types,
so a section-wide `[Fintype Chal] [Inhabited Chal] [SampleableType Chal]` that most theorems
ignore turns into an `omit [...] in` line before each of them. Put such assumptions on the
declarations that use them, or open a `section` around the block that shares them; never declare
one that another in scope implies (`[Finite X]` beside `[SampleableType X]`). `omit` is for a
genuine one-off. See *Section Variables* in [`CONTRIBUTING.md`](CONTRIBUTING.md) and gotcha 31.

## What This Project Is

VCVio is a framework for formal cryptographic proofs built around `OracleComp spec α`, the free monad on the polynomial functor induced by an oracle signature `OracleSpec ι := ι → Type`. Its universal fold `simulateQ impl : OracleComp spec α → r α` is the unique monad morphism extending any `impl : QueryImpl spec r` to the free monad. For `OracleComp`, `support` is the set of possible outputs, equal to the fold into `SetM` that answers every query with `Set.univ`. Its probability semantics `evalDist` / `𝒟[…]` is a successful-output Mathlib `Measure`, the fold of the answer measures chosen by `[OracleSpec.AnswerMeasure spec]`; missing mass is failure. Events are written `Pr{let x ← oa}[p x]`, whose braces take any `do` sequence with its sugar (a single output is `Pr{let x ← oa}[x = a]`), the failure probability is `prFail oa`, and distributional equality is `oa =ᵈ ob`. Uniform answer measures are `[OracleSpec.UniformAnswerMeasure spec]`. `ProbComp α := OracleComp unifSpec α` specializes to computations whose only oracle is uniform selection.

The repo also includes a first-class lattice cryptography library under `LatticeCrypto/`, built on top of the `VCVio` framework. That layer contains generic lattice algebra plus ML-DSA, ML-KEM, and Falcon specifications, security statements, concrete implementations, and tests; the native FFI bridges live in the separate `Extern/` library.

## Repo Map

See the [repository ownership map](docs/design/repository-layout.md) for placement rules,
build boundaries and the staged consolidation.

- `VCVio/`: generic oracle-computation framework, program logic, crypto abstractions, and generic reductions.
- `VCVio/Algorithms/` contains shared pure SHA-2, HMAC, MGF1, SHA-3 and SHAKE implementations;
  their independent regressions run with `lake exe algorithm_tests`.
- `ToMathlib/`: local Mathlib-facing utilities and lemmas intended to remain below the framework layer.
- `Extern/`: native FFI surface — the `@[extern]` bindings (SHA-3/SHAKE, ML-KEM, ML-DSA, Falcon) and the FFI-backed concrete instances that reach them. No proof library may import it; the backing `extern_lib`s become empty stubs when `third_party/` submodules are absent.
- `LatticeCrypto/`: lattice-specific algebra, hardness assumptions, scheme definitions, security theorems, and concrete implementations.
- `HashSig/` contains the FIPS 205 SLH-DSA construction, its component conformance results and classical random-oracle security proofs. The [SLH-DSA guide](docs/agents/slh-dsa.md) maps the standard's algorithms to Lean, identifies the parameter sets and resource assumptions for each bound, and lists the executable checks. HashSig depends on VCVio and ToMathlib.
- `HashSig/GXMSS/`: generalized XMSS construction, per-key and joint correctness,
  interval-first conditional security bounds, and shared-response PRF derivation.
  See [the GXMSS reading guide](docs/reading/gxmss.md) for native reduction terms,
  sampling premises, query budgets and ordinary public-import applications.
- `LatticeCryptoTest/`: ACVP vectors, executable regression tests, and cross-checks against native backends.
- `VCVioTest/`: framework smoke tests and test support modules.
- `Examples/`: compact framework examples such as OneTimePad, ElGamal, Schnorr, and program-logic tactic walkthroughs; `Examples/Widgets/` holds the proof widgets they display.
- `Interop/`: sub-projects connecting VCVio to code and tools outside Lean, each a directory with
  its own Lake package, trusted base and README, so their requires never reach VCVio's dependents;
  `Interop/Aeneas` carries Rust code extracted by hax and Aeneas. **Strict TCB isolation**: nothing
  in core VCVio depends on it. See `Interop/README.md` and `docs/agents/interop.md`.
- `csrc/`: C FFI shims used for differential testing against native ML-DSA, ML-KEM, and Falcon code.
- `third_party/`: native backends as git submodules; when they are not checked out (fresh clones, Lake dependency checkouts), the native `extern_lib` targets build as empty stub archives, logged at `info` level, and building a native test executable stops with an error that names the missing submodules.

## Placement policy

The [repository ownership map](docs/design/repository-layout.md) defines current roots and
planned migration slices. Shared pure implementations belong in `VCVio/Algorithms/`, named
constructions and their proofs in `VCVio/Schemes/`, and cryptographic interfaces, assumptions,
games and generic reduction theory in `VCVio/CryptoFoundations/`. Examples are instructional
consumers. Existing HashSig and LatticeCrypto peers migrate only in dependency-complete slices.
Keep implementations unique, preserve the FFI/test boundary, and add a separate library only
for a dependency, trust or build-isolation requirement. The import guards enforce pure-algorithm independence,
optional interop isolation and the FFI boundary; other placement rules guide review.

## Module Layering

For `VCVio/`:

```
ToMathlib → Prelude → EvalDist/Defs → OracleComp core → EvalDist bridge
  → {SimSemantics, QueryTracking, Constructions, Coercions, ProbComp}
  → {ProgramLogic, CryptoFoundations, CryptoFoundations/Asymptotics} → Examples
```

New files must respect this DAG. `EvalDist/` must never import from `OracleComp/`.

For `LatticeCrypto/`, the rough dependency direction is:

```
{Ring/*, DiscreteGaussian}
  → HardnessAssumptions
  → {MLDSA, MLKEM, Falcon}
  → Concrete implementations / security wrappers
  → Extern (FFI bindings + FFI-backed instances)
  → LatticeCryptoTest
```

Scheme-specific code in `LatticeCrypto/` may depend on `VCVio/CryptoFoundations`, but not the other way around.

The native FFI surface lives in `Extern/`: it may import `VCVio`, `LatticeCrypto`,
and `ToMathlib`, but no proof library (`VCVio/`, `ToMathlib/`, `LatticeCrypto/`,
`HashSig/`, `Examples/`, `Interop/`) may import `Extern.…`. That
keeps every proof library — and any downstream Lake project requiring VCVio —
link-safe when the `third_party/` submodules are absent. Enforced by
`scripts/check-extern-isolation.sh` on every PR.

For `Interop/`, each sub-project `Interop/<A>/` is its own Lake package, and the dependency
contract is one-way:

```
Interop/<A>/  →  VCVio/, ToMathlib/, PolyFun, its own tools (Hax.…, Aeneas.…)
Interop/<A>/  →  Interop/<B>/  only through a direct Lake path requirement
```

`Interop/**` may **never** be imported from `VCVio/`, `LatticeCrypto/`,
`LatticeCryptoTest/`, `HashSig/`, `HashSigTest/`, `Examples/`, `ToMathlib/`, `Extern/`,
or `VCVioTest/`. This contract is enforced by
`scripts/check-interop-isolation.sh` and the
`Interop TCB Isolation` GitHub workflow on every PR.

## Critical Gotchas

1. **Probability assumptions are explicit for arbitrary specs.** `support` on `OracleComp spec` works without a probability interpretation. Direct `evalDist` / `𝒟[…]` and `Pr{…}[…]` need `[OracleSpec.AnswerMeasure spec]` and, for `𝒟[…]`, an ambient `MeasurableSpace` on the result. Oracle answer measures live on the discrete σ-algebra, so answer types take no `MeasurableSpace` hypotheses; continuous answers belong at the `PFunctor.FreeM` level. Uniform-measure instances are global for `unifSpec` and `coinSpec`; for another spec, uniform answers are `[OracleSpec.UniformAnswerMeasure spec]`, built by `UniformAnswerMeasure.ofFiniteNonempty` from `Finite`/`Nonempty` answer types as a local instance on the component spec (sums get theirs from `UniformAnswerMeasure.add`). There are no bundled `spec.Fintype` / `spec.Inhabited` / `spec.DecidableEq` classes: data on answer types are ordinary hypotheses on `spec.Range t` (see gotcha 12).
2. **`autoImplicit = false` is set globally in `lakefile.lean`**. Do not add `set_option autoImplicit false` in individual files. Every variable must be explicitly declared.
3. **`𝒟[oa]` IS the measure fold** `PFunctor.FreeM.denote` of the answer measures, definitionally, and `Pr{…}[…]` is `prEvent` of that measure. `support` is PolyFun's `MonadAttach` support, equal to the fold into `SetM` that answers every query with `Set.univ` by `PFunctor.FreeM.support_eq_liftM_univ`. The definitional identities are internal to `VCVio/EvalDist/**` and `VCVio/OracleComp/**`: code outside those directories crosses them through the public equation lemmas (`PFunctor.FreeM.evalDist_eq_denote`, `prEvent_def`). Existing downstream `rfl` uses are grandfathered; new proofs use the public equations.
4. **`++ₒ` is dead** — use `+` for combining oracle specs.
5. **Commented-out code is legacy** — follow only uncommented code. Use `Examples/OneTimePad/Basic.lean` as canonical reference.
6. **Preserve partial proofs** with `stop` instead of deleting large proof blocks, on a working branch: `main` carries no `sorry`, so nothing incomplete merges.
7. **Do not disable linters to silence errors**. Do not use `set_option linter.* false`, `set_option weak.linter.* false`, or add repo-level `leanOptions` that turn lints off to dodge a fixable issue. Fix the root cause instead. (The one deliberate, documented exception is `weak.linter.unicodeLinter, false` in `lakefile.lean`, off so FIPS-204 math notation and diacritics in cited author names are allowed.)
8. **Interop TCB isolation is mandatory**. Core VCVio (`VCVio/`, `ToMathlib/`, `LatticeCrypto/`, `Examples/`, `LatticeCryptoTest/`, `Extern/`, `VCVioTest/`) must never `import Interop.…`, `import Hax.…`, or `import Aeneas.…`. CI fails the PR if it does. See `docs/agents/interop.md`.
9. **Extern link-safety isolation is mandatory**. Proof libraries (`VCVio/`, `ToMathlib/`, `LatticeCrypto/`, `HashSig/`, `Examples/`, `Interop/`) must never `import Extern.…`: the native backends behind it are built as empty stubs whenever the `third_party/` submodules are absent — always the case for Lake dependency checkouts — so importing `Extern` would break downstream executable links. Test libraries may import it. Enforced by `scripts/check-extern-isolation.sh` in CI.

10. **Probability is `Measure`/`Kernel`, never `PMF`.** Semantic code uses `𝒟[…]`, `Pr{…}[…]`, `=ᵈ`, Mathlib measures and kernels. Mathlib owns `PMF`, so VCVio cannot deprecate it; the environment linter `ToMathlib.Lint.usesPMF` reports any declaration that uses it directly, and `scripts/nolints.json` holds no exceptions for it. Code written against VCVio's removed discrete API (`SPMF`, `Pr[= x | mx]`, `IsUniformSpec`, …) converts with the codemod and guide in [`docs/agents/probability-migration.md`](docs/agents/probability-migration.md). See `docs/reading/denotational-probability-semantics.md`.

11. **Name the reduction in security theorems.** Write `bound ≤ Pr{let b ← exp (myReduction adv)}[b = true]`, never `∃ B, bound ≤ Pr{let b ← exp B}[b = true]`. Adversary types such as `X → ProbComp W` carry no resource bound, and `Classical.choice` can pick a witness directly, so the existential form holds for every scheme and passes the axiom sweep. The same applies to simulators (`∃ sim ζ, HVZK sim ζ` holds with `ζ := 1`), extractors, and distinguishers, and to hypotheses: `∀ adv, Adv adv ≤ ε` over an adversary type holds only at trivial `ε`, even under query budgets, so assume the bound for the named distinguisher instead. The exception is security that is statistical in the pure random oracle model: when the oracle is sampled as the experiment runs, the adversary's only access to the secrets is through oracle queries (and its own coins), and those queries are bounded, as for Merkle-tree commitments, a bound over every query-bounded adversary is meaningful (`VCVio/CryptoFoundations/VectorCommitment/Hiding.lean`). Computational assumptions still need the named reduction. If the reduction does not exist yet, the theorem stays on its branch: a `sorry` placeholder does not pass the axiom sweep. See [`docs/agents/crypto.md`](docs/agents/crypto.md#name-the-reduction-in-the-theorem-statement).

12. **No global instance may conclude `C spec.Domain` or `C (spec.Range t)` for a generic `spec`.** `Domain` and `Range` are reducible, so such an instance is indexed as `C ι`, respectively `C (?spec ?t)`, and becomes a candidate for every `C _` goal with `spec` undetermined; search then invents a specification through `ofFn` and either times out or routes ordinary `DecidableEq`/`Fintype`/`Inhabited` instances through oracle data (#772). Write `[DecidableEq ι]` for index equality and `[DecidableEq (spec.Range t)]`, `[Fintype (spec.Range t)]`, `[Inhabited (spec.Range t)]` (quantified over `t` only when a statement ranges over arbitrary queries) for answer types; concrete specifications reduce to their answer types. `VCVioTest/OracleComp/SpecInstanceSearch.lean` guards this.

For the full list, see `docs/agents/gotchas.md`.

## Naming Conventions

Follow Mathlib convention: `{head_symbol}_{operation}_{rhs_form}`.
Examples: `prEvent_bind_eq_lintegral`, `support_pure`, `simulateQ_map`.
Structures use UpperCamelCase: `SecurityGame`, `SymmEncAlg`, `RelTriple`.
Security-notion names may begin with an underscore-separated acronym:
`IND_CPA_Advantage`, `SM_DT_UD_Adversary`, `IND_CPA_OneTime_Game`, `OW_CPA_oracleSpec`.
`scripts/lint.py` accepts a `defsWithUnderscore` finding without a `nolints.json` entry when
each underscored name component starts with an acronym of two or more capitals or digits and
every later segment except the last starts with a capital.
Security notions, experiments, games, and advantages follow
[`docs/agents/crypto.md`](docs/agents/crypto.md#naming).

## Canonical Examples

- Compact modern crypto proof: `Examples/OneTimePad/Basic.lean`
- ElGamal IND-CPA via the generic one-time DDH lift: `Examples/ElGamal/Basic.lean`
- Schnorr sigma protocol (completeness, soundness, HVZK): `VCVio/Schemes/Schnorr/SigmaProtocol.lean`
- Concrete transcript and commitment walkthroughs: `Examples/Schnorr/Basic.lean`,
  `Examples/Pedersen.lean`
- Oracle computation core: `VCVio/OracleComp/OracleComp.lean`
- Probability lemmas: `VCVio/EvalDist/ProbabilityNotation.lean`, `VCVio/EvalDist/ProbabilityBounds.lean`, `VCVio/OracleComp/EvalDist/Measure.lean`
- Equality in distribution across monads (`mx =ᵈ my`): `VCVio/EvalDist/EvalDistEq.lean`
- SubSpec / coercions: `VCVio/OracleComp/Coercions/SubSpec.lean`
- Bundled stateful oracles, logged runs, and shared-state games:
  `VCVio/OracleComp/StatefulOracle/Basic.lean`, `VCVio/OracleComp/StatefulOracle/Stages.lean`.
- `QueryImpl` instrumentation primitives (`preInsert` / `postInsert` and their bridge lemmas): `VCVio/OracleComp/SimSemantics/QueryImpl/Constructions/Core.lean`. Prefer these (or their downstream wrappers `withTraceBefore` / `withTrace` / `withCost` / `withLogging`) when wrapping a `QueryImpl` with a per-query side effect, so the generic theory in that file applies.
- DLog / CDH / DDH via HHS: `VCVio/CryptoFoundations/HardnessAssumptions/DiffieHellman.lean`
- Completed paths and instrumented cost: `VCVio/OracleComp/QueryTracking/CostModel.lean`
- Query cost / weighted expected cost: `VCVio/OracleComp/QueryTracking/QueryCost.lean`, `VCVio/OracleComp/QueryTracking/WriterCost.lean`
- Polynomial runs of oracle programs, and their rules for binds, calls, branches and loops:
  `PolyFun/Realizability/PolyRun.lean`, `PolyFun/Realizability/Silent.lean`
- Polynomial runs of families indexed by a security parameter:
  `VCVio/CryptoFoundations/Asymptotics/ComputationalComplexity.lean`
- Query counts of the open ElGamal reduction:
  `Examples/ElGamal/ComputationalComplexity.lean`
- Asymptotic security games: `VCVio/CryptoFoundations/Asymptotics/Security.lean`
- Negligible function algebra: `VCVio/CryptoFoundations/Asymptotics/Negligible.lean`
- Query enforcement: `VCVio/OracleComp/QueryTracking/Enforcement.lean`
- Seeded (Bellare-Neven) forking lemma: `VCVio/CryptoFoundations/SeededFork.lean`
- Replay-based forking lemma: `VCVio/CryptoFoundations/ReplayFork.lean`
- Coordinate-wise special soundness and its single-round rewinding extractor (eprint 2023/846 §2.9 and §7.1): `VCVio/CryptoFoundations/CoordinateFork.lean`, `VCVio/CryptoFoundations/CoordinateFork/Operational.lean`, `VCVio/CryptoFoundations/CoordinateFork/Realizability.lean`, `VCVio/CryptoFoundations/CoordinateFork/SpecialSoundness.lean`, `VCVio/CryptoFoundations/CoordinateFork/Extraction.lean`, `VCVio/CryptoFoundations/CoordinateFork/Finder.lean`, and with an alphabet and a threshold per coordinate `VCVio/CryptoFoundations/CoordinateFork/BlockOperational.lean`, `VCVio/CryptoFoundations/CoordinateFork/BlockFinder.lean` and, with probabilistic children, `VCVio/CryptoFoundations/CoordinateFork/BlockChildren.lean` and the multi-round `VCVio/CryptoFoundations/CoordinateFork/BlockTreeFinder.lean`, over the combinatorics in `ToMathlib/Combinatorics/CoordinateWise.lean`
- Independent products of computations: `VCVio/EvalDist/IndepProduct.lean`, and their laws in distribution (resampling, marginals along lists): `VCVio/OracleComp/EvalDist/PiSampling.lean`
- Drawing without replacement and its expected draw count: `VCVio/OracleComp/Constructions/WithoutReplacement.lean`, `ToMathlib/Probability/NegativeHypergeometric.lean`
- Expected values of `ℝ≥0∞`-valued functionals (`wp` and `∫⁻` against `𝒟[mx]`): `VCVio/ProgramLogic/Unary/HoareTriple.lean`
- Fischlin transform: `VCVio/CryptoFoundations/Fischlin/` (`Defs`, `CostAccounting`, `Completeness`, `KnowledgeSoundness`)
- Interaction type tree and path: `PolyFun/Interaction/Basic/TypeTree.lean`
- Two-party roles and strategies: `PolyFun/Interaction/TwoParty/Strategy.lean`
- Two-party composition and factorization: `PolyFun/Interaction/TwoParty/Compose.lean`
- Multiparty local views: `PolyFun/Interaction/Multiparty/Core.lean`
- Concurrent specs and frontiers: `PolyFun/Interaction/Concurrent/Spec.lean`, `PolyFun/Interaction/Concurrent/Frontier.lean`
- Concurrent processes and execution: `PolyFun/Interaction/Concurrent/Process.lean`
- Open systems (interfaces, composition): `PolyFun/Interaction/Open/OpenTheory.lean`
- Open processes (boundary traffic, UC bridge): `PolyFun/Interaction/Open/OpenProcess.lean` (monad-parametric `OpenProcess m Party Δ` with intrinsic `stepSampler` field and `OpenStep.boundaryTrace`)
- Concrete open-theory model: `PolyFun/Interaction/Open/OpenProcessModel.lean` (`openTheory Party m schedulerSampler` threads `TypeTree.Sampler` through `map` / `par` / `wire` / `plug`)
- UC emulation and security: `PolyFun/Interaction/Open/Emulates.lean`
- Computational UC observation layer: `VCVio/Interaction/UC/Computational.lean`
- Per-node samplers as data (`TypeTree.Sampler m tree` = `Decoration (fun X => m X) tree`): `PolyFun/Interaction/Basic/Sampler.lean`
- `TypeTree.Fintype` / `TypeTree.Nonempty` ornaments + canonical uniform sampler: `PolyFun/Interaction/Basic/TypeTreeFintype.lean`, `VCVio/Interaction/UC/Runtime.lean`
- Oracle-aware runtime semantics (monad-parametric process execution, `processSemanticsOracle`): `VCVio/Interaction/UC/Runtime.lean` (no `sampler` argument; pulled from `process.stepSampler`)
- Observation-interface `ObservedCompEmulates 0` smoke test: `Examples/OneTimePad/UC.lean`
- Reactive single-use OTP execution and simulation with private environment state:
  `Examples/OneTimePad/Reactive.lean`, `Examples/OneTimePad/Reactive/Security.lean`
- Semantic counterexamples (plaintext leakage, wrong decoding, key reuse, delivery and fuel):
  `Examples/OneTimePad/Reactive/Separation.lean`, `VCVioTest/ReactiveNetworkAdversarial.lean`
- Interaction examples: `PolyFunTest/Interaction/TwoParty/Examples.lean`, `PolyFunTest/Interaction/Multiparty/Examples.lean`, `PolyFunTest/Interaction/Concurrent/Examples.lean`
- Program logic tactics: `VCVio/ProgramLogic/Tactics.lean`
- Program logic tactic walkthroughs: `Examples/ProgramLogic/`
- Generic lattice ring layer: `LatticeCrypto/Ring/Core.lean`, `LatticeCrypto/Ring/Kernel.lean`, `LatticeCrypto/Ring/VectorBackend.lean`, `LatticeCrypto/Ring/Transform.lean`, `LatticeCrypto/Ring/NTTCert.lean` (matrix and structural butterfly-stage certificates), `LatticeCrypto/Ring/Norms.lean`, `LatticeCrypto/Ring/Rounding.lean`
- ML-DSA proof-level IDS: `LatticeCrypto/MLDSA/Scheme.lean`
- ML-DSA FIPS signing layer: `LatticeCrypto/MLDSA/Signature.lean`
- ML-KEM internal deterministic core: `LatticeCrypto/MLKEM/Internal.lean`
- ML-KEM top-level KEM wrapper: `LatticeCrypto/MLKEM/KEM.lean`
- Falcon GPV instantiation: `LatticeCrypto/Falcon/Scheme.lean`
- Lattice hardness assumptions: `LatticeCrypto/HardnessAssumptions/LearningWithErrors.lean`, `LatticeCrypto/HardnessAssumptions/ShortIntegerSolution.lean`
- Differential and vector tests: `LatticeCryptoTest/`
- Rust verification interop (hax / aeneas): `Interop/README.md`, `Interop/Aeneas/README.md`, `Interop/Aeneas/lakefile.toml`, `Interop/Aeneas/Lift/RustM.lean`, `scripts/check-interop-isolation.sh`

## Program Logic Tactics

For new program-logic proofs, import `VCVio.ProgramLogic.Tactics`.
`VCVio.ProgramLogic.Notation` holds the notation; `Tactics.lean` is the canonical
interactive proof mode.

For the tactic reference, proof-mode entry points, and workflow details, see
[`docs/agents/program-logic.md`](docs/agents/program-logic.md). Unary specifications are
core's `@[spec]` rules: `vcstep` is one step of core `vcgen`, and `pvcgen` routes goals to core
`vcgen` and the exact `wp` equations. The `@[vcspec]` registry holds relational rules only and
is indexed via `Lean.Meta.Sym.Pattern` / `Lean.Meta.Sym.DiscrTree`. `Sym.*` is under active
development in core Lean; see the *Internal Architecture* and *SymM Stability Note* sections of
that doc for the churn classes to watch at each toolchain bump.

## Building

```bash
lake exe cache get && lake build
```

`lake build` builds the six proof libraries (the default targets); `lake build VCVio` is
the fast path for framework-only work. `./scripts/validate.sh` runs the fast per-PR CI checks
locally in CI's order (build and warning budget, umbrella check, remaining boundary checks, style
linters, agent-docs checks); `--lint` adds Batteries' environment linters, one process per
proof library as in CI. `lake lint` runs both source-style and environment checks;
`-- --style-only` and `-- --env-only` select either pass, and `-- --no-build` requires existing
proof oleans. Findings must exactly match `scripts/nolints.json`: obsolete entries and unlisted
findings fail. After fixing findings, `lake lint -- --prune-baseline` safely removes obsolete
entries across all six checked libraries and refuses additions. PR CI also checks that the baseline
only shrinks against the merge base.
After the environment linters, `Build Project` runs Shake over the default targets with the
checkout first on the source search path. It keeps public imports and imports that another
import or a parent module implies. The advisory summary lists proposed removals and their paired
replacements, and flags incomplete scans. A pull request gets a warning for each proposed removal in a file it changes, with the
replacement when available. Mark an import that must stay with `-- shake: keep`.
`--test` adds `lake test` (the three test libraries, the smoke, oracle-cost, pure algorithm
and SLH-DSA test executables), `--ffi` adds the native ML-KEM / ML-DSA / Falcon
executables to `--test`, and `--axioms` adds the axiom sweep. `--acvp` downloads the pinned NIST
ACVP-Server files and checks the SLH-DSA byte-model fixtures against them. The eager-initialisation
ratchet runs in the default pass, after the boundary ratchets, since it reads the oleans
the build just produced; `--test` runs it a second time over `VCVioTest` and
`LatticeCryptoTest`, whose oleans `lake test` has just built.

CI runs the timed build on the non-test Lean libraries:
`ToMathlib`, `VCVio`, `LatticeCrypto`, `Extern`, `HashSig`, and `Examples`.
Each `Interop/` sub-project builds separately, in its own CI job.
Test libraries and test executables are not part of the timed build; CI only
times the smoke module separately with `lake env lean VCVioTest/Smoke.lean`.

CI caches dependencies in `.lake/packages`, keyed by `lean-toolchain` and `lake-manifest.json`,
and the project's own build in `.lake/build`. Only runs on `main` save these caches. A
merge-queue run of `Build Project` uploads its build, and when the entry merges
`Promote Merge-Queue Build` saves that build as the cache, so `main` does not compile the commit
again. `Build Project` builds on `main` only when there is nothing to promote, such as after a
dependency bump. On nightly runs and manual runs with `clean_build`, `Build Project` skips
restoring `.lake/build`. The kernel replay jobs still restore both caches. They wait for
`Build Project` and run `lake build` for each root before replay.

The merge queue checks the merged result with `Build Project` and `Check Agent Documentation`.
`Build Project` compiles once and runs every gate that reads the build, the environment linters
included. The other jobs run on the pull request and again on `main`; the queue skips them.

Lake rebuilds a module when the content hash of its source or imports changes. It replays stored
messages for the other modules, so the warning budgets still see every warning. A budget counts
every warning that Lake logs, wherever it comes from: the libraries, the lakefile, a native target
or a dependency. It does not see a C compiler's warnings, which Lake logs as information. A `sorry`
outside the test libraries is left to the axiom sweep. The `Interop/` sub-project jobs and the
downstream consumer build have budgets of their own, and only an `Interop/` sub-project's
`warning-allowlist.txt` accepts a warning, one that a tool it pins emits. The nested VCVioFrontier
package's libraries set `warningAsError` instead: the VCVio and PolyFun modules it compiles on
cslib-frontier's toolchain may warn there with no fix that builds on both toolchains. When a budget
fails in CI, `scripts/check-warning-log.py --github` emits an error annotation for each warning. The
job summary includes up to 50 warning lines within a 512 KiB UTF-8 limit and counts any omitted
lines.

Because an incremental build's wall time depends on what the change invalidated, the timing report
compares modules instead: `scripts/module_times.py` keeps the latest `Built <module> (<time>)` for
every module in `.lake/build/vcvio-module-times.json`, which travels with the build cache. The
report lists the modules this run rebuilt against those times, and the table's sum before and after
estimates clean-build compile time.

On a pull request, `scripts/declarations-diff.py` lists the declarations that the change adds and
removes. It reads the diff of the merge commit against the base branch and matches declarations by
name, without namespaces; `scripts/test-declarations-diff.py` is its self-test. CI writes the list
and the timing report to the job summary and to one comment that it edits on each push. It also
uploads them as the run's `ci-report` artifact, which `gh run download <run> -n ci-report` reads.
`scripts/ci-report-comment.js` builds and posts that comment, with
`scripts/test-ci-report-comment.js` as its self-test. A pull request from a fork runs CI with a
read-only token, so `Build Project` cannot comment on it. `.github/workflows/ci-report-comment.yml`
runs from `main` once the CI workflow finishes and posts the comment from the artifact. It runs no
code from the pull request, and it posts only to an open pull request whose head is the commit
the run built. The list only informs: it never fails the build.

After the build, CI runs `./scripts/test-axiomsweep.sh` and then
`lake exe axiomsweep --check`: kernel-level axiom/`sorry` accounting for every
declaration in the non-test libraries, held at zero debt. Any declaration depending on
`sorryAx` or on a non-standard axiom fails `--check`; that includes native trust
(`native_decide`, which mints per-declaration `._native.` axioms). There is no baseline or
allowlist. `Interop/` is excluded here: each sub-project's CI job sweeps the roots of its
default libraries with the same `--check`. The `VCVioAxiomSweepTestFixtures` library carries
synthetic taint for the tool's own tests and is deliberately excluded from every
aggregate. Pull-request and merge-queue runs skip the tool's self-test, and the init sweep's,
unless `scripts/`, the toolchain, the manifest, the lakefile or the build workflow changed: their
fixtures depend on nothing else, so the result is the one the last nightly run recorded. The
nightly and manual runs always run them, as does a build on `main`; the sweeps themselves run
everywhere.

The sweep cannot see a declaration added with `debug.skipKernelTC` set, or through
`addDeclWithoutChecking` or `addDeclCore`: the kernel never checked it, and it depends on no
axiom. `uv run --no-project --python 3.12 python ./scripts/check-kernel-bypass.py` runs PolyFun's
checker, which rejects these routes in every Lean file the repository tracks, outside comments.
Setting the option to `false` is allowed. The check reads source text, so it cannot see code that
builds the option name at run time.

Scheduled and manually dispatched builds also run `lake env leanchecker --fresh` on `ToMathlib`,
`VCVio`, `LatticeCrypto` and `Extern`. The checker reads the built oleans of each root and its
imports and replays their declarations in a fresh kernel environment. Replay can catch errors
that the axiom sweep misses when a declaration bypasses the kernel during compilation. Lean
skips constants marked `unsafe` or `partial`. Each root has its own job, summary and elapsed
time, so a failed root can be retried independently.

`HashSig` and `Examples` import the SHAKE-128s proofs, and a standard hosted runner has not
completed their replay. A manual run with `replay_shake128s=true` adds both jobs. A failure
in either job does not fail the run. On a manual run of the
[VCVioFrontier workflow](.github/workflows/frontier.yml), set `replay_frontier=true` to
replay the production root on its own toolchain.
These optional replays record elapsed seconds, peak resident memory in KiB and exit status
in the job summary.

`uv run --no-project --python 3.12 python ./scripts/check-comment-fences.py` enforces one rule over every Lean source the
repository tracks or would track — tracked files plus untracked ones that are not ignored, the
vendored `third_party/` tree excluded and the lakefile included: a block comment that begins
its line must be the last thing on the line where it ends. A declaration written after the `-/`
of the docstring that documents it parses, builds and runs, and a reader scanning the left
margin does not see it. Two passes miss that, for two different reasons, and they are easy to
confuse. `lake lint -- --style-only` runs Mathlib's four text-based linters, none of which has
any notion of a comment. `linter.style.whitespace` is not part of that pass at all: it is a
syntax linter that runs during elaboration under the package's `weak.linter.mathlibStandardSet`,
and its warnings fail CI through the build log and `scripts/check-warning-log.py`. It does
reject a command that does not start at the beginning of a line, and it does report the `/-`
and `/-!` forms of this shape — but it is silent on the `/--` form, because a doc comment is
part of the command it documents, so the command starts at the `/--`, at column 0. So this gate
is the only thing that sees the doc-comment form anywhere; over the six proof and three test
libraries it deliberately repeats for the other forms what the whitespace linter already says;
and in two further places it is the only check that can *fail* on any form of the shape, for
two different reasons. `lakefile.lean` is elaborated by Lake from `import Lake`, with no
Mathlib linter registered. `scripts/`
is built on every pull request, but nothing there imports Mathlib, so the `weak.` option is
silently dropped and the linter is never registered — one Mathlib import in one axiom-sweep
fixture would flip that. In `Interop/` the linter runs and each sub-project's job fails on its
warnings, but only for the modules that the sub-project's lakefile lists. A block comment that
opens part-way into a line is untouched however many lines it spans — that is an annotation
inside an expression, a field or a tactic block, and wrapped field docstrings of that shape are
common here. The rule is positional, so it also rejects five shapes that hide nothing: a
comment at column 0 in front of a term, a structure field, a tactic or a list element, each of
which Lean lets begin at column 0 when the enclosing indentation has run out, and a comment at
column 0 whose line ends inside a second, still-open comment. Those five are clean Lean and are
asserted, as rejections, in the fixture matrix. Not covered: a declaration indented on its own
line, which the whitespace linter reports in the built libraries *unless* a margin docstring
precedes it, in which case nothing reports it anywhere; a comment that starts mid-line; two
declarations on one line; and a declaration after the closing quote of a multi-line string,
which is the same hiding with a different delimiter and which `lakefile.lean`, a user of
multi-line strings, could grow. The baseline is zero with no exception list;
`scripts/test-comment-fences.sh` carries the fixtures, including the shapes the rule knowingly
does not reach.

`./scripts/test-initsweep.sh` and `lake exe initsweep --check` are the companion
gate for what the *binary* does rather than what the kernel accepted. A top-level
constant of non-function type is evaluated when its module is loaded, before any
`main` runs, so

```lean
instance : Fintype limitedPrimitives.Y := inferInstanceAs (Fintype (Bytes 16))
```

builds a `Finset` of `2 ^ 128` vectors at start-up in every executable that
imports the module — while elaborating cleanly and passing the build, the
linters, every boundary ratchet and the axiom sweep. `lake exe initsweep --check`
flags a constant when the module initialiser evaluates something for it (its own
value, because the compiled declaration takes no parameters, or an `initialize`
body registered for it) and that value either names one of the enumeration entry
points listed in `scripts/InitSweep.lean` or names a *builder* of an enumeration
class (`Fintype`, `FinEnum`) — an instance constructor or an instance that takes
arguments, as opposed to an already-materialised nullary instance such as
`Bool.fintype`, which costs a pointer copy and is deliberately not counted. The
second disjunct is what makes the check a class test: writing the instance the
elaborator would have found (`:= Pi.instFintype`) names none of the entry points
and builds the same enumeration. The same sweep also walks the compiler-generated
declarations the module initialiser assigns beside its constants, because a
parameterless *specialisation* lifted out of a function is initialised at load and
has no environment constant to read; those are tested by what the functions in
their mangled name consume.

Marking the instance `noncomputable` is *not* a fix: it removes the instance's
own compiled code and leaves the compiled auxiliary that carries the enumeration,
which is the constant the gate names. Adding a parameter is not reliably a fix
either — `def cardY (_u : Unit) : Nat := Fintype.card T` still enumerates `T` at
load, through the specialisation the compiler lifts out of it. Route the
finiteness argument through `Fintype.ofFinite` instead, whose `Prop`-valued
`Finite` argument leaves nothing compiled at all.

The baseline `scripts/init_sweep_baseline.json` is a list of accepted constant
names, each with a scope attached, rather than a per-library ceiling: accepting one benign instance costs
exactly that name and leaves every other constant of its library at zero. It
holds nine rows today; `scripts/InitSweep.lean` lists what each one does at load,
read off the emitted C, including the two that turn out not to be initialised at
all. A row is scoped to one constant under one library, so the same name flagged
under another root, or gaining a new entry point, is still a regression. Adding a
row is the escape hatch and needs an argument in review;
`lake exe initsweep --update-baseline` writes it and preserves the rows of
libraries the run did not sweep. `VCVioInitSweepTestFixtures` carries seven
hazard modules, one per route by which loading a module can build an enumeration,
one negative control per clause of the predicate, and the baseline's accept /
drop / narrow / widen / re-scope / preserve behaviour; like the axiom-sweep
fixtures it is kept out of every aggregate.

The gate cannot see how *large* an enumeration is, and it does not look at values
whose size is an argument rather than a type (`List.range n`,
`Array.replicate n x`); `scripts/InitSweep.lean` lists what that leaves open,
with the occurrences of each in the current tree.

After adding new `.lean` files: `./scripts/update-lib.sh` (CI's `scripts/check-imports.sh`
fails when a regenerated umbrella would differ from the committed one).

Lean toolchain and Mathlib must stay in sync (both currently `v4.37.0`); the bump procedure
is in `CONTRIBUTING.md`. Mathlib's file-length linter is enabled at 1500 lines. Split
files by responsibility before crossing that limit; retain an import façade when an existing
module path forms part of the public API.

## Further Reading

Before working in a specific area, read the relevant guide in `docs/agents/`:

- **Interaction runtime and UC integration**: [`docs/agents/interaction.md`](docs/agents/interaction.md)
- **Interop with Rust verification frontends (hax, aeneas)**: [`docs/agents/interop.md`](docs/agents/interop.md)
- **LatticeCrypto layout and workflows**: [`docs/agents/lattice.md`](docs/agents/lattice.md)
- **OracleComp / SubSpec / SimSemantics**: [`docs/agents/oracle-comp.md`](docs/agents/oracle-comp.md)
- **Query tracking / weighted cost / expected runtime**: [`docs/agents/query-tracking.md`](docs/agents/query-tracking.md)
- **Polynomial time: the definition, how to prove it, and what it rules out**:
  [`docs/design/computational-complexity.md`](docs/design/computational-complexity.md)
- **SLH-DSA algorithms, security theorems and validation**: [FIPS 205 source guide](docs/agents/slh-dsa.md)
- **Probability reasoning (EvalDist, ProbComp)**: [`docs/agents/probability.md`](docs/agents/probability.md)
- **Converting code written against the removed discrete `Pr[…]` API**: [`docs/agents/probability-migration.md`](docs/agents/probability-migration.md)
- **Crypto primitives and reductions**: [`docs/agents/crypto.md`](docs/agents/crypto.md)
- **Forking lemmas and black-box finders (seeded / replay / coordinate-wise / threshold)**: [`docs/agents/forking.md`](docs/agents/forking.md)
- **Rewinding: reset policies, finders against frozen reruns, transcript recovery, query cost**: [`docs/agents/rewinding.md`](docs/agents/rewinding.md)
- **End-to-end crypto examples**: [`docs/agents/end-to-end-examples.md`](docs/agents/end-to-end-examples.md)
- **Program logic tactics**: [`docs/agents/program-logic.md`](docs/agents/program-logic.md)
- **All notation**: [`docs/agents/notation.md`](docs/agents/notation.md)
- **Proof workflows (game-hopping, reductions)**: [`docs/agents/proof-workflows.md`](docs/agents/proof-workflows.md)
- **Gotchas and troubleshooting**: [`docs/agents/gotchas.md`](docs/agents/gotchas.md)
- **What module and declaration docstrings contain, and how to keep them true**:
  [`docs/agents/docstrings.md`](docs/agents/docstrings.md)
- **Writing documentation, docstrings and PR text (advice, not a gate)**:
  [`docs/agents/writing.md`](docs/agents/writing.md), with the
  [writing workflow](docs/agents/write-technical-prose.md) and the
  [vocabulary](docs/agents/writing-vocabulary.md)
- **Module visibility and the PolyFun façade**: [`docs/agents/module-system.md`](docs/agents/module-system.md)
- **Upstream alignment ledger (what Mathlib/core/cslib/PolyFun already own, with verdicts)**:
  [`docs/reading/upstream-alignment.md`](docs/reading/upstream-alignment.md)
