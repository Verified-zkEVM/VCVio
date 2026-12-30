# Denotational Probability Semantics

> Status: accepted design baseline, 2026-08-21.
>
> This document records the decision reached from
> [`probability-semantics-landscape.md`](probability-semantics-landscape.md) and the executable
> evidence in [`measure-semantics-spike.md`](measure-semantics-spike.md). It is the default for new
> probability-semantics work and resolves the recommendations tracked in
> [VCVio issue #532](https://github.com/Verified-zkEVM/VCVio/issues/532); the landscape remains the
> evidence ledger.

## Decision

VCVio uses a stratified semantics rather than one carrier that imitates every property of a
discrete subprobability distribution (the retired `SPMF` type):

| Need | Canonical semantic object |
|---|---|
| Qualitative possible returns | PolyFun/Lean return-support and weakest-precondition interfaces |
| Closed, lossless computation | Mathlib `Measure α` plus `IsProbabilityMeasure` |
| Computation parameterized by environment or state | Mathlib `Kernel ρ α` / `Kernel σ (α × σ)` |
| Explicit option, exception, or writer effect | Total measure on `Option α`, `Except ε α`, or `α × ω` |
| Returned values of a possibly nonterminating computation | Subprobability `Measure α` obtained by discarding cutoff mass |
| Finite and infinite execution traces | Probability measure on paths, constructed from measurable kernels |
| Executable exact finite sampling | `FinRatPMF.Raw`; this is an implementation representation, not the denotation |
| Proof-facing probability notation | `Pr{...}[...]`, the expectation of an event's indicator under the measure interpretation `ExpectationWP`; `prEvent_eq_evalDist_map` relates it to `𝒟[...]` |

Plain Mathlib measures and kernels are the semantic boundary. VCVio does not introduce a global
`Monad Measure`, nor wrap measures merely to make unrestricted Lean functions look measurable.
Where a missing general-purpose lemma or measurable-space instance is needed, it is staged in
`ToMathlib` for now.

## Public surfaces

### Free polynomial programs

PolyFun's `PolyFun.PFunctor.Measure` and `PolyFun.PFunctor.Free.Measure` provide:

- `PFunctor.AnswerMeasure`, assigning a probability measure to each operation's answer type;
- `PFunctor.FreeM.denote`, with `pure` interpreted by `Measure.dirac` and an operation interpreted
  by `Measure.bind`;
- a bind law for discrete operation answers, which needs a measurable continuation unless the
  intermediate result type is discrete as well;
- a one-operation continuous composition theorem whose measurability and probability hypotheses
  are explicit;
- `IsProbabilityMeasure` for every discrete-answer program.

Semantic definitions take `PFunctor.AnswerMeasure` directly. An oracle specification's answer
measures, `OracleSpec.AnswerMeasure`, are this class on the discrete σ-algebra of each answer type,
and `OracleSpec.UniformAnswerMeasure` adds that each of them is uniform.

### Monad transformer stacks

[`VCVio/EvalDist/MeasureSemantics.lean`](../../VCVio/EvalDist/MeasureSemantics.lean) packages a
lossless interpretation as `ProbabilitySemantics m`. Transformer semantics do not erase effects:

- `optionT` denotes the underlying `m (Option α)`;
- `exceptT` denotes the underlying `m (Except ε α)`;
- `writerT` denotes the underlying `m (α × ω)`;
- `readerTKernel` is a kernel from environments to results;
- `stateTKernel` is a kernel from initial states to result/final-state pairs.

This is deliberately not a family of global `MonadLiftT` instances. There is no canonical reader
environment or initial state, and flattening option/error immediately would choose a failure policy
before a proof asks for one. Proofs can observe the enriched measure with Mathlib events and maps;
`Measure.dropNone` is the explicit success-only observer.

### Possible nontermination

PolyFun defines the measures of a resumption in `PolyFun.PFunctor.Resumption.Measure`.
[`VCVio/EvalDist/ResumptionMeasure.lean`](../../VCVio/EvalDist/ResumptionMeasure.lean) exports
them with VCVio's measure semantics. For discrete answers the following laws hold.

- `truncateMeasure k computation : Measure (Option β)` has total mass one. The outcome `none`
  records a run that needs another query after `k` answers.
- `outputMeasure k computation : Measure β` discards the cutoff mass and has total mass at most one.
- `returnedMeasure computation : Measure β` is the supremum of the increasing output measures.
  For any measurable event, `returnedMeasure_apply` gives its probability as the supremum of
  the finite observations. The missing mass is the probability of never returning.

If the computation itself returns an optional value, a returned `none` appears as `some none`
in the truncation. The output measures count that return, just as they count a returned error.

For a finite program with a uniform total-query bound, `truncateMeasure_toResumption`,
`outputMeasure_toResumption`, and `returnedMeasure_toResumption` identify these observations
with its ordinary `FreeM.denote` measure. The bound ensures that no branch exceeds the selected
fuel. [`Examples/ResumptionRejection.lean`](../../Examples/ResumptionRejection.lean) instead
has arbitrarily long finite runs: its cutoff mass is `4⁻ᵏ`, and its limiting returned measure
is uniform on three outcomes with total mass one.

The infinite-trace layer is intentionally not fabricated from arbitrary `Resumption` values.
PolyFun resumptions are probability-free and their continuation functions are arbitrary Lean
functions. A trace law therefore needs a measurable presentation of the coalgebra: measurable
state and observation spaces, a Markov transition kernel, and compatible finite marginals. Once
that interface exists, Mathlib's Ionescu--Tulcea trajectory kernel or projective-limit machinery is
the intended construction.

## The measurability rule

The decisive boundary is simple:

- a function out of a discrete measurable space is automatically measurable;
- an arbitrary Lean continuation out of a continuous answer type is not;
- a `Kernel α β` is exactly a measurable function `α → Measure β` and therefore carries the proof
  needed for composition.

Consequently, VCVio promises ergonomic monadic equations for discrete programs and kernel-based
composition for continuous/state-indexed semantics. It does not promise a universal
`FreeM.denote_bind` theorem for continuous interfaces without a measurable-program invariant.

`FreeM.denote` explicitly assigns zero measure to an operation whose denoted continuation is
not almost everywhere measurable. Its universal subprobability bound follows by splitting this
case from measurable Giry composition. `denote_liftBind` and `evalDist_liftBind` require the
measurability premise; `denote_liftBind_of_not_aemeasurable` exposes the zero case. Zero here is
the specified interpretation of an invalid continuation, not a proof that a valid program
diverges or returns an abort.

`VCVioTest/MeasurabilityBoundary.lean` gives a finite separating example. Its answer type contains
two bits but has only trivial measurable sets. Every branch returning the underlying discrete
bit is individually a Dirac probability measure; the family of branch laws is not almost
everywhere measurable, and the composed program has zero measure. A constant continuation over
the same operation remains lossless. This rules out inferring a probability measure merely from
lossless operations and lossless individual continuations.

The explicit fallback also avoids depending on an upstream convention outside the measurable
fragment. At Mathlib `e06eff5f95374108acfaf19f1ff7473aa7771df2`,
[`Measure.map`](https://github.com/leanprover-community/mathlib4/blob/e06eff5f95374108acfaf19f1ff7473aa7771df2/Mathlib/MeasureTheory/Measure/Map.lean)
assigns an arbitrary Dirac mass to a non-almost-everywhere-measurable pushforward of a nonzero
measure. When the codomain is itself a space of measures, that convention alone supplies no
subprobability bound after `Measure.join`. The guarded fold and its finite counterexample were
spike-tested on both the 4.33.1 dependencies of the time and that isolated 4.34.0-rc2 candidate.

This is also why merely fixing the output type does not solve the coalgebraic problem. The state
transition itself must be measurable. Kernel construction sites expose that obligation, and the
resulting kernels compose using Mathlib's existing laws.

## Proof-facing compatibility

The migration was denotation-first, not notation-first:

1. Existing `Pr[...]`, support, finite-sum, and crypto theorem statements continued to elaborate
   during migration under a deprecated finite probability API, which has since been removed.
2. `Pr{...}[...]` and `evalDist` are the default proof-facing probability surface.
3. Correspondence lemmas reinterpreted old finite theorems as facts about `Measure` until each
   consumer was converted. Each discrete statement was deleted with its last consumer rather than
   kept as a compatibility layer (gotcha 18), so expectation, total variation and Rényi
   divergence are stated on measures.
4. Continuous, conditional, stateful, or process semantics use `Measure`/`Kernel` directly.

The current gates cover a continuous Gaussian query and continuation, effect-preserving
transformers, reader/state Markov kernels, and finite plus limit observations of a delayed
resumption. The PMF/measure-equality, discrete-event, and one-time-pad transport gates were
retired with the discrete layer.

## Representation policy

New code follows these rules:

1. Use `Measure`, `ProbabilityMeasure`, and `Kernel` names from Mathlib in semantic statements.
2. Use `Measure.sum` and `Measure.dirac` for new discrete distributions unless an executable
   representation is the actual subject.
3. Do not use Mathlib's `PMF` in a declaration. No declaration in the libraries uses it
   directly, and the `usesPMF` linter reports any that does (see *Deprecation and
   migration tracking*).
4. Keep `FinRatPMF.Raw` for computation. Its native denotation is a finite sum of weighted Dirac
   measures, with pure, measurable bind, rational event evaluation, and total mass laws.
5. Put missing general measurable-space instances and Mathlib-facing lemmas in `ToMathlib`.
6. Do not open Mathlib, Lean, or cslib contributions during this design migration. A
   probability-free improvement that belongs intrinsically to PolyFun may be proposed there, but
   VCVio-specific probability policy stays in VCVio.

## Deprecation and migration tracking

Upstream is retiring `PMF`, and this is visible in the pinned tree rather than only in a proposal:
`Mathlib/Probability/ProbabilityMassFunction/` deprecates `PMF.bernoulli` and `PMF.binomial` in
favour of `ProbabilityTheory.bernoulliMeasure` and `ProbabilityTheory.binomial`. The core,
`toOuterMeasure`, and `toMeasure` are not marked as of Mathlib `v4.35.0-rc3`; mathlib4#42821
("chore: deprecate PMF") was open on 2026-10-03. The direction is settled; only pacing is open.

VCVio's own discrete layer is retired. The `SPMF` type, `evalSPMF`, the scalar evaluation
functions and the classes that interpreted them were deprecated during the migration and then
removed; the [migration guide](../agents/probability-migration.md) maps each retired name to its
replacement. Mathlib owns `PMF`, so a downstream module cannot add a `deprecated` attribute to it.
Instead, VCVio's `usesPMF` environment linter
(`ToMathlib/Lint/UsesPMF.lean`) reports every declaration whose type or value refers to
`PMF` directly. No declaration does, and [`scripts/nolints.json`](../../scripts/nolints.json) holds
no exception for this linter, so a new use fails `lake lint`.

The tracking is by declaration rather than by source text, which is closer to the actual semantic
dependency: changing the spelling of a type or moving a line does not clear a finding, while
removing `PMF` from a theorem does.

## Local Mathlib-facing utilities

The `ToMathlib` surface is intentionally small. Each entry below was checked against the pinned
Mathlib tree, and each carries the condition under which it should be deleted.

| Local declaration | Upstream status (checked 2026-10-03 against Mathlib `v4.35.0-rc3`) | Delete when |
|---|---|---|
| `BitVec` discrete instances | `MeasurableSpace/Instances.lean` covers `Bool`, `ℕ`, `ℤ`, `ℚ`, `Fin n`, `ZMod n`; not `BitVec` | `BitVec` joins that file |
| `Option` coproduct measurable space | Mathlib has `Sum.instMeasurableSpace`; no `Option` counterpart found | an `Option` instance lands upstream |
| `Except` coproduct measurable space | `Except` is its own inductive (`Init/Prelude.lean`), not `Sum`, so `Sum.instMeasurableSpace` does not apply | an `Except` instance lands upstream, or `Except` is redefined via `Sum` |
| `Measure.dropNone` | Agrees with `Measure.comap some` by `Measure.dropNone_eq_comap_some`; native `OptionT` semantics uses `comap` | downstream compatibility and the Giry-bind normal form no longer need the local name |
| `Measure.bind_mono_right`, `Measure.iSup_apply_of_monotone` | no counterpart found: Mathlib has no `Measure.bind` monotonicity lemma, and no measure-specific `iSup`-applied-to-a-set lemma for monotone families | either lands upstream |

**The `dropNone` overlap is explicit.** The local measurable embedding for `some` makes
`Measure.comap_apply` compute without exposing its guarded definition, and
`Measure.dropNone_eq_comap_some` identifies the two measures. Native `OptionT` semantics therefore
uses Mathlib's `Measure.comap some`. The `dropNone` bind presentation remains a useful compatibility
and proof normal form because it composes directly with the Giry bind; it is no longer a competing
semantic construction. The corresponding `ExceptT` semantics uses `Measure.comap Except.ok`
directly and shares the same successful-output interpretation without introducing a `dropError`.

These declarations should track upstream naming and hypotheses closely. No VCVio-specific oracle
policy belongs in this layer.

## Settled questions

- **Total outcome or subprobability result?** Both, at different observation layers: effects use a
  total outcome measure; success-only and termination observations use a submeasure.
- **Failure or divergence?** Returned failure is data. Divergence is missing output mass. Cutoff is
  an approximation marker, not either one.
- **Point distribution or measure-valued query specification?** Measure-valued
  (`PFunctor.AnswerMeasure`) is the general semantic capability; there is no pointwise `PMF`
  specification.
- **Discrete measurable spaces?** Install concrete lawful instances, such as `BitVec`, and
  coproduct/product constructions. Do not install a blanket finite-type instance that could
  compete with Borel structures.
- **How does state compose?** As a kernel retaining final state, not by fixing an initial state and
  pretending that evaluation is a monad morphism.
- **Does proof notation change?** `Pr{...}[...]` is the proof notation, and the measure
  interpretation gives it its meaning. The discrete `Pr[...]` stayed available during the
  migration, with deprecation diagnostics and measure correspondence theorems, and was removed at
  its end.
- **What owns infinite computation structure?** PolyFun owns probability-free resumptions,
  truncation, and coalgebra. VCVio supplies their probabilistic interpretation; Mathlib supplies
  kernels and measure extension theorems.

## Remaining work

The following are implementation questions, not reasons to reopen the architecture:

1. prove the returned-measure fixpoint/continuity laws and formulate almost-sure termination;
2. formulate the smallest measurable-coalgebra interface that yields finite prefix kernels and an
   Ionescu--Tulcea trace law;
3. relate the reader and state kernels (`readerTKernel`, `stateTKernel`) to core `wp`, through
   which events and expectations are read under `ExpectationWP`;
4. extend the native finite rational measure API to distributional quotient semantics and further
   executable samplers; the raw sampler and uniform oracle evaluator have direct measure
   denotations and final-event agreement laws;
5. reassess local utilities at every Mathlib/PolyFun/cslib/toolchain update and delete them as soon
   as stable upstream surfaces subsume them.

Higher design churn is acceptable while completing these items. Compatibility is required at the
proof-facing boundary, not for internal representations that upstream is already steering away
from.
