# Module Boundaries and the PolyFun Façade

This guide records the intended long-term boundary between PolyFun and VCVio
under Lean's module system. It is the decision record for visibility,
`import all`, and the `OracleComp`/`PFunctor.FreeM` relationship.

The normative language behavior is described by Lean's
[Source Files and Modules](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/)
reference. In particular:

- a plain `import` exposes the dependency's public scope only in the importing
  module's private scope;
- a `public import` also re-exports that public scope;
- `import all` exposes the imported module's private scope;
- a public definition is opaque to importers unless its body is deliberately
  exposed; and
- the type of a public declaration may mention only public names.

## Architectural decision

VCVio is a thin, opinionated façade over PolyFun, rather than either a second
generic free-monad library or a sealed wrapper that hides PolyFun completely.

PolyFun owns domain-independent structure:

- polynomial functors, lenses, handlers, and `PFunctor.FreeM`;
- reusable handler transformations such as target lifting, before/after
  instrumentation, and writer tracing;
- interaction trees, observations, fairness predicates, processes, and UC
  structural laws;
- measure interpretations of those constructions: the measure semantics of
  monads and of free programs, kernel handlers, path measures, couplings,
  uniform measures and expectation algebras, with the Mathlib-facing lemmas
  staged in its `ToCslib` library; and
- public equations needed to reason about those abstractions without opening
  private definitions.

VCVio owns cryptographic specialization:

- `OracleSpec`, `OracleQuery`, `OracleComp`, `QueryImpl`, and established
  oracle notation;
- the probability notation (`𝒟[·]`, `Pr{…}[…]`, `=ᵈ`), uniform sampling
  (`$ᵗ`, `SampleableType`), oracle answer measures and the measure semantics
  of `OracleComp`;
- support semantics, probability lemmas about oracle computations,
  uniform-oracle policy, query accounting, and program logic;
- cryptographic games, reductions, and examples; and
- compatibility names that keep existing oracle-facing developments stable.

Generic code should accept `PFunctor`, `PFunctor.Handler`, or
`PFunctor.FreeM` directly. Oracle- and cryptography-facing code should use the
VCVio names. `OracleComp spec` remains definitionally the free monad on
`spec.toPFunctor`. `QueryImpl` is a one-field structure of its own that
converts to the generic handlers with `toHandler` and `ofHandler`.

The generic measure semantics lives in PolyFun, in `Measure` companions
beside the constructions it interprets, under the names VCVio uses:

- `PolyFun.Control.Monad.Measure` and `PolyFun/Control/Monad/Measure/` hold
  the measure semantics of monads: `EvalDistSemantics`, `evalDist`, `prEvent`,
  `prFail`, `EvalDistEq`, the deterministic, lossless, failure, `OptionT`,
  `ExceptT` and `SemanticsVia` readings, couplings and the relational program
  logic over them, uniform measures, and the expectation algebra;
- `PolyFun.PFunctor.Measure`, `PolyFun.PFunctor.Free.Measure` and
  `PolyFun/PFunctor/Free/Measure/` hold `PFunctor.AnswerMeasure`,
  `PFunctor.FreeM.denote`, kernel handlers, path measures and the
  `EvalDistSemantics` instances of free programs, and
  `PolyFun.PFunctor.Wiring.Measure` interprets polynomial wiring by kernels;
- `PolyFun.PFunctor.Resumption.Measure` gives the distribution at a query bound and the
  limiting measure of returned values. VCVio also exports these through
  `VCVio.EvalDist.ResumptionMeasure`.
- `ToCslib/MeasureTheory/` and `ToCslib/Probability/` stage the lemmas about
  Mathlib's and core's types: subprobability measures and kernels, the
  measurable structures of `Option`, `Except` and `Prop`, couplings, and
  `uniformOn`.

Import the PolyFun and ToCslib modules directly. For VCVio's notation, import
`VCVio.EvalDist.Defs.Measure.Core` for `𝒟[…]`, `VCVio.EvalDist.ProbabilityNotation`
for event probabilities, and `VCVio.EvalDist.EvalDistEq` for equality in distribution.
Oracle conventions,
sampling, the notation and everything security-facing stay in VCVio. The
`OracleSpec.AnswerMeasure` name is a definitional abbreviation of
`PFunctor.AnswerMeasure` on `spec.toPFunctor` with the discrete σ-algebra on
answers. `OracleSpec.UniformAnswerMeasure` extends it with the law that each chosen
measure is uniform; it carries no finite or inhabited data, and oracle-level uniform
interpretations are explicit (`UniformAnswerMeasure.ofFiniteNonempty`) rather
than derived from finiteness.

Do not add a conversion instance whose target is headed by the reducible
expression `spec.toPFunctor`. Such an instance can unify with unrelated
polynomial functors and pollute generic typeclass search. Prefer a definitional
alias when the concepts are identical, or an explicit conversion when they
are not.

## Import policy

Never use `import all PolyFun.…` or `import all ToCslib.…` in this repository.
`ToCslib` is PolyFun's staging library, measure-theoretic lemmas included. If
VCVio needs a PolyFun implementation detail, add an intrinsic public law or a
deliberately exposed definition to PolyFun, then use a plain or public import.
The script `scripts/check-polyfun-boundary.sh` enforces this package boundary.

Within one package, `import all` is still available for a proof module that
proves a public API theorem about a private implementation in a sibling
module. It is not a substitute for an application theorem that ordinary
consumers will also need.

Choose imports as follows:

| Need | Import form |
| --- | --- |
| Dependency used only by this module's implementation or proofs | `import` |
| Dependency appears in the public API or should be re-exported | `public import` |
| Exported tactic/elaborator dependency | `public meta import` |
| Same-package proof of a deliberately private implementation | `import all` |

## Public definitions and definitional equality

Default to an opaque public definition plus public equations. Typical API
laws are constructor equations, application lemmas, extensionality lemmas,
and characterization `…_iff` theorems. Mark a definition `@[expose]` only when
downstream definitional equality is an intentional part of the API and a
theorem would materially obstruct ordinary use.

In Lean 4.34 a theorem written with syntactic `:= rfl` requests automatic
definitional-equality registration. For an exported theorem, that registration
requires the unfolded definitions to be exposed. An ordinary theorem proof
such as `:= by unfold operation; rfl` can instead prove a public propositional
equation while keeping `operation` opaque to importers. Choose which contract
the consumer needs before adding exposure; exported theorem proofs alone do
not require exposing their implementation dependencies. Exercise the equation
through an ordinary import after narrowing the boundary.

The [API-boundary campaign ledger](../reading/api-boundary-campaign.md) records
consumer evidence, intentional reducers, instance leaks, and upstream blockers.

The definitional identities among the semantic definitions (`evalDist`,
`PFunctor.FreeM.denote`, `prEvent`, `support`) are an implementation
detail of `VCVio/EvalDist/**` and `VCVio/OracleComp/**`. Proofs inside those
directories may close by `rfl` across them; everywhere else
(`CryptoFoundations/`, `Examples/`, `LatticeCrypto/`, `HashSig/`, the tests)
crosses the boundary through the public equation lemmas
(`PFunctor.FreeM.evalDist_eq_denote`, `prEvent_def`, `PFunctor.FreeM.support_eq_liftM_univ`),
so the semantics can be re-implemented without touching downstream proofs.
Existing downstream `rfl` uses are grandfathered rather than a precedent; a
review may ask a new one to go through the equation lemma.

`@[reducible]` stays on the type-level constructors (`OracleComp`,
`OracleSpec.toPFunctor`, `ofFn`, `unifSpec`, `ProbComp`, `QueryImpl`): their
instance discrimination keys depend on it. It is not a substitute for
`@[expose]` on a value-level definition, and a value-level definition that is
reducible only so that a downstream `rfl` works is a sign that the equation
lemma is missing.

### Visibility and transparency are separate

Four mechanisms that are easy to conflate control different parts of an API:

| Mechanism | Question it answers |
| --- | --- |
| `public` / `private` and the import form | May the importing module name the declaration? |
| `@[expose]` | Is the body available to an ordinary importer for reduction? |
| `@[reducible]`, `@[instance_reducible]`, `@[implicit_reducible]` | At which `isDefEq` transparency modes may an available body unfold? |
| Public equations | Can clients cross the boundary propositionally without unfolding it? |

An exposed body is not necessarily reducible during proof automation, and a
reducibility attribute cannot make an unavailable body appear. Likewise,
`import all` can make same-package implementation declarations available, but
does not change their reducibility status. It therefore cannot repair a term
that is well-typed only at a stronger transparency mode. Both
`PolyFun.PFunctor.Basic` and `VCVio.OracleComp.OracleSpec` deliberately expose
their relevant definitions, so the coproduct problem is a reducibility and
normal-form problem, not a module import problem.

Lean's useful transparency ladder here is:

- `.reducible` unfolds only `@[reducible]` declarations and is used for many
  speculative matches in tactics;
- `.instances` additionally unfolds `@[instance_reducible]` declarations,
  including ordinary instance definitions;
- `.implicit` additionally unfolds `@[implicit_reducible]` declarations and
  is used to check implicit and instance-implicit arguments; and
- `.default` also unfolds ordinary semireducible definitions and is used when
  checking user-written terms more aggressively.

Broader reducibility is not automatically better. In particular, definitions
that determine typeclass discrimination keys must not be made locally
reducible after their instances have been indexed. Prefer the narrowest stable
normal form that makes the intended dependent types well-formed.

### Choosing between an abbreviation and a structure

| The type and its representation | Form |
| --- | --- |
| Same instances, notation and coercions, and code may see through it | `abbrev` |
| Different instances, notation or coercions | One-field structure with `toFun`-style projection, `ext` and application lemmas |
| Recursively defined predicate | `inductive` |
| Value whose body is not part of the contract | Unexposed `def` with stated equations; never for an instance |

An `abbrev` over a function type lends its instances to that function type, because
instance search unfolds it: `HAdd` on handlers was found for ordinary functions.
Mathlib has converted `Set`
([#41506](https://github.com/leanprover-community/mathlib4/pull/41506)), `FreeMonoid`
([#45212](https://github.com/leanprover-community/mathlib4/pull/45212)) and other synonyms with
their own instances to one-field structures, places the structure at the lowest layer with
abbreviations above it
([#45407](https://github.com/leanprover-community/mathlib4/pull/45407),
[#45508](https://github.com/leanprover-community/mathlib4/pull/45508)), and replaces
`irreducible_def` by `no_expose` definitions with public lemmas
([#45063](https://github.com/leanprover-community/mathlib4/pull/45063)). `QueryImpl` and PolyFun's
`Handler` follow the second row.

### Implicit transparency in Lean 4.33

With `backward.isDefEq.respectTransparency.types` enabled, the type of a value
assigned to a metavariable must itself check at `.implicit` transparency. A
goal can therefore elaborate at `.default`, yet be unusable by `rw`, `simp`,
or a tactic-generated metavariable because a dependent type still needs an
ordinary semireducible wrapper to unfold. This is a useful invariant: it finds
terms whose apparent type correctness depended on proof automation silently
using a much stronger transparency mode.

For a focused diagnosis, put the smallest reproducer under:

```lean
set_option linter.tacticCheckInstances true

example ... := by
  ...
```

The linter checks every tactic goal at `.implicit` and reports ordinary
definitions that only the successful `.default` check unfolded. Fix the owner
of the unstable normal form. Depending on whether unfolding is part of the
API, that normally means using a public equation, spelling a primitive
dependent recursor directly, or marking the smallest intentional wrapper with
the appropriate reducibility attribute. Do not globally change the status of
core eliminators, disable the transparency check, or use `import all` as a
substitute.

The repository's own instance of the last option is
`attribute [implicit_reducible] OracleSpec` in `VCVio/OracleComp/OracleSpec.lean`:
the one-field wrapper `ι → Type v` has to unfold when a dependent type or an
instance-implicit argument is checked at `.implicit`, and the comment on the
attribute names the library proofs that fail without it. It is not there for
instance synthesis, which finds the semantics instances at the erased
`PFunctor.mk` literal on its own (`VCVioTest/PFunctorFacade.lean` checks
this). The `attribute [local implicit_reducible]` lines on `PFunctor.Idx`,
`PFunctor.sigma`, `PFunctor.FreeM.bind`, and `FreeMonoid` in individual files
are the same device applied where a single proof needs it; each one was checked
to be load-bearing before being kept.

Use `#guard_msgs` only when the test is meant to preserve an expected
diagnostic; do not wrap a passing regression canary with it.

### The PolyFun–OracleSpec coproduct seam

`OracleSpec ι` intentionally remains the dependent family `ι → Type`, while
`spec.toPFunctor` packages the same data as `⟨ι, spec⟩`. This middle ground is
useful: oracle code gets `Domain`, `Range`, function application, and existing
typeclass indices, while generic code gets the actual `PFunctor`. The
`toPFunctor` / `ofPFunctor` round trips are definitionally equal, so a new
wrapper structure or a wholesale conversion to `PFunctor` would add migration
cost without strengthening the abstraction boundary.

The sensitive operation is coproduct. A nested handler response contains a
type such as

```lean
((spec₁ + spec₂) + spec₃).Range (.inl (.inr t))
```

PolyFun previously represented its direction family through the ordinary
wrapper `Sum.elim P.B Q.B`. Reducing the displayed type then crossed the
oracle `HAdd` projection, the PFunctor `HAdd` projection, and `Sum.elim` before
reaching the primitive dependent recursor. The last wrapper is semireducible,
so the chain could stop at `.implicit`.

`PFunctor.add` writes `Sum.rec` directly and publishes its position and
branch-direction equations. The OracleSpec `HAdd` is a plain instance, so the
`instance` command gives it `instance_reducible`, and its body calls
`PFunctor.add` by name. Using the overloaded `+` inside that instance would
insert another `HAdd.hAdd` projection into the instance's own dependent type;
naming the construction directly keeps the instance well-typed at
`.implicit`.

cslib's simp lemma `PFunctor.add_eq_add` states `P.add Q = P + Q`, making
addition notation the normal form.
A simp set that unfolds `HAdd.hAdd` must exclude `PFunctor.add_eq_add`
(for example, `simp [HAdd.hAdd, -PFunctor.add_eq_add]`): otherwise unfolding
addition and rewriting the named construction back to notation form a loop.

The instance's exact status matters. Explicitly changing it to
`@[implicit_reducible]` removes the `instance_reducible` status used during
instance unification, while changing it to `@[reducible]` makes ordinary
`simp` matching unfold combined specs and destabilizes established support
normal forms. The default instance status occupies the required middle
ground. No global attribute on `Sum.elim`, `Sum.rec`, or `HAdd.hAdd` is needed.

This change is deliberately limited to binary coproduct. `PFunctor.sigma`,
`PFunctor.pi`, products, and their OracleSpec façades also build dependent
families and should be audited with concrete canaries when they appear in
implicit-transparency diagnostics. They are not changed merely because their
definitions look structurally similar.

### How Lean core and Mathlib handle similar cases

Lean core's transparency documentation specifically recommends
`@[implicit_reducible]` for operations used in type parameters and for the two
sides of public `rfl` laws. Core monad transformers such as `StateT`, `OptionT`,
and `ReaderT` follow that pattern. Mathlib applies it selectively as well:
`Quiver.Hom.op` / `Quiver.Hom.unop` are implicit-reducible coercion wrappers,
and `AlternatingFaceMapComplex.obj` is an implicit-reducible construction whose
structure projections occur in dependent categorical types.

Mathlib also contains scoped `backward.isDefEq.respectTransparency... false`
blocks around compatibility-sensitive declarations, especially in categorical
code, so there is precedent for local migration shims. Those blocks document
remaining debt rather than providing a good library boundary for this case:
the PolyFun coproduct has a small intrinsic normal form that works with the
check enabled. `MathlibTest/TacticCheckInstances*.lean` exercises the same
linter used by the canaries here.

Handlers are consumed through application lemmas. `QueryImpl.liftTarget` has the
simp lemma `liftTarget_apply`, and the effectful `preInsert` / `postInsert` and
tracing combinators are used through their public application and factorization
laws.

The compatibility migration uses broad `@[expose] public section`s so current
downstream proofs continue to elaborate. New code should expose individual
definitions instead. Over time, replace broad exposure with explicit laws and
opaque boundaries, module by module, with downstream canaries in place.

When a former `rfl` proof stops working after an import is made public-only,
do not reach immediately for `import all`. First determine which public law is
missing. A small `apply`, `…_iff`, or constructor equation usually documents
the abstraction better and makes all downstream users independent of the
implementation.

Treat a terminal `rfl` immediately after a boundary `rw` or `change` as the
same diagnostic: the public equation got the proof close, but did not produce
the intended public normal form. Close the remaining step with the relevant
application, composition, or extensionality law, or add that law at the owning
module boundary. Constructor equations and definitions whose reduction is an
intentional documented API may still use `rfl` directly.

## The program-logic import boundary

Unary carrier interpretations live in `VCVio/ProgramLogic/Unary/WP/` and consume core's
`Std.WP` API through PolyFun's algebra bridge. Relational carrier interpretations
live in `VCVio/ProgramLogic/Relational/WP/` and use VCVio's coupling interface. Carrier
instances are scoped, so importing either layer does not choose a global semantics.

The program logic uses core's lattice-generic `Std.WP` API and has no `Std.Do` bridge.
See [program-logic.md](program-logic.md#core-wp-and-the-symbolic-rewriter-boundary) for
selection, tactic boundaries, and the v4.35 tracking links.

## Restoring `private` correctly

The module migration changed the meaning of `private`: a public exposed body
cannot retain a reference to a private declaration. Classify each affected
declaration before changing visibility.

1. If it appears in a public type, theorem statement, default argument, or
   deliberately exposed body, it is part of the public dependency closure.
   Give it an intentional public name and docstring, or redesign the public
   declaration so the helper no longer appears.
2. If it is used only in proofs, keep it `private`. Public theorem proofs are
   private module data and may use private proof helpers.
3. If it is an executable helper used only by a public runtime entry point,
   keep the helper `private` and make the entry point opaque when downstream
   callers do not need to unfold it.
4. If it is local example or test scaffolding, keep it private unless the
   example explicitly demonstrates that declaration as reusable API.
5. If callers genuinely need to reduce through it, expose the smallest
   definition and cover it with public laws. Do not enable
   `backward.privateInPublic` or `backward.proofsInPublic`.

Renaming a private helper merely to make it public avoids a name collision but
does not answer whether it belongs in the API. Record intentional promotions
in review; restore all other helpers using the patterns above.

## Validation and coordinated rollout

The boundary has three canaries and one ratchet:

- `scripts/check-polyfun-boundary.sh` rejects cross-package private imports;
- `VCVioTest/PFunctorFacade.lean` exercises the direct PFunctor API and the
  OracleSpec compatibility API;
- the downstream scratch-consumer CI job imports the generic semantics and
  checks the public handler operations; and
- `scripts/check-expose-boundary.sh` holds the per-library count of files
  that open a broad `@[expose] public section` at or below
  `scripts/expose_boundary_baseline.tsv` (fixtures in
  `scripts/test-expose-boundary.sh`; `--report` prints the delta against the
  PR base, which CI also writes to the job summary when a count changes). The lexical counter handles whitespace and section modifiers,
  ignores comments and literals, and counts each file once. It does not
  elaborate macros. Run `scripts/check-expose-boundary.sh --update-baseline`
  in the PR that converts a file so the ceiling follows the decrease; raise
  it only with a stated reason in the PR description.

Start a conversion by switching to plain `public section` and building. The
compiler identifies definitions that existing public declarations need exposed
under "may need to be `@[expose]`d". Then review the intended downstream API:
repository callers may exercise only some parameter sets. In particular,
bundles with concrete type fields must expose those projections when callers
need to supply ordinary values of those types. Add public-import canaries for
such interfaces, including every exported specialization.

Proof modules often need only a few selectively exposed definitions. Fixtures
whose public proofs intentionally unfold nearly every definition may retain
`@[expose] public section`; explain that need in the module docstring when it
is not apparent from the contents. Runtime execution alone (including `main`)
does not require exposing definition bodies to proof reduction.

Changes that add PolyFun API and consume it from VCVio require two coordinated
repository changes:

1. merge and release the PolyFun public API;
2. update VCVio's PolyFun revision;
3. merge the VCVio aliases, proofs, and canaries.

During local development, test VCVio against the matching PolyFun worktree,
but do not merge a VCVio revision that refers to unpublished PolyFun names.
