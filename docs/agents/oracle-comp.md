# OracleComp, SubSpec, and SimSemantics

## OracleSpec

An oracle specification maps index types to response types:

```lean
def OracleSpec (ι : Type u) : Type _ := ι → Type v
```

Concretely, `spec t` is the response type at query index `t : ι`. `OracleSpec ι` is the `B`-component of a polynomial functor with position type `A := ι`; `spec.toPFunctor` packages the two together, and `OracleSpec.ofPFunctor` is its inverse (both `rfl`-invertible). This is the connection that makes `OracleComp` a free monad: see [`OracleComp`](#oraclecomp) below.

`OracleSpec` remains a parameterized family rather than becoming a structure
alias for `PFunctor`: function application and the `Domain` / `Range` façade
give dependent oracle code useful expected types, while `toPFunctor` exposes
the generic algebra without a data conversion. In particular, `spec₁ + spec₂`
is definitionally the direction family of
`PFunctor.sum spec₁.toPFunctor spec₂.toPFunctor`. The PFunctor coproduct uses
the primitive dependent `Sum.rec`, and the OracleSpec `HAdd` instance is
left at its ordinary `instance_reducible` status. Ranges of nested `.inl` /
`.inr` queries therefore normalize during instance and implicit checking
without forcing the same unfolding during ordinary tactic matching.

When a handler only needs one side of a combined specification, prefer
`QueryImpl.restrictLeft` or `QueryImpl.restrictRight` to an annotated lambda.
The combinators preserve the component handler type explicitly and come with
application lemmas.

| Constructor | Notation | Example |
|-------------|----------|---------|
| Singleton spec | `A →ₒ B` | `Bool →ₒ Fin 6` |
| Empty spec | `[]ₒ` | No oracles |
| Combined specs | `spec₁ + spec₂` | `unifSpec + (M →ₒ C)` |

Required typeclass instances for probability reasoning:

- `[OracleSpec.AnswerMeasure spec]` selects the query measures;
  `[OracleSpec.UniformAnswerMeasure spec]` makes each of them uniform.
- Query answers carry the discrete σ-algebra, so answer types need no measurable-space instance,
  and discrete answer spaces discharge measurability of arbitrary free-program continuations.
- `𝒟[…]` needs a `MeasurableSpace` on the result type; `Pr{…}[…]` observes a `Prop` and needs
  none on intermediate results.

Support, handler composition, instrumentation, and query bounds need no probability
interpretation. Finite uniform queries are a sampling specialization, not a requirement of the
measure API.

## OracleComp

Computations with oracle access, defined as a free monad:

```lean
def OracleComp {ι : Type u} (spec : OracleSpec.{u,v} ι) : Type w → Type _ :=
  PFunctor.FreeM spec.toPFunctor
```

### Key API

| Function | Purpose |
|----------|---------|
| `query t` | Issue an oracle query in the ambient monad (resolves to `HasQuery.query`) |
| `spec.query t` | Primitive single-query syntax (returns `OracleQuery spec (spec.Range t)`) |
| `OracleSpec.query t` | Same as `spec.query t` (the `protected` definition's full name) |
| `OracleComp.inductionOn` | Induction: `pure` case + `query_bind` case |
| `OracleComp.construct` | Same but result is `Type*` (not `Prop`) |
| `isPure` | Check if computation is `pure` (no queries) |
| `totalQueries` | Count total oracle queries |

### Checkpoint Placement and Replay

Ordinary program equality does not specify which random choices are shared across resumptions.
[`Examples/ReplayCheckpoint.lean`](../../Examples/ReplayCheckpoint.lean) gives a concrete
counterexample: moving a checkpoint across a fair Boolean draw preserves the program after
erasing the checkpoint, but changes the probability that two resumed outputs agree from `1`
to `1/2`. A replay-preservation argument must retain the checkpoint boundary and its shared state.
[`VCVioTest/ReplayCheckpoint.lean`](../../VCVioTest/ReplayCheckpoint.lean) checks the public
ordinary-execution equality and the distinguishing replay observation together.

### Possible outputs and `MonadAttach`

Use `OracleComp.reachableWhen possibleOutputs oa` when possible query responses
depend on the oracle interface. It is the `Set` view of PolyFun's
`FreeM.reachableUnder`, obtained by folding the angelic per-operation predicate
transformer over the free tree. The pure, query, bind, and monotonicity laws are
available as `reachableWhen_pure`, `reachableWhen_query`,
`reachableWhen_bind`, and `reachableWhen_mono`.

`support oa` admits every typed response; `reachableWhen_univ_eq_support`
connects it to the operation-indexed construction. The generic `support` name
is re-exported from PolyFun's `MonadAttach.support` for existing value-level
proofs. `MonadAttach.CanReturn` certifies what a computation can return; the
additional `ExactMonadAttach` laws justify the familiar pure and bind support
equations. They do not supply an oracle policy or an initial state. In
particular, use a state-indexed execution or handler semantics for state
monads, where a flattened value-level support loses the relation between the
initial and final states. The operation-indexed API lives in PolyFun because
it is a property of free programs, independently of VCVio's probability
interpretation.

### Key lemmas

| Lemma | Use |
|-------|-----|
| `bind_eq_pure_iff` | `oa >>= ob = pure y ↔ ∃ x, oa = pure x ∧ ob x = pure y` |
| `pure_ne_query`, `query_ne_pure` | `pure u ≠ query t` and `query t ≠ pure u` |
| `pure_ne_liftM`, `liftM_ne_pure` | `pure x ≠ liftM q` and `liftM q ≠ pure x` for a single query `q` |

### `query` resolution: `HasQuery.query` (monadic) vs `spec.query` (primitive)

The bare identifier `query` is the `export`ed `HasQuery.query`, so `query t : OracleComp spec _` (or any `m` with `HasQuery spec m`) returns the result in the ambient monad and supports `𝒟[(query t : OracleComp spec _)]` directly. Use `spec.query t` (or `OracleSpec.query t`) when you need the primitive single-query syntax `OracleQuery spec _` for `liftM`, `OracleQuery.cont`, structural induction, etc. The `OracleSpec.query` definition is `protected`; the dot-notation form `spec.query t` works regardless.

### Elimination pattern

Prefer `OracleComp.inductionOn` over pattern matching on `PFunctor.FreeM.pure`/`roll`:

```lean
induction oa using OracleComp.inductionOn with
| pure x => ...
| query_bind t oa ih => ...
```

## SubSpec (⊂ₒ)

`spec ⊂ₒ superSpec` means every query in `spec` can be simulated in `superSpec` without changing the distribution.

```lean
class SubSpec (spec : OracleSpec.{u, w} ι) (superSpec : OracleSpec.{v, w} τ)
    extends MonadLift (OracleQuery spec) (OracleQuery superSpec) where
  onQuery    : spec.Domain → superSpec.Domain
  onResponse : (t : spec.Domain) → superSpec.Range (onQuery t) → spec.Range t
  liftM_eq_lift :
    ∀ {β} (q : OracleQuery spec β),
      monadLift q = ⟨onQuery q.input, q.cont ∘ onResponse q.input⟩ := by intros; rfl
```

### Lens semantics

`onQuery` and `onResponse` together package a `PFunctor.Lens spec.toPFunctor superSpec.toPFunctor` (call it `h.toLens`):

| Class field | Lens field |
|-------------|------------|
| `onQuery : spec.Domain → superSpec.Domain` | `toFunA : P.A → Q.A` |
| `onResponse t : superSpec.Range (onQuery t) → spec.Range t` | `toFunB t : Q.B (toFunA t) → P.B t` |

By the Yoneda lemma for polynomial functors this lens data is in bijection with natural transformations `OracleQuery spec ⟹ OracleQuery superSpec`. The `MonadLift` parent records that natural transformation; the `liftM_eq_lift` field is the propositional coherence axiom forcing it to agree with the lens. Concrete `SubSpec` instances spell `monadLift` out *by hand* (rather than letting it default from the lens data), so that the lifted query reduces fully under `isDefEq` — this lets pattern-matching equations about lifted queries, such as `liftComp_query`, apply through their registered automation or explicitly by name.

`SubSpec.toLens` exposes the underlying lens; `SubSpec.trans` is composition of these lenses; the reflexive `MonadLiftT` instance covers the identity.

#### Why `SubSpec` extends `MonadLift` rather than `PFunctor.Lens`

The fields *are* a lens. We extend `MonadLift` for two pragmatic reasons:

1. **Typeclass synthesis.** Lifting `OracleComp spec α → OracleComp superSpec α` is plumbed through the `MonadLift` / `MonadLiftT` mechanism; bridging through `PFunctor.Lens` separately would require an instance of the form `PFunctor.Lens A B → MonadLift (Obj A) (Obj B)`, which Lean cannot synthesize from `OracleQuery spec` because `OracleQuery` is a `def` (and `def`-headed instance heads cannot be matched).
2. **Reducibility under `rw` / `simp`.** A defaulted `monadLift` field becomes opaque to `isDefEq` during pattern matching. Hand-written `monadLift` per instance keeps the lifted query fully reducible.

### LawfulSubSpec ↔ cartesian lens

For a given `[h : SubSpec spec superSpec]`, `LawfulSubSpec spec superSpec`
(`spec ˡ⊂ₒ superSpec`) says that every backward map `h.onResponse t` is bijective.
The instance `LawfulSubSpec.toLens_isCartesian` gives the corresponding PolyFun
property of `h.toLens` by typeclass inference.

```lean
open OracleSpec

example {ι τ : Type} {s : OracleSpec ι} {t : OracleSpec τ}
    [h : SubSpec s t] [LawfulSubSpec s t] : h.toLens.IsCartesian := inferInstance
```

A *cartesian* lens is a fiberwise isomorphism over an arbitrary forward map on positions. This is **strictly weaker** than `PFunctor.Lens.Equiv` (an isomorphism in the lens category), which would *also* require `onQuery` to be a bijection. We intentionally only require fiberwise bijectivity because the basic `SubSpec` instances embed a small spec into a larger one (e.g. `spec₁ ⊂ₒ (spec₁ + spec₂)` with `onQuery = Sum.inl`); these embeddings are essential and would be ruled out by `Equiv`.

Cartesianness is the precise condition needed to push uniform measures through the lift: `evalDistEq_liftM_query_uniform` shows that pulling the uniform measure on `superSpec.Range (onQuery t)` back through `onResponse t` recovers the uniform measure on `spec.Range t`. Preservation of arbitrary weighted answer measures is a separate contract, supplied per query to `evalDist_liftComp_of_evalDistEq`.

### When you need SubSpec

When lifting `OracleComp spec α` to `OracleComp superSpec α` (e.g., a sub-computation uses fewer oracles than the enclosing computation).

### Structural lemmas (require `[MonadLiftT (OracleQuery spec) (OracleQuery superSpec)]`)

| Lemma | Signature |
|-------|-----------|
| `liftComp_pure` | `liftComp (pure x) superSpec = pure x` |
| `liftComp_bind` | `liftComp (mx >>= my) superSpec = liftComp mx superSpec >>= ...` |

### Proving lift equalities through lenses

Write programs with `liftM` and let typeclass search choose the lift. For a multi-step lift,
such as `a + b` into `(a + b) + c`, the instance chain it picks depends on instance priorities
and on how the specs are packaged. A proof that unfolds one chain and closes the rest with `rfl`
breaks when that choice changes. State and prove lift equalities in lens form instead
(`VCVio/OracleComp/MapLens.lean`):

- `OracleSpec.liftLens spec superSpec` is the lens of any query-level lift, whatever chain
  produced it. `liftComp_eq_mapLens_liftLens` and `liftM_eq_mapLens_liftLens` rewrite a lift to
  `mapLens` of it, and `liftComp_liftComp_eq_mapLens` composes the lenses of a two-step lift
  (peel an `OracleComp`-level chain with `liftM_eq_liftComp_liftM` first).
- Under a handler, `simulateQ_liftComp_eq_comapLens_liftLens` (or
  `simulateQ_liftComp_eq_comapLens` for a single `SubSpec`) moves the lift into the handler as
  `impl.comapLens l`.
- The goal is then an equality of lenses (`congr 1`, `liftComp_congr_liftLens`,
  `liftLens_eq_liftLens`) or of handlers (`congr 1` then `ext t : 1`). Close it query by query,
  for example with `rcases t <;> rfl` on the handler's own case split or with
  `simp [liftLens_toFunA, liftLens_toFunB]`. These steps mention only the lens, so they survive a
  change of instance chain.

`QueryImpl.simulateQ_relabel` and `simulateQ_ofHandler_ofLens` put relabelling handlers in the
same form. `simulateQ_liftTypedImpl` in `VCVio/CryptoFoundations/SignatureAlg/Routed.lean` is a
worked example.

### Measure lemmas (`VCVio/OracleComp/Coercions/SubSpec/Measure.lean`)

The uniform lemmas additionally require `[spec ˡ⊂ₒ superSpec]` and
`[OracleSpec.UniformAnswerMeasure _]` on both specs.

| Lemma | Signature |
|-------|-----------|
| `evalDist_liftComp_uniform` | `𝒟[liftComp mx superSpec] = 𝒟[mx]` |
| `evalDistEq_liftComp_uniform` | `liftComp mx superSpec =ᵈ mx` |
| `evalDist_liftComp_of_evalDistEq` | `𝒟[liftComp mx superSpec] = 𝒟[mx]` for arbitrary `AnswerMeasure`s, given that each lifted query is `=ᵈ` the original |

## QueryImpl and simulateQ

### QueryImpl

`QueryImpl` maps each oracle input to a monadic response:

```lean
structure QueryImpl (spec : OracleSpec ι) (m : Type u → Type v) where
  toFun : (x : spec.Domain) → m (spec.Range x)
```

It is a one-field structure that applies like a function: `impl x` is `impl.toFun x`, and `impl` is
accepted where a raw answer function is expected. There is no coercion in the other direction, so
a handler is built with `where toFun …`, `⟨fun x => …⟩`, or a combinator. `⟨…⟩` needs an expected type. Where
there is none, as for a summand of `impl + …` or a `let` without a type, write
`QueryImpl.mk fun (x : X) => (… : m R)`: with the binder and the answer typed, Lean infers the
interface from the function. `simulateQ_simulateQ_eq_of_apply` cannot infer a handler from its
applications, so a rewrite that composes two handlers into an anonymous one uses
`simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl)`, which takes the answer function instead. `impl.toHandler` and
`QueryImpl.ofHandler` convert to and from PolyFun's `PFunctor.Handler m spec.toPFunctor`, which is a
structure too. The oracle-shaped field gives Lean better expected-type information for polymorphic
query code than the handler of `spec.toPFunctor`.

State a handler through the equation for its application, as Mathlib does for bundled morphisms:

```lean
@[simps]
def constImpl (f : (x : spec.Domain) → spec.Range x) : QueryImpl spec Id where
  toFun x := f x
-- generates the equation `constImpl f x = f x`
```

`simp` then uses the generated equation; it does not unfold the handler. Use `@[simps -isSimp]` when the
equation competes with a preferred lemma or leaves a `match` on a variable, and name it in the
proof. A handler must not be `@[reducible]` or an `abbrev`. The environment linters
`queryImplApply` and `handlerApply` report a handler with no application lemma. Prove handlers
equal with `ext` or `QueryImpl.ext`, not `funext`; `ext t : 1` stops at the answers.

Constructors:

| Constructor | Use |
|-------------|-----|
| `QueryImpl.id spec` | Identity (returns queries unchanged) |
| `QueryImpl.id' spec` | Identity lifted to `OracleComp` |
| `QueryImpl.ofLift spec m` | From `MonadLift` instance |
| `QueryImpl.ofFn f` | From pure function `f : (t : Domain) → Range t` |
| `impl.liftTarget n` | Lift impl from `m` to `n` via `MonadLiftT` |
| `spec.passthrough + impl` | Handle `spec'` with `impl`; pass `spec` queries through |

To simulate only some of a computation's oracles, `spec.passthrough + impl` handles `spec'` with
`impl` and answers each `spec` query by issuing the same query in `impl`'s target monad, which
must lift `OracleComp spec`. `spec.passthrough` is not itself a `QueryImpl`: rewrite with
`QueryImpl.passthrough_add` before applying `QueryImpl.add_apply_*` or `simulateQ_add_*`.

The handler that forwards each query unchanged has three spellings. Each has one job:

- **In definitions a reader sees** (games, experiments, runners), write `spec.passthrough + impl`.
  It names the forwarded oracles and leaves the target monad implicit.
- **In proofs**, work with `(QueryImpl.id' spec).liftTarget m`. It is the `simp` normal form:
  `QueryImpl.passthrough_add` rewrites `spec.passthrough + impl` to it, and
  `QueryImpl.ofLift_eq_id'` rewrites `QueryImpl.ofLift spec (OracleComp spec)` to `QueryImpl.id' spec`.
- **For another target monad**, use `QueryImpl.ofLift spec m`, for example
  `(QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp)` to forward coin queries
  under a state. Do not write `QueryImpl.ofLift spec (OracleComp spec)`; write `QueryImpl.id' spec`.

To run a computation over `spec + spec'` with `spec'` answered by a logged handler, use
`OracleComp.runWithLoggedOracle` instead of writing out
`(simulateQ (spec.passthrough + impl.withLogging) oa).run`.

### simulateQ

Substitutes every `query t` in a computation with `impl t`:

```lean
def simulateQ [Monad r] (impl : QueryImpl spec r) (mx : OracleComp spec α) : r α
```

**Universal property.** `simulateQ impl` is the *unique* monad morphism `OracleComp spec →ᵐ r` that agrees with `impl` on queries. It is the fold `PFunctor.FreeM.liftM impl` of the free-monad syntax tree into `r` (`simulateQ_def`). Every way of "running" an `OracleComp` in another monad factors through `simulateQ`.

**Normal form.** `simulateQ` is a semireducible `def`, so CSLib's and PolyFun's `PFunctor.FreeM.liftM` simp lemmas do not fire on `simulateQ` goals and `simp` leaves them `simulateQ`-headed. That keeps `rw` working after a `simp` step: `rw` finds its pattern by head constant, so `rw [simulateQ_spec_query]`, or `rw [h]` with a hypothesis `h` about `simulateQ impl oa`, cannot see a `simulateQ` that has become `PFunctor.FreeM.liftM impl …`. Fold laws enter through `simulateQ`-headed restatements: `simulateQ_natural` (naturality along a monad morphism `F : r →ᵐ n`), `simulateQ_mapLens` (relabelling along a `PFunctor.Lens`), `QueryImpl.simulateQ_compose` (composition `so' ∘ₛ so`) and `simulateQ_liftTarget`. For another `PFunctor.FreeM.liftM` law, state a `simulateQ`-headed lemma and prove it from `simulateQ_def`; do not add a simp lemma folding `PFunctor.FreeM.liftM` back into `simulateQ`.

**Handler vs denotation.** The target monad `r` determines how `simulateQ impl` reads:

- `r` effectful (`StateT`, `WriterT`, `OptionT`, another `OracleComp`, `IO`, …) — `simulateQ impl` is an **effect handler**: caching, logging, query counting, lazy sampling, simulating a hash oracle, embedding one game in a richer oracle context.
- `r` semantic (`SetM`, `Finset`) — `simulateQ impl` is a **denotation**; `support` agrees with the fold into `SetM` that admits every answer.

So "operational vs denotational" is not a primitive split for monad-valued interpretations: both are `simulateQ` parameterized by the target monad. The measure semantics is the one exception, because `Measure α` needs a `MeasurableSpace α` and is not a Lean monad (see [Output measures and support](#output-measures-and-support) below).

### Key lemmas (all `@[simp, grind =]`)

| Lemma | Statement |
|-------|-----------|
| `simulateQ_pure` | `simulateQ impl (pure x) = pure x` |
| `simulateQ_bind` | `simulateQ impl (mx >>= my) = simulateQ impl mx >>= fun x => simulateQ impl (my x)` |
| `simulateQ_query` | `simulateQ impl (liftM q) = q.cont <$> (impl q.input)` |
| `simulateQ_map` | `simulateQ impl (f <$> mx) = f <$> simulateQ impl mx` |
| `simulateQ_id'` | `simulateQ (QueryImpl.id' spec) mx = mx` |

`simulateQ_seq`, `simulateQ_seqLeft` and `simulateQ_seqRight` are `@[simp]` as well. For an
explicit `spec.query t`, `simulateQ_spec_query : simulateQ impl (liftM (spec.query t)) = impl t`
(`@[grind =]`, not `@[simp]`) avoids the `id <$>` that `simulateQ_query` leaves.

For a handler into `ExceptT ε m`, which can fail at a query, see
[`ExceptT/Answer.lean`](../../VCVio/OracleComp/SimSemantics/ExceptT/Answer.lean). Its
`OracleComp.simulateQ_withExcept` equates a program's `ExceptT` run with the run in `m`, under
`QueryImpl.exceptAnswers impl`, of the program over `spec.withExcept ε` that stops at the first
error answer.

### Results in large universes: `subst`

Because `simulateQ impl` runs in one monad `r : Type v → Type w` that also answers the queries,
its result type lies in the answer universe `v`. The same holds for every `WriterT` or `StateT`
handler, including `QueryImpl.withLogging`, whose log `QueryLog spec` must then lie in the answer
universe too. For a target `OracleComp target`, `OracleComp.subst impl oa` replaces each query
with `impl t` and returns a result in any universe, because the free monad's bind changes
universes. `subst_eq_simulateQ` identifies it with `simulateQ` when the result lies in the answer
universe; `subst_freeM_bind` and `subst_freeM_map` are its laws across universes.

To return a query log over an index larger than the answers, log through the path run:
`subst impl (PFunctor.FreeM.map (pathLogResult oa) (PFunctor.FreeM.withPath oa))`.
`map_fst_subst_map_pathLogResult_withPath` forgets the log at every universe, and
`subst_map_pathLogResult_withPath` identifies the run with `(simulateQ impl.withLogging oa).run`
at small universes. `ProbComp : Type u → Type u` returns values in every universe as well; a
small sampler moves to a large output type with `PFunctor.FreeM.map`, since `<$>` keeps one
universe.

### QueryImpl composition

```lean
def compose (so' : QueryImpl spec' m) (so : QueryImpl spec (OracleComp spec')) :
    QueryImpl spec m

infixl : 65 " ∘ₛ " => QueryImpl.compose
```

Key lemma: `simulateQ (so' ∘ₛ so) oa = simulateQ so' (simulateQ so oa)`

### Wrapping a QueryImpl with a per-query side effect (`preInsert` / `postInsert`)

**Prefer these combinators (or their downstream wrappers) over hand-rolling a new `QueryImpl`** whenever the wrapper has the shape "for each query, run a side effect and then delegate to a base implementation". They are defined in `VCVio/OracleComp/SimSemantics/QueryImpl/Constructions/Core.lean`:

```lean
def preInsert  (so : QueryImpl spec m) (nx : spec.Domain → n α) :
    QueryImpl spec n
def postInsert (so : QueryImpl spec m) (nx : (t : spec.Domain) → spec.Range t → n α) :
    QueryImpl spec n
```

| | `preInsert` | `postInsert` |
|---|---|---|
| Side effect runs | **before** the handler | **after** the handler |
| Sees the response? | No | Yes (the response is passed to `nx`) |
| If the handler fails | Side effect still happens | Side effect skipped |

`QueryImpl.Constructions.Core` owns the induction principles
(`simulateQ_preInsert.induct` / `simulateQ_postInsert.induct`), projection equations
(`proj_simulateQ_preInsert`, `proj_simulateQ_postInsert`), and support/finite-support laws.
The projection equations transport output measures and events directly by equality. Query-bound
transfer lives in `QueryBound.lean`. Define instrumentation through these combinators so the generic
structural and observation theory applies without duplicating wrapper-specific proofs.

#### Already in the repo (use these directly when applicable)

| Wrapper | File | Built on |
|---|---|---|
| `withTraceBefore` (response-independent monoid trace) | `QueryTracking/Tracing/Core.lean` | `preInsert` |
| `withTrace` (response-dependent monoid trace) | `QueryTracking/Tracing/Core.lean` | `postInsert` |
| `withTraceAppendBefore` / `withTraceAppend` (`Append`-flavoured) | `QueryTracking/Tracing/Core.lean` | `preInsert` / `postInsert` |
| `withCost` | `QueryTracking/CountingOracle/Core.lean` | `withTraceBefore` |
| `withAddCost` | `QueryTracking/CountingOracle/Core.lean` | `withCost` |
| `withCounting` | `QueryTracking/CountingOracle/Core.lean` | `withAddCost` with a unit vector |
| `withUnitCost` | `QueryTracking/WriterCost.lean` | `withAddCost` with a constant one |
| `withLogging` | `QueryTracking/LoggingOracle/Core.lean` | `withTraceAppend` |
| `appendInputLog` (StateT input log) | `QueryTracking/LoggingOracle/Core.lean` | `preInsert` |

If a new wrapper looks like one of these, add it as a small specialization rather than starting from `fun t => ...` from scratch.

#### When `preInsert` / `postInsert` is *not* the right shape

The combinators assume the underlying handler **always runs**. They are not the right tool when the wrapper's control flow is conditional on external state or on the would-be response — for instance:

- **Cache-on-hit logic** (`withCaching` in `CachingOracle.lean`): a cache hit replaces the query body entirely.
- **Fallback-style seeding** (`withPregen` in `SeededOracle.lean`): consumes a pre-generated value when available, otherwise queries.
- **Budget gating** (`enforceOracle` in `Enforcement.lean`): if the budget is exhausted, returns `default` and skips the handler.
- **Game-state handlers** that branch on session state, gating flags, or bad-event flags.

These are genuinely custom and stay as hand-written `QueryImpl` definitions. If you find yourself reaching for `preInsert` / `postInsert` and discovering that you need to inspect external state to decide *whether* to query, you are in this category — write the impl directly.

### Output measures and support

For `OracleComp`, `support` is always available. It is PolyFun's structural
`MonadAttach.support` on the free monad, and `PFunctor.FreeM.support_eq_liftM_univ` identifies it
with the fold into `SetM` that interprets each query by `Set.univ`.

`evalDist` / `𝒟[…]` is the successful-output Mathlib measure. Under
`[OracleSpec.AnswerMeasure spec]` it is definitionally the direct recursive measure fold
`PFunctor.FreeM.denote`, which composes the per-query answer measures with `Measure.bind`;
`PFunctor.FreeM.evalDist_eq_denote` records this (`𝒟[…]` stays the public head; the lemma is a
transport, not a simp rule). A lifted query denotes its answer measure (`evalDist_liftM_query`,
and `evalDist_liftM_query_uniform` for `uniformOn Set.univ` under `UniformAnswerMeasure`), and
`evalDist_apply_univ_eq_one` / `prEvent_true_eq_one` record that oracle computations are lossless.

Events `Pr{…}[…]` are `prEvent`, the mass on `True`. `prEvent_eq_evalDist`,
`prEvent_eq_evalDist_of_discrete`, and `prEvent_eq_evalDist_singleton` rewrite an event to the
measure of a set as explicit steps. None of them is a default `simp` rule, so `simp` keeps event
goals in `prEvent` normal form.

There is also a *syntactic* uniform-sampling handler that rewrites queries into `ProbComp` (i.e.
target `OracleComp unifSpec`):

```lean
def uniformSampleImpl [∀ i, SampleableType (spec.Range i)] :
    QueryImpl spec ProbComp where
  toFun t := $ᵗ spec.Range t
```

Preservation of the output measure through `uniformSampleImpl` is a **lemma**, not definitional:
`uniformSampleImpl.evalDist_simulateQ : 𝒟[simulateQ uniformSampleImpl oa] = 𝒟[oa]` under
`[OracleSpec.UniformAnswerMeasure spec]`, with `uniformSampleImpl.evalDistEq_simulateQ` for `=ᵈ`
(`VCVio/OracleComp/Constructions/SampleableType/Measure.lean`). The structural companions
`uniformSampleImpl.support_simulateQ` and `uniformSampleImpl.finSupport_simulateQ` live in
`VCVio/OracleComp/Constructions/SampleableType/Basic.lean`. For an arbitrary handler,
`evalDist_simulateQ_eq_of_forall` preserves the output measure when each query's implementation
denotes its configured answer measure.

## Enforcement Oracle

Defined in `VCVio/OracleComp/QueryTracking/Enforcement.lean`. Wraps an oracle with a
per-index query budget tracked via `StateT`. Queries exceeding the budget return `default`.

```lean
def OracleSpec.enforceOracle [DecidableEq ι] [∀ t, Inhabited (spec.Range t)] :
    QueryImpl spec (StateT (ι → ℕ) (OracleComp spec))
```

Key result: `enforceOracle.fst_map_run_simulateQ` — if a computation satisfies
`IsPerIndexQueryBound oa qb`, then projecting the output of the enforced run with budget `qb`
recovers `oa` itself, as a program equality, so every output measure and event transfers.

Requires `[DecidableEq ι]` and `[∀ t, Inhabited (spec.Range t)]` (for `default` values).

## Patterns

### Wiring oracle implementations (stateful)

For stateful oracle simulations, use `StateT`:

```lean
@[simps]
def myImpl : QueryImpl spec (StateT MyState ProbComp) where
  toFun t := do
    let st ← get
    -- process query using state
    set newState
    return response
```

Then run with `(simulateQ myImpl computation).run initialState`.

### Adding or fixing a component of handler state

Use `QueryImpl.extendState` to record information that the base handler never reads.
For example, `SignatureAlg.forgerCountingRomImpl` increments a counter for each hash query
from the adversary, including cache hits. `OracleComp.extendState_run_proj_eq` lets the proof
drop the final counter and keep both the experiment result and the final cache.
[Counted random-oracle experiment](../../VCVio/CryptoFoundations/SignatureAlg/RomQueryCount.lean)

Use `QueryImpl.fixSndStateT impl q₀` when a `ProbComp` handler reads a parameter from its
second state component. Each query receives `q₀` afresh. To recover the full run, prove that
every supported step starting with `q₀` leaves it in place, then apply
`OracleComp.simulateQ_run_eq_of_snd_invariant`. The pointer-chain puzzle uses this to run with
a fixed key table while still threading the cache and encryption counter.
[Key-table projection](../../VCVio/Schemes/PointerChainPuzzle/HidingNonce.lean)
