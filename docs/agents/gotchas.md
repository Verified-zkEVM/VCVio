# Gotchas and Troubleshooting

## Critical (Will Bite You Immediately)

### 1. Probability semantics require the right spec class

`evalDist` / `𝒟[…]` and `Pr{…}[…]` on `OracleComp spec` need `[OracleSpec.AnswerMeasure spec]`, and `𝒟[…]` also needs a `MeasurableSpace` on the result type. Uniform answer measures are `[OracleSpec.UniformAnswerMeasure spec]`; uniform cardinality lemmas additionally take `[Fintype (spec.Range t)]` for the queries they mention. `unifSpec` and `coinSpec` have global instances. Plain `support` works on arbitrary `OracleComp spec`.

**Symptom**: "failed to synthesize instance" mentioning `OracleSpec.AnswerMeasure`, `UniformAnswerMeasure`, `EvalDistSemantics`, or `MeasurableSpace`.

**Fix**: Add `[OracleSpec.AnswerMeasure spec]` for arbitrary per-query answer measures, or `[OracleSpec.UniformAnswerMeasure spec]` for uniform answers. Answer measures live on the discrete σ-algebra, so answer types need no measurable-space hypotheses. For a concrete spec with finite, nonempty answer types, install a local instance with `UniformAnswerMeasure.ofFiniteNonempty spec` on that spec; a sum of specs gets its instance from `UniformAnswerMeasure.add`, so do not declare one on the sum. To convert code written against the removed discrete `Pr[…]` API, see [`probability-migration.md`](probability-migration.md).

### 2. `autoImplicit = false` is set globally in `lakefile.lean`

Every variable must be explicitly declared. Do not rely on Lean's auto-implicit mechanism,
and do not add `set_option autoImplicit false` in individual files.

**Symptom**: "unknown identifier" for variables you expected Lean to infer.

### 3. `evalDist` is the measure fold; `support` is structural

On `OracleComp spec`, `𝒟[mx]` is the successful-output measure of `PFunctor.FreeM.denote`, the
recursive fold that composes the answer measures chosen by `[OracleSpec.AnswerMeasure spec]` with
`Measure.bind`; `PFunctor.FreeM.evalDist_eq_denote` states the identity, which holds by `rfl`.
`Pr{…}[…]` is `prEvent`, the mass `𝒟[…]` puts on `True` (`prEvent_def`). `support` is PolyFun's
structural `MonadAttach.support` and needs no measure; `PFunctor.FreeM.support_eq_liftM_univ`
identifies it with the fold of the every-answer-possible handler into `SetM`.

Those definitional identities are an implementation detail of `VCVio/EvalDist/**` and `VCVio/OracleComp/**`. A proof there may close by `rfl` across `evalDist`/`denote`/`prEvent`/`support`; everywhere else (`CryptoFoundations/`, `Examples/`, `LatticeCrypto/`, `HashSig/`, the tests) cross the boundary through the public equation lemmas (`PFunctor.FreeM.evalDist_eq_denote`, `prEvent_def`, `PFunctor.FreeM.support_eq_liftM_univ`), so the semantics can be re-implemented without touching downstream proofs. Existing downstream `rfl` uses are grandfathered, not a precedent. See *Public definitions and definitional equality* in [`module-system.md`](module-system.md).

### 4. `++ₒ` is dead — use `+`

The README and large amounts of commented-out code use `++ₒ` for combining oracle specs. The current API uses standard `+` (`HAdd`).

### 5. Delete obsolete commented-out code

Do not keep large commented-out Lean blocks around as reference material,
especially if they use obsolete patterns (`Pr[= x | ...]`, `[= x | ...]`, `++ₒ`, `simulate'`,
`getM`, `guard` via `Alternative`). Delete them instead. This is distinct from
unfinished live proof attempts on a working branch, which should be preserved with `stop`.
Use `Examples/OneTimePad/Basic.lean` as the canonical reference for current style.

## Type System

### 6. `query` resolves to `HasQuery.query`; use `spec.query` for the primitive

The bare `query` identifier is the `export`ed `HasQuery.query`, so writing `query t : OracleComp spec _` produces a monadic value directly and works with `𝒟[…]` and `support`. The primitive single-query syntax `OracleQuery spec _` is `OracleSpec.query` (marked `protected`); reach it via dot notation `spec.query t` (or the fully qualified `OracleSpec.query t`) when you need to apply `liftM`, project `OracleQuery.cont`, or pattern-match on the query structure.

### 7. Core types are thin wrappers with deliberate reducibility

`OracleSpec`, `OracleComp`, `OracleQuery`, and
`OracleSpec.toPFunctor` are thin `def`/`abbrev` façades over `PFunctor`
machinery. `QueryImpl` is not: it is a structure with one field, used through application
lemmas (see the *QueryImpl* section of [`oracle-comp.md`](oracle-comp.md)). Their reducibility statuses differ according to where elaboration
needs them, and the `Monad`/`Functor` instances come directly from
`PFunctor.FreeM`/`PFunctor.Obj`. Lean may unfold them aggressively. Use
`OracleComp.inductionOn` / `OracleComp.construct` as canonical eliminators
rather than pattern matching on `PFunctor.FreeM.pure`/`roll`.

Two failure modes to recognize under this regime:

- **Dot notation on monadic results fails.** The inferred type of `oa >>= ob` or `liftM (query t)` has head `PFunctor.FreeM`, not `OracleComp`, so `(query t >>= oa).myOracleCompLemma` reports `Invalid field … PFunctor.FreeM.myOracleCompLemma`. State such lemmas in prefix form (`myOracleCompLemma … (query t >>= oa)`); dot notation on plain variables of ascribed type `OracleComp spec α` still works.
- **Never `attribute [local reducible]` a definition that instance keys mention.** Instance discrimination-tree keys are computed at declaration site; changing transparency locally makes queries normalize differently and the instances found for `OracleComp spec` silently vanish (`support`, `𝒟[…]`, `Pr{…}[…]` all stop elaborating). `toPFunctor` is globally reducible for exactly this consistency reason.

Relatedly, `OracleSpec.toPFunctor_add` is deliberately **not** `@[simp]`: `toPFunctor` occurs inside the instance-carrying type of an `OracleComp`, and rewriting `(spec + spec').toPFunctor` under a `simulateQ`/`liftM` strands goals in a form the `simulateQ_query` family can no longer match (typically visible as `simulateQ impl (liftM (query (Sum.inl t)))` refusing to simplify).

Nested sums are a dedicated implicit-transparency boundary. `PFunctor.add`
uses the primitive dependent `Sum.rec`, and the OracleSpec `HAdd` instance
calls that construction directly. Keep the latter at the ordinary
`instance_reducible` status supplied by the `instance` command: making it
implicit-reducible obstructs instance-mode normalization, while making it
fully reducible changes ordinary simp normal forms. Do not replace the direct
construction with a `Sum.elim` wrapper or use overloaded `+` inside the
`HAdd` implementation: both add a semireducible/projection layer to response types such as
`((spec₁ + spec₂) + spec₃).Range (.inr t)`. If a similar failure appears,
enable `linter.tacticCheckInstances` on a minimal canary and fix the owning
combinator rather than adding global reducibility attributes or a transparency
compatibility option. Use `#guard_msgs` only when the canary documents an
expected diagnostic, not when it guards successful elaboration.

cslib's `PFunctor.add_eq_add` makes `P + Q` the simp normal form of `P.add Q`.
If a simp set unfolds `HAdd.hAdd`, exclude `PFunctor.add_eq_add`, for example with
`simp [HAdd.hAdd, -PFunctor.add_eq_add]`. Otherwise the two rewrites loop between
the named construction and addition notation.

### 8. Concrete subtype samplers built with `Fintype.ofFinite` can be whnf-hostile

Subtype-uniform samplers and similar definitions sometimes close over noncomputable instances:

```lean
letI : Fintype {v // P v} := .ofFinite _
letI : SampleableType {v // P v} := .ofFintype _
```

If elaboration later unfolds this concrete sampler, `SampleableType.ofFintype` runs through
`ofEquiv (Fintype.equivFin α).symm` into `$ᵗ (Fin (Fintype.card α))`. The `Fin` instance can
then force whnf of `Fintype.card` applied to a `Classical.choice`-backed
`Fintype.ofFinite` value and hit a recursion or heartbeat limit. This is not a reason to avoid
`Fintype.ofFinite` generally; the problem is forcing reduction through a concrete closure that
captures it.

**Symptom**: a `maxRecDepth` or heartbeat timeout appears when a structure is written with
`where` field syntax, or when the concrete sampler occurs in a binder or expected-type
position, even though the same fields elaborate separately.

**Workarounds** (use only the one that avoids the observed reduction):

- Try the anonymous constructor `⟨…⟩` when `where` syntax forces normalization of the expected
  structure type.
- If a theorem statement itself forces the concrete value, quantify over an abstract value and
  pin it with an equality such as
  `(stmsis : Problem …) (hStmsis : stmsis = concreteValue)`. Use this only when callers can
  discharge the equality directly; it is an interface workaround, not an extra mathematical
  assumption.
- If elaborating or reducing `decide` over a large proposition selects an expensive
  computational `Decidable`, pass `Classical.propDecidable` explicitly. For example, use
  `@decide_eq_true_iff _ (Classical.propDecidable _)` when rewriting an accompanying `iff`
  lemma instead of asking Lean to reduce the decision procedure.

### 8b. No global instance may conclude `C spec.Domain` or `C (spec.Range t)` for a generic `spec`

`OracleSpec.Domain` and `OracleSpec.Range` are reducible, and `DiscrTree.mkPath` unfolds
reducible definitions and keys a metavariable-headed application as a wildcard. An instance
whose conclusion is `DecidableEq spec.Domain` is therefore indexed as `DecidableEq ι`, and one
whose conclusion is `Fintype (spec.Range t)` as `Fintype (?spec ?t)`: each is a candidate for
every goal of its class, with `spec` undetermined. Search then invents a specification through
the reducible `ofFn` layer. In the `Domain` form that looped until the heartbeat limit for any
unconstrained `DecidableEq α` (VCVio#772). In the `Range` form the unifier's first-order
approximation assigns `?spec := β` at a goal `DecidableEq (β a)`, so whenever the exact
instances fail and only a `classical` fallback remains, the elaborated term silently routed
through oracle-specification data.

VCVio has no such instances. Write `[DecidableEq ι]` for index equality, and
`[DecidableEq (spec.Range t)]`, `[Fintype (spec.Range t)]`, `[Inhabited (spec.Range t)]` — or
their `Finite`/`Nonempty` forms when only a proposition is needed — for answer types,
quantified over `t` only when the statement ranges over arbitrary queries. Specifications
built with `ofFn` (`unifSpec`, `coinSpec`, `A →ₒ B`) reduce to their answer types, and `+`
combines per-branch instances; a specification defined by a `match` on the query keeps a
per-query instance proved by `cases` (see `cmaSpec`). The spellings `spec.Range t`, `spec t`, and
`spec.toPFunctor.B t` are one type at reducible transparency, so a hypothesis in any of them
serves goals in the others. `UniformAnswerMeasure` adds the uniformity law
and derives `finite_range`/`nonempty_range` as theorems, never instances.
`VCVioTest/OracleComp/SpecInstanceSearch.lean` and `SpecInstanceSearchLibrary.lean` guard all of
this with heartbeat-bounded canaries and an elaborated-term dependency check.

A wildcard-keyed instance over a plain type variable is a different matter when its class is a
proposition. `SampleableType.finite : [SampleableType β] → Finite β` is keyed `Finite *`, exactly
like Mathlib's `Finite.of_fintype`, and since `Finite β` is a `Prop`, which instance answers is
invisible to definitional equality; the only thing to control is search order. Such an
instance takes `priority := 100`, below `Finite.of_fintype` (900) and `instNonemptyOfInhabited`,
so that `Finite (Fin 3)` never elaborates through sampler code and the sampler instance only
answers for types whose finiteness is known through nothing else (`spec.Range t` under
`[∀ t, SampleableType (spec.Range t)]`). The same test file checks that routing. Data classes
(`DecidableEq`, `Fintype`, `Inhabited`) get no such derived instance at any priority.

### 9. Universe polymorphism

`OracleComp` has 3 universe parameters, `SubSpec` has 3 (`u, v, w`: indices `ι : Type u`, `τ : Type v`, shared response universe `w`). Universe unification errors are still common when composing specs or building reductions because the lens-style `MonadLift` parent can drag extra metavariables in.

**Fix**: Use `{ι : Type*}` instead of `{ι : Type u}` to let universes resolve independently.

**How far to generalize depends on what you are writing.**

- A *local* definition, a proof-local variable, or a concrete scheme may pin `α β : Type`.
  Nothing downstream reuses it, and the pinning keeps elaboration predictable.
- A *public reusable law* — anything a downstream package will `rw`, `simp`, or `exact` —
  must be universe-polymorphic. A law that holds only at `Type 0` is not a replacement for
  the adapter a consumer would otherwise write; it is one more thing they have to work
  around. Take `{ι : Type*}` for indices and `{α : Type u} {m : Type u → Type*}` for the
  value universe and target monad.

The composition surface already spells the shape to copy: `QueryImpl.parallelStateT`
(`VCVio/OracleComp/SimSemantics/StateT/Basic.lean`), `QueryImpl.addReaderT`
(`.../ReaderT/Basic.lean`), `QueryImpl.parallelWriterT` (`.../WriterT/Core.lean`), and
`VCVio/OracleComp/SimSemantics/Append.lean`. The constraint is always the same: **arbitrary
index universes, one shared response universe, and `α` in that response universe** —
`spec₁ + spec₂` goes through a dependent `Sum.rec`, which forces the response universes to agree but
leaves the index universes free, and `simulateQ` forces `α` into the target monad's source
universe.

When adding such a law, add a canary that uses it at nonzero universes to
`VCVioTest/UniversePolymorphism.lean`. Each law needs its own canary, because a declaration can
acquire a universe restriction on its own even when it shares a binder with laws that already have
one. The downstream scratch-consumer CI job builds one from outside the package.

## Proof Patterns

### 10. Support characterizations stay out of the default `grind` set

Bind decomposition of an event is an explicit rewrite, not a default `simp` or `grind` rule:
`prEvent_bind_eq_lintegral` (or `prEvent_bind_eq_lintegral_of_discrete` when the common draw has a
discrete measurable space) turns `Pr{let y ← mx >>= f}[p y]` into `∫⁻ x, Pr{let y ← f x}[p y] ∂𝒟[mx]`.

The support-*characterization* lemmas (`Pr{…}[…] = 0/1 ↔ ∀ x ∈ support …`, `0 < Pr{…}[…] ↔ ∃ x ∈
support …`: `OracleComp.prEvent_eq_zero_iff`, `OracleComp.prEvent_eq_one_iff`,
`OracleComp.prEvent_pos_iff`, `OracleComp.evalDist_apply_setOf_eq_one_iff_forall_mem_support`)
are deliberately **not** `@[grind]`. Their RHS introduces an unbounded support quantifier that
`grind` Skolemizes into fresh witnesses with no finite grounding, so as default rules they make a
naive `grind` on a probability goal *saturate and time out* instead of failing fast. They hold
under `[OracleSpec.UniformAnswerMeasure spec]`, where every reachable output has positive mass. If
a `grind` proof genuinely needs one, re-supply it: `grind [OracleComp.prEvent_eq_zero_iff]`. The
directed membership bridges (`support_bind`, `mem_support_bind_iff`,
`mem_finSupport_iff_mem_support`) stay `@[grind =]`. See the benchmarks
`VCVioTest/ProbabilityTactics.lean` / `VCVioTest/LongChainPrograms.lean`;
`VCVioTest/GrindFailFast.lean` gates that each characterization stays out of the default set (and
that the opt-in still works).

Downstream escape hatches, since these tags are inherited by importing projects: `grind [-lemma]`
(disable per call), `grind only [...]` (ignore the default set), `attribute [-grind] lemma`
(unset for a file), and `grind?` (print a minimal `grind only` call).

Tagging discipline, so the split stays deliberate: an unconditional equation tagged `@[simp]` in
`VCVio/EvalDist/**` or `VCVio/OracleComp/SimSemantics/**` also carries `grind =`, unless its RHS
introduces an unbounded support quantifier like the characterization lemmas above (the gates
check both closers). `@[simp, grind]` without `=` is for definitions, where `grind` uses the
equation lemmas to unfold, not for stated equations. `grind_pattern` and `[grind hom]` are not used
yet; adopt them per lemma with a gate entry, not as a sweep.

### 11. Plain `vcstep` may solve a probability equality when you only wanted a rewrite

On `Pr{...}[...] = Pr{...}[...]` and `𝒟[oa] = 𝒟[ob]` goals, plain `vcstep` heuristically tries
swap, congruence, and small bounded compositions. If you need to rewrite and continue, use
`vcstep rw` for a top-level swap, `vcstep rw under 1` under one shared bind prefix, or
`vcstep rw congr` / `vcstep rw congr'` to expose a shared outer bind. The underlying rewrites are
`OracleComp.prEvent_bind_bind_swap` / `OracleComp.evalDist_bind_bind_swap` (countable answer
types; `_of_uniform` variants under `UniformAnswerMeasure`) and
`OracleComp.prEvent_bind_congr_of_support`; `Pr{…}[…]` elaborates its final draw as a map, so
normalize with `simp only [map_eq_bind_pure_comp, bind_assoc]` before rewriting by hand.

### 12. Avoid `guard` in experiments

Use `return (b == b')` or `return decide (r x w)` instead. `guard` requires `OptionT` / `Alternative`.

### 13. `do`-notation bind uses a different `Bind` instance (Lean 4.29+)

Lean 4.29 changed `do`-block elaboration so the desugared bind may use a `Bind` instance
that differs syntactically from `Monad.toBind`. This means `pure_bind`, `bind_assoc`, and
`bind_pure` won't fire via `simp` or `rw` on goals produced by `do` notation in special cases of using more non-standard instances.

**Symptom**: `simp [pure_bind]` or `rw [bind_assoc]` does nothing on a `do`-block goal.

**Fix**: state the definition at the monad whose `Bind` instance is reducibly `Monad.toBind`, or
expose that instance with `show`/`change`, so that the `LawfulMonad` laws `pure_bind`,
`bind_assoc` and `bind_pure` match the desugared binds.

### 13b. Membership in `support` does not run the computation

On `OracleComp`, `support mx` is `{a | CanReturn mx a}`, and the return predicate is PolyFun's
inductive `PFunctor.FreeM.CanReturn`. Neither the kernel nor the elaborator reduces an inductive
predicate. Comparing `x ∈ support mx` with `x ∈ support my` therefore compares `mx` with `my`, and
neither computation runs. A proof can unfold a definition under `support`, rewrite a `do` block
with `mem_support_bind_iff` and `support_pure` (entry 13), and pass a hypothesis
`h : x ∈ support mx` to a lemma, even when `mx` samples `$ᵗ BitVec (2 ^ 32)`.
`VCVioTest/OracleComp/SupportKernel.lean` checks these cases.

The structural equations of the support on the free monad are theorems, not definitional
unfoldings: `PFunctor.FreeM.support_liftBind`, `PFunctor.FreeM.mem_support_liftBind` and the
generic `support_pure`. Rewrite with them instead of `change` or `rfl`. To take a membership apart,
use `PFunctor.FreeM.canReturn_pure_iff` and `PFunctor.FreeM.canReturn_liftBind_iff`, or `cases` on
the constructors `PFunctor.FreeM.CanReturn.pure` and `PFunctor.FreeM.CanReturn.liftBind`.

The hazard remains for other sets defined by recursion over a computation. Mathlib's `Set` is a
structure (mathlib4#41506), so `x ∈ s` unfolds to the applied projection `s.Mem x`. Before the
kernel compares two such memberships, it reduces `s` to a constructor (leanprover/lean4#16613).
When `s` is computed by recursion over a program, that reduction runs the program. Define such a
notion as an inductive predicate `P`, and take the set as `{a | P a}`, as `support` does.

### 13c. A constructor equation can miss after `simp` normalizes a bind

CSLib simplifies `FreeM.liftBind i k` to `(FreeM.lift i).bind k` with `liftBind_eq`.
At matching universes `bind_eq_bind` then gives `FreeM.lift i >>= k`. A proof about
`OracleComp` in `Type` typically sees the last form. A universe-polymorphic proof
in PolyFun may see only the first rewrite. Check the expression after `simp?`,
including implicit types with `set_option pp.explicit true in`.

* For a deliberate constructor step use `rw` or `simp only`. Try `simp [↓lemma]`
  when a child changes before the parent observation fires.
* For the public API try the generic bind, map and support equations first.
  If an observation still misses, derive equations for both normalized forms
  from one proof in PolyFun. Test an abstract response and a concrete response.
  Disabling `liftBind_eq` globally would also cut off the route through the bind laws.
* Test through `OracleComp` with an ordinary import. Keep the path or supply fact
  generic. Put only the conversion to an oracle observation here. For example,
  `prEvent_locateAndForkAt` turns equality after mapping a fork into event equality
  once the caller proves the missing-call case.

### 14. Hypothesis satisfiability is a proof obligation

A conditional theorem whose hypotheses are jointly uninhabitable is vacuously true, and
`#print axioms` cannot detect it: the proof is axiom-clean while the statement asserts nothing.
Two failure classes recur:

- **Relation-pinning pairs**: a pair `(hr : GenerableRelation _ _ r) (hGen : hr.gen = myGen)`
  is uninhabitable if some `(x, w) ∈ support myGen` has `r x w = false`, because
  `GenerableRelation.gen_sound` requires every supported pair to satisfy the relation. Check
  `gen_sound` compatibility *before* stating the theorem; if the support does not fit, widen
  the relation (e.g. an ∃-material variant of key validity) rather than pinning an incompatible
  generator.
- **Cardinality mismatches**: the deterministic image of a small seed space can never equal —
  or be uniformly distributed on — a strictly larger space. A hypothesis asserting such an
  equality or uniformity is false at every parameter where the strict cardinality inequality
  holds.
- **Bounds over every adversary**: a hypothesis `∀ adv, Adv adv ≤ ε` over an adversary type is
  satisfiable only at `ε` as large as exhaustive search achieves, query budgets notwithstanding,
  so the theorem is empty at real parameters. Assume the bound for the named distinguisher
  ([crypto.md](crypto.md#name-the-reduction-in-the-theorem-statement)). The exception is security
  that is statistical in the pure random oracle model, where the adversary's only access to the
  secrets is through its bounded oracle queries, as for Merkle-tree commitments
  (`VCVio/CryptoFoundations/VectorCommitment/Hiding.lean`).

**Fix**: when compatibility of a new hypothesis bundle is not immediate, ship a kernel-checked
witness for the whole bundle (or at least each nontrivial compatibility pair) in the same PR.
For example, prove `∃ hr, hr.gen = …` with an explicit witness rather than merely showing each
hypothesis type is separately inhabited. A toy witness establishes logical consistency only;
label it accordingly and do not present it as evidence that the assumptions are
cryptographically strong or achievable at real parameters.

The conclusion can be vacuous too. `∃ reduction, bound ≤ advantage reduction` holds for every
scheme, because adversary types carry no resource bound and `Classical.choice` can pick a
witness. State such bounds for a named reduction; see
[Name the reduction in the theorem statement](crypto.md#name-the-reduction-in-the-theorem-statement).

## Module Structure

### 15. `EvalDist/` must never import from `OracleComp/`

Check the module layering DAG before adding imports:
```
ToMathlib → Prelude → EvalDist/Defs → OracleComp core → EvalDist bridge
  → {SimSemantics, QueryTracking, Constructions, Coercions, ProbComp}
  → {ProgramLogic, CryptoFoundations, CryptoFoundations/Asymptotics} → Examples
```

### 16. Preserve partial proof attempts with `stop`

When a proof attempt on a working branch is not finished or is currently broken, insert a local `stop` marker instead of deleting large proof blocks. This preserves search context for later agents. A `stop` leaves the proof incomplete, so the branch cannot merge until it is gone: `main` carries no `sorry` (see *Building* in `AGENTS.md`).

### 17. `OracleComp.inductionOn` is the canonical eliminator

Pattern: `| pure x => ... | query_bind t oa ih => ...`. In the `query_bind` case, `simp`
distributes `simulateQ` with the `@[simp]` lemmas `simulateQ_bind`, `simulateQ_query` and
`simulateQ_pure`, and `rw [simulateQ_bind, simulateQ_spec_query]` lands on `impl t` directly.
`simulateQ` is semireducible, so CSLib's `PFunctor.FreeM.liftM` simp lemmas do not rewrite it:
the pieces stay `simulateQ`-headed after `simp`, and a later `rw [simulateQ_*]` still matches.
See `simulateQ_id'` in `VCVio/OracleComp/SimSemantics/SimulateQ.lean` for a clean example.

### 18. Full cutover, no backward-compatibility shims

When refactoring APIs, notations, or proof infrastructure, update all call sites in one
pass. Do not add deprecated aliases, migration wrappers, or compatibility layers.

### 19. Module organization: no thin re-export umbrellas except at the repository top level

When splitting a file into a folder of submodules, do **not** add a sibling `X.lean`
whose only content is a chain of `import X.A; import X.B`. Each caller imports the
specific submodule it actually uses.

**Allowed umbrellas** (strictly top-level roots only): root imports such as
`VCVio.lean`, `ToMathlib.lean`, `Extern.lean`, `HashSig.lean`, `Examples.lean`,
`LatticeCrypto.lean`, `VCVioTest.lean`, and
`LatticeCryptoTest.lean`.
When a new top-level root is added, extend this list alongside it.

**Not allowed**: umbrellas inside a subdirectory (e.g. a top-level
`VCVio.CryptoFoundations.FiatShamir` umbrella beside the `VCVio/CryptoFoundations/FiatShamir/`
folder, or a `VCVio.OracleComp` umbrella beside the `VCVio/OracleComp/` folder). Even if a module "feels
cohesive", callers must import the specific submodule they use.

## Build and Tooling

### 20. Always run `lake exe cache get` before `lake build`

Building Mathlib from source takes hours. Always fetch the precompiled cache first.

### 21. Warm-start new worktrees from a built donor worktree

`lake exe cache get` only covers Mathlib; the repo's own libraries still rebuild from scratch
in a cold `git worktree`. When two worktrees use the same toolchain, dependency revisions, and
preferably the same commit, copying the root build tree from an already-built donor can make
the target's next build a near-no-op. Do this before the target has its own `.lake/build`;
the explicit check prevents `cp` from nesting or merging build directories accidentally:

```bash
mkdir -p "<new-worktree>/.lake"
test ! -e "<new-worktree>/.lake/build"
cp -a "<built-donor-worktree>/.lake/build" "<new-worktree>/.lake/"
```

Run `lake exe cache get` in the target as usual, then run `lake build` so Lake checks the copied
artifacts against the target sources and rebuilds anything affected. If Mathlib itself starts
rebuilding at scale, stop and check the toolchain, dependency revisions, and whether the
Mathlib cache was fetched; copying the root build tree does not replace the Mathlib cache.

### 22. Direct Lean and the LSP can observe stale imported oleans

`lake env lean File.lean` invokes Lean directly; it does not ask Lake to rebuild imported
modules first. The language server can likewise consume the compiled imports already on disk.
After mid-edit builds, branch switches, or source changes outside the file being checked, those
imports can be stale. Elaborating against mismatched imports can produce phantom failures that
mimic genuine elaboration pathologies:

- whnf/heartbeat timeouts that no `maxHeartbeats` bump cures because nominally matching terms
  came from different compiled source states;
- "unknown identifier" and "has already been declared" errors for declarations that match the
  source in front of you;
- apparent section-dependence, where sharing local instance variables happens to avoid the
  mismatched imported term and makes the symptom disappear inside a section.

**Fix**: before diagnosing an elaboration problem involving imported declarations or
instances, run `lake build <target>` to synchronize the affected modules, then reproduce the
problem with `lake env lean` or the LSP. The build may be a no-op when the imports are already
current; only trust the suspected stale-import symptom if it survives this check.

### 23. Do not disable linters to silence warnings

Do not add `set_option linter.* false`, `set_option weak.linter.* false`, or repo-level
`leanOptions` that turn lints off just to get a clean build. Treat linter failures as real
problems and fix the underlying declaration, proof, naming, or formatting issue instead.

The one deliberate, documented exception is the text-based unicode allowlist linter, turned
off via `weak.linter.unicodeLinter, false` in `lakefile.lean`. This is a policy choice, not a
dodge: VCVio docstrings legitimately use FIPS-204 math notation (a combining tilde on `c`) and
diacritics in cited author names, which the Mathlib allowlist would otherwise reject.

The active libraries fit within the 1500-line limit without file-local overrides. Split files
by responsibility before crossing the limit, preserving established import paths with public
import façades. `scripts/nolints.json` grandfathers the
environment-linter findings (`lake lint`) that predate the gate; entries leave it when the finding
is fixed, and nothing is added to it to silence a new one. The shared driver checks an exact
baseline and reports stale entries as errors. Run `lake lint -- --prune-baseline` after fixing
findings: it uses Batteries' update mode in separate temporary directories, collects all seven
libraries, refuses additions, and atomically writes the reduced file. Never invoke upstream
`runLinter --update` against the repository baseline directly: it overwrites the file once per
root module. `-- --style-only` checks source files without building proof libraries;
`-- --env-only --no-build` uses already-built oleans, one library per process, as CI does.
The [linter cleanup ledger](../design/linter-cleanup.md) records the audit, completed groups,
and remaining migrations by their effect on callers.

### 24. After adding new `.lean` files, run `./scripts/update-lib.sh`

This regenerates the active module root files covered by the build import check:
`ToMathlib.lean`, `VCVio.lean`, `LatticeCrypto.lean`, `Extern.lean`,
`HashSig.lean`, `Examples.lean`, and `VCVioTest.lean`.
CI runs `scripts/check-imports.sh`, which regenerates the umbrellas and fails if any differs
from the committed file. Each `Interop/` sub-project lists its library roots in its own
`lakefile.toml` (`Interop/Aeneas/lakefile.toml`) and has no generated umbrella.

### 25. Active Lean sources use explicit module scopes

Start active source files with `module`, use public imports deliberately, and put declarations in
`public section` or `public meta section`. Existing ordinary files use `@[expose] public section`
for downstream compatibility; new files use plain `public section` with per-declaration `@[expose]`
where unfolding is part of the API, and `scripts/check-expose-boundary.sh` keeps the per-library
count of broadly exposed files from growing. Executable and runtime implementation modules should
use opaque `public section` when downstream code does not need definitional unfolding. Never reach for
`backward.privateInPublic` or
`backward.proofsInPublic`; make helper visibility explicit or give proof terms enough type
information to avoid public metavariables.

The `Interop/` sub-projects build separately, each as its own package; the modules hax extracts
keep the form the tool emits.
`LatticeCryptoTest.lean` remains a curated umbrella and `HashSigTest` has no root umbrella because
their executable modules contain colliding root-level `main` declarations.

### 26. Lean toolchain and Mathlib version must stay in sync

Both currently `v4.37.0`: `lean-toolchain` pins `leanprover/lean4:v4.37.0` and
`lakefile.lean` has `require "leanprover-community" / "mathlib" @ git "v4.37.0"`.
When upgrading, update both lines simultaneously.

### 27. Use public references in shared docs

When a proof framework follows an external paper, cite the public paper by title, venue,
or URL rather than pointing agents at a repo-local file path.

### 28. Public reference papers are authoritative for design work

For relational program logic, start with
*A Quantitative Probabilistic Relational Hoare Logic* ([ERHL25](../../REFERENCES.md#erhl25)).

### 29. Agent guidance files must be committed

Agents dispatched to `git worktree` clones need to read `AGENTS.md`, `docs/agents/`, and any other guidance files. Ensure these are committed so all worktrees see them.

### 30. Restack with `--onto` after folding commits into a base branch

When a stacked branch's base is cherry-picked or squashed into a new base, the old base commits
may not be ancestors of the new base. Record the old base tip and the pre-rebase branch tip,
then select only the branch-owned commits explicitly:

```bash
git rebase --empty=drop --onto <new-base> <old-base-tip> <branch>
```

Inspect how those commits were replayed before pushing:

```bash
git range-diff <old-base-tip>..<pre-rebase-tip> <new-base>..<rebased-tip>
```

Conflict resolutions or commits made empty by the new base can produce legitimate differences,
so review the range diff and rerun the relevant build/tests. A final-tree byte-identity check

```bash
git diff <pre-rebase-tip> <rebased-tip> --quiet
```

is an additional strong gate only when the new base differs from the old stack solely by
folding the same content. Do not require tree identity when the new base also contains unrelated
changes; those changes should appear in the rebased tree.

### 31. Section-wide instance variables become `omit` choreography

Lean includes an instance-implicit section variable in a *theorem* whenever the variables its
type mentions are included (`Lean/Elab/MutualDef.lean`: instance-implicit variables that only
reference included section variables are included unless listed in `omit`). Definitions prune
their unused variables after elaboration, so a `variable` line that bundles every instance any
definition in the file might want costs nothing on the definitions and an `omit [...] in` line on
every theorem that mentions the type but not the instance. Two consequences are worse than the
noise:

1. **Refactor cascades.** Removing a hypothesis from a definition makes the corresponding section
   variables unused in every theorem that only reached them through that definition, in every
   file that mentions those types; each of those theorems then needs its omit list edited.
2. **Search-order dependencies.** An omitted variable is still in the local context while the
   statement elaborates. `simulatedNmaSigSim_run_hashQueryBound` (`FiatShamir/Sigma/CmaToNma.lean`)
   omitted `[Fintype Chal]` while its statement needed `Finite Chal`; that resolved through the
   sampler-derived instance until that instance's priority was lowered, at which point
   `Finite.of_fintype` reached the omitted variable and elaboration failed with
   `cannot omit referenced section variable`. An omit list therefore encodes which global instance
   happens to win, invisibly.

The fix is source organisation, not an option (`deprecated.oldSectionVars` is deprecated): a
`variable` line states only what the theorems in its scope share, per-declaration binders or a
narrower `section` carry the rest, derivable assumptions are derived in proofs, and `omit` marks
the genuine exception. See *Section Variables* in `CONTRIBUTING.md`.

### 32. An identifier-shaped syntax atom reserves the word everywhere

A string atom in `syntax`, `macro` or `notation` that looks like an identifier, such as `"as"` in
`syntax "vcstep" "as" "⟨" …`, is added to the token table, and every file that imports the module
then reads it as a keyword: a binder `as`, an alternative `| left i =>` or an argument named
`result` no longer parses. Lean exempts only the leading atom of a tactic (or other category whose
leading identifiers are not reserved). Write any other identifier-shaped atom as `&"as"`, which
matches the word without reserving it. An atom that follows a `term` cannot be written that way,
because the term parser reads the word as an application argument: use a word that core Lean
already reserves (`using`, `with`, `at`, `in`) or put the clause before the term, as in
`rvcstep as ⟨a, b, h⟩ using t`. `VCVioTest/ReservedIdentifiers.lean` fails if a module of `VCVio`
or `ToMathlib` adds such a token.
