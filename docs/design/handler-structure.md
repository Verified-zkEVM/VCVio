# Handlers as one-field structures

Status: describes the change that makes `QueryImpl` (VCVio) and `PFunctor.Handler` (PolyFun)
one-field structures, the evidence for it, and what porting ArkLib to it showed. The guide for
writing handlers is the *QueryImpl* section of
[`docs/agents/oracle-comp.md`](../agents/oracle-comp.md); when to choose a structure over an
abbreviation is in
[`docs/agents/module-system.md`](../agents/module-system.md).

## The change

Both types were reducible function types:

```lean
@[reducible] def QueryImpl (spec : OracleSpec ι) (m : Type u → Type v) :=
  (x : spec.Domain) → m (spec.Range x)
```

Instance search unfolds reducible definitions, so an instance stated for handlers was also an
instance for every function of the same shape. The `HAdd` that sums handlers over a sum of
interfaces therefore competed with pointwise addition of ordinary functions. Both types are now
structures with one field:

```lean
structure QueryImpl (spec : OracleSpec ι) (m : Type u → Type v) where
  toFun : (x : spec.Domain) → m (spec.Range x)
```

A handler coerces to its answer function (`CoeFun`, with the projection registered as a coercion),
so `impl x`, `simulateQ impl oa` and CSLib's `FreeM.liftM h` read as before. A function does not
coerce to a handler. `impl.toHandler` and `QueryImpl.ofHandler` convert between VCVio's and
PolyFun's structures. PolyFun's `HandlerCoercion` test fixes the coercion behaviour: which
coercions elaborate and which do not, application lemmas at abstract and literal interfaces, and
`+` on handlers and on functions.

Mathlib's bundled morphisms coerce through `DFunLike` instead. Its coercion `DFunLike.coe` takes
the domain and the answer family as arguments, and for a PolyFun handler these are the interface's
projections `q.A` and `q.B`. At a concrete interface such as `A y^ B` or `P + Q`, `simp` reduces
those arguments before it looks a lemma up, so an application lemma stated for a variable interface
does not fire there. Marking the domain `no_index` repairs `simp`, but then `(mk f) a = f a` no
longer holds by `with_reducible rfl`, as it does for the projection. Mathlib's `PiLp` and its
`PFunctor` also coerce through `CoeFun` to a projection. What the structures give up is the generic
`DFunLike` API; handlers have no morphism classes, and `ext`, `congr_fun`, `toFun_injective` and
`equivFun` are stated directly. `QueryImpl`, whose domain is the index type itself, uses the same
coercion as `Handler`, so the two structures have lemmas of the same shape.

## Using handlers

A handler built by the constructor is used through the equation for its application, as bundled
morphisms are in Mathlib. `@[simps]` generates the equation. `@[simps -isSimp]` generates it without
the simp attribute, and proofs then name `foo_apply`. It is used where the equation would compete
with a hand-written simp lemma, such as a `run` lemma for each case (`withBadFlag`, `linkWith`,
`enforceOracle`), and where its `match` on the query would change goals that never case on it. A
handler defined by cases whose equation is wanted in the simp set keeps `@[simps]`: its lemma
reduces at a constructor argument and leaves a `match` at a variable one.

The generated lemma follows the binders of `toFun`. A handler written `toFun q s := …`, with the
state applied, gets the over-applied lemma `foo q s = …`, which does not rewrite
`(foo q).run s`. Such a handler either states a `.run` lemma by hand, as PolyFun's
`run_withBudget` does, or is written `toFun q := StateT.mk fun s => …`. A few still have only the
over-applied lemma (`ListCache.handler`, `liftGame`, `ProbResponder.toQueryImpl`), and their callers
unfold `StateT.run` first.

Unfolding a handler instead (`simp only [foo]`) makes `simp` traverse its whole body at each
occurrence, and leaves `{ toFun := … }` terms that later rewrites do not match. A first version of
this change that relied on unfolding was markedly slower in the modules that unfold handlers.
Mathlib (`v4.36.0`) uses the same pattern: of 2785 constructor-built definitions of 22 bundled
types, 1928 have an application lemma and 1802 have a simp one, and about 290 of 8363 `simps` uses,
counted by text, are `-isSimp`.

Equalities of handlers use `ext` (`ext t : 1` stops at the answers) or `QueryImpl.ext`.

Proofs written before this change still unfold handlers by name in `simp`, `rw` or `unfold` at
867 steps across 192 files, counted by text, 637 of them in files this change edits. Most name
`QueryImpl.add` (98) or `QueryImpl.compose` (41), and most are in `HashSig` and `VCVio`'s query
tracking. They compile as before. The modules where unfolding cost time were rewritten (see *Cost*);
the rest are left to follow-ups, since naming the lemmas there changes proofs without a measured
gain.

## Enforcement

The environment linter `handlerApply` (PolyFun) reports a definition headed by the constructor of a
handler structure that is reducible or has no application lemma: a stated theorem of its module, or
a simp lemma, whose left side applies the handler to a position. An equation for the handler itself
(`foo = ⟨…⟩`) or for a whole program it runs does not count, and neither do equation lemmas that
Lean derives from the definition. The check is syntactic: it looks for an applied projection whose
handler is headed by `foo` somewhere in the left side. An equation for one instance of a family
(`foo 0 x = …`) therefore counts for the whole family, and the linter does not check that the right
side is useful. In another module it finds only simp lemmas indexed at the application itself, so
it can miss a `(foo a).run s = …` lemma stated elsewhere. A definition that branches or
recurses before reaching the constructor is not checked. `PolyFun.Lint.handlerApplyFor` takes a list
of structures; VCVio's `queryImplApply` instantiates it for `QueryImpl`.

An environment linter runs on a root only if the root imports it. `PFunctor.Handler` imports
`handlerApply` and `QueryImpl` imports `queryImplApply`, so CI checks every linted root that uses
handlers: all of PolyFun's roots, including the tutorials, and every VCVio root except `ToMathlib`,
which does not import them. ArkLib does not
run environment linters in CI.

## Cost

Measured with `lean -j1` per module against a commit with the same pins and without the change,
on a machine running other work. These runs used the branch as rebased on `main` at `84928e95c`,
when `VCVio/` had 810 modules.

- **VCVio.** All 810 `VCVio/` modules, one paired run each, three at a time: 1655 s before and
  1649 s after (0.997×). The 45 modules that differed by more than 20% were re-timed sequentially
  (median of three). All but four were within 12%, so the single runs were mostly noise. The four
  (BLS `Generic/Cache` 1.84×, `Generic/ReductionCost` 1.74×, `AGM/Reductions` 1.31×, Fiat–Shamir
  `Stateful/Compatibility` 1.27×) unfolded handlers by name in `simp`. Naming the application
  lemmas instead brought them to 1.00–1.05× and lowered the total by about 6 s more. The largest
  remaining differences are `GPVHashAndSign/GameRuns` (1.20×), `PointerChainPuzzle/HidingIdeal` and
  `QueryTracking/QueryLog` (1.12× each).
- **ArkLib.** On the earlier port, onto ArkLib `4c9a2bd3b`: 1164 of 1277 `ArkLib/` modules, one
  run each, before the run was stopped: 3041 s
  before and 2968 s after (0.976×). Single runs of 2–5 s modules vary by up to 30% here; the
  largest apparent slowdowns (FRI `Spec/SingleRound` 1.62×, `ToyProblem/ConstrainedCode`,
  `Sumcheck/Spec/General`) were not re-timed.
- **CI.** The PR's first CI build took 1.47× the module time of `main`'s nightly clean build on
  the 1230 modules both built. Modules the change cannot affect were slower by the same factor
  (`Cslib` 1.36×, `ToMathlib` 1.65×, `Extern` 1.29×), so the two runs were on runners of different
  speed, and that comparison does not measure the change. It is consistent with a change within
  about 10%.

## Consumer test: ArkLib

ArkLib was moved onto both changes as a downstream test, in two commits: the first moves its
VCVio pin to `main` without the change, the second takes the change and pins both forks. The
second commit touches 77 library files, 65 test files and the four runtime executables in
`scripts/`.

| Class of edit | Hunks |
| --- | --- |
| Handler built with `where toFun …` instead of `fun … =>` | 179 |
| Raw function or draw wrapped as `⟨…⟩` or `QueryImpl.mk` where a handler is expected | 281 |
| `funext` or `congrFun` on handlers replaced by `ext` or `QueryImpl.ext` | 33 |
| `@[simps]` added, an `_apply` lemma named, or `toHandler` | 38 |
| Other: type ascriptions, named arguments, restructured steps | 32 |

Thirty-six ArkLib library handlers (fourteen with `-isSimp`) and one test handler are tagged
`@[simps]`. No theorem was weakened, and no `erw`, option or suppression was added.

## What the ports exposed

| File | Symptom | Cause | Fix |
| --- | --- | --- | --- |
| VCVio `QueryImpl/Basic.lean` | ArkLib proofs no longer simplified `liftTarget m impl` to `impl` | PolyFun's `Handler.liftTarget_self` is a simp lemma and used to apply to `QueryImpl`; VCVio's own `liftTarget` had no simp counterpart | `QueryImpl.liftTarget_self` is `@[simp]` |
| PolyFun `Lint/HandlerApply.lean` | Some handlers without application lemmas were not reported | An equation lemma derived by `rw [foo]` or `simp only [foo]` counted as an application lemma | Derived equation lemmas are excluded; the linter test has a control |
| PolyFun `Lint/HandlerApply.lean` | `ITree.Handler.ofLens` passed with no application lemma | Any lemma whose left side was headed by the handler, or mentioned its coercion, counted (`ofLens_id`) | Only a left side that applies the handler to a position counts; controls for each case |
| PolyFun tutorials, VCVio's five non-umbrella roots | Thirteen tutorial handlers had no application lemma and nothing reported them | An environment linter runs only on roots that import it, and only the umbrellas did | The structures' own modules import the linters; the handlers are tagged |
| PolyFun linter test | A handler with a hand-written `.run` lemma was reported when checked from a module | A theorem imported into a module appears there as an axiom | The linter also reads axioms of the handler's module; the test checks fixtures from another module |
| VCVio `HashSig` cache replay, Merkle tests | `toHasQuery_query` stopped firing on local `HasQuery` instances | It matched a raw-function instance `⟨f⟩` by unifying `f` with a handler | The instance is `(replay cache).toHasQuery`; tests name `HasQuery.query` |
| VCVio `Computability` test | `initsweep` reported a handler constant | A parameterless handler is now a structure value, evaluated when its module loads | The test handler takes a `Unit` argument; the sweep accepts it, although AGENTS.md notes that a parameter does not always prevent evaluation at load |
| VCVio `ReachableWhen.lean`, `GeneralizedRelations` test | `reachableWhen_mono` was rejected as a `@[gcongr]` lemma, and `gcongr with q` failed | `gcongr` relates a varying function pointwise but not a bundled handler | `reachableWhen_mono` is `@[gcongr only]`, so `gcongr` uses it with the pointwise inclusion as a side goal and `grw` does not; the test writes `gcongr; intro q` |
| VCVio `StateT/Basic.lean`, `StateSeparating.lean`, `Enforcement.lean` | `simp` normalized runs of `withBadFlag`, `linkWith`, `transportState`, `parSumWith` and `enforceOracle` differently from their hand-written `run` lemmas | A plain `@[simps]` equation fired before those lemmas | These handlers use `-isSimp` |
| VCVio `Append/Core.lean` | The linter reported `QueryImpl.add` | Its lemmas are stated for `impl₁ + impl₂`, which applies `HAdd.hAdd` rather than `QueryImpl.add` | `add_apply_eq` relates the applied explicit sum to `+` |
| ArkLib `Fri/Spec/SingleRound.lean` | A heterogeneous equality of oracle interfaces failed | `congr 1` now stops at the handler's constructor | One more `congr 1` and the old proof for the field |
| ArkLib `Security/Agreement.lean`, `KnowledgeComposition.lean` | Rewrites of transported or combined draws failed | `⇑(e ▸ f)` is not syntactically `e ▸ ⇑f`, and `?d p` does not unify with `⇑(d p)` | The statement transports a handler; the draw argument is named |
| ArkLib `Interaction/Oracle/DerivedOracles` test | No coercion to a function | A handler stored as `(OracleBundle.ofSpec spec).Data` is not seen as a `QueryImpl` without unfolding | `QueryImpl.toFun` is written explicitly |
| VCVio BLS `Generic/Cache`, `Generic/ReductionCost`, `AGM/Reductions`; Fiat–Shamir `Stateful/Compatibility` | 1.27–1.84× slower | `simp [foo, …]` unfolded handlers that have application lemmas | The proofs name `foo_apply`, or drop `foo` where its lemma is already a simp lemma |
| VCVio group-model schemes (BLS, OOPS, Proximity, Schnorr, Synchronized PS), ArkLib KZG | Thirty runs answered explained requests with `⟨fun q => oracle q.value⟩`, eleven of them only with a typed binder `(q : Explained _ _ _)` | `⟨…⟩` elaborates its function before `simulateQ` has fixed the interface, so `q.value` cannot resolve; a raw function was elaborated after it | `forgetExplanations oracle`, a named handler with an application lemma |
| VCVio `QueryImpl/Compose.lean` | `rw [simulateQ_simulateQ_eq_of_apply (fun _ => rfl) p]` needed the composite handler named | `?impl.toFun t` is not a pattern for unification, as `?impl t` was | `simulateQ_simulateQ_eq_mk_of_apply` takes the answer function, which unification reads off the hypothesis |
| VCVio sums and untyped `let`s | `impl + ⟨f⟩` needed `(⟨f⟩ : QueryImpl spec m)` | Each summand of `+` is elaborated without an expected type, and `⟨…⟩` needs one | `QueryImpl.mk fun (x : X) => (… : m R)` where the binder and the answer are typed; an ascription otherwise |
| ArkLib `StateRestoration/Game.lean` | The universe rule reported `recordedAnswers` | Built with `where toFun`, the definition generalizes the universe of `[]ₒ`, which no argument determines; its callers use `[]ₒ` at universe 0 | The signature states `[]ₒ : OracleSpec.{0, 0} PEmpty` |
| ArkLib CI | The handler linters do not run | ArkLib imports VCVio modules, not its umbrella, and runs no environment linters | Recorded; with `VCVio.Lint.HandlerApply` imported, ArkLib reports nothing |

Challenge draws in ArkLib (`combineDraw`, `prefixDraw`, `suffixDraw`, `transportDraw`, `sampler`)
recurse and fold over raw functions, as `FreeM.liftM` does, and stay raw functions. They are
wrapped where a handler is expected.

## Edits in the three repositories

| Repository | Hunks | Mechanical | Other |
| --- | --- | --- | --- |
| PolyFun | 325 | 290 (89%), including 48 signatures respelled from function types to `Handler` | the `HAdd` instance, combinator names replacing raw lambdas, import lines |
| VCVio | 1842 | 1685 (91%) | ascriptions, `change` repairs, the cases above |
| ArkLib | 563 | 531 (94%) | ascriptions, named arguments, restructured steps |

Counts are diff hunks classified by pattern, so they are approximate. VCVio tags 259 handlers with
`@[simps]`, 90 of them `-isSimp`.
