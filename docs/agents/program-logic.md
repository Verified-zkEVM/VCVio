# Program Logic Tactics and Relational Reasoning

## Current Module Boundary

- Import `VCVio.ProgramLogic.Tactics` for normal proof work. This is the canonical user-facing proof mode.
- Internally the tactic implementation is split into `VCVio.ProgramLogic.Tactics.Unary` and
  `VCVio.ProgramLogic.Tactics.Relational`; the umbrella import is still the intended default.
- `VCVio.ProgramLogic.Notation` provides the core notation and convenience predicates used by
  the tactic surface.
- Prefer the step-through tactics from `Tactics` for new proofs.

For continuous or otherwise non-discrete denotations, import PolyFun's
`PolyFun.Control.Monad.Measure.Relational`. Its `ExpectationWP.RelWP` uses an almost-everywhere
postcondition under a Mathlib `Measure.Coupling`, and `eRelWP` integrates quantitative
post-expectations with `lintegral`. The `OracleComp` relational logic (`RelTriple`, `CouplingPost`,
`eRelWP`) specializes these to the output measures in the discrete structure on each output
type. Countable oracle response types suffice for the qualitative bind rule
`OracleComp.ProgramLogic.Relational.relTriple_bind`. The quantitative bind rule
`OracleComp.ProgramLogic.Relational.eRelWP_bind_le` assumes finite response types.
Anchoring and the query-bijection rules use uniform response measures.

## In-Tree Walkthroughs

- `Examples/ProgramLogic/UnaryStep.lean`: unary `vcstep`, core `vcgen` and `pvcgen` examples.
- `Examples/ProgramLogic/RelationalStep.lean`: step-by-step relational tactic examples.
- `Examples/ProgramLogic/RelationalDerived.lean`: derived relational patterns and automation examples.
- `Examples/ProgramLogic/ProofMode.lean`: proof-mode entry points and small end-to-end examples.
- `VCVio/ProgramLogic/Relational/Examples.lean`: compact API examples for the relational layer.

## Tactic Quick Reference

### Postcondition bounds

For `wp oa f ≤ wp oa g`, `gcongr with x hx` exposes `hx : x ∈ support oa` and the
pointwise obligation `f x ≤ g x`. The unrestricted `wp_mono` theorem remains available as a
lower-priority fallback. The interpretation uses core `Std.WP.WP.wp` directly, and
`ExactWPMonad` supplies its exact pure, bind and map equations.
`wp_eq_lintegral` integrates a measurable assertion in the chosen result space;
`wp_eq_lintegral_map` observes an arbitrary assertion without requiring a space on hidden results.

Under `open scoped OracleComp.Lower`, `OracleComp.ProgramLogic.wp_eq_wpFold` computes the
same expectation one call at a time, integrating each continuation under the configured answer
measure. It applies to an arbitrary postcondition and needs no measurable space on results.
The equations in `Unary/HoareTriple.lean`, `Unary/SimulateQ.lean` and `Unary/WP/LowerSpecs.lean`
compute `Std.WP.wp oa post epost` for any `epost : EStack⟨⟩`. They still match after `simp`
changes `Lean.Order.bot` to `PUnit.unit`.

On a goal written with the `OracleComp.ProgramLogic.wp` abbreviation, use
`simp only [wp_bind]` or the equation as a term, such as `(wp_bind oa ob post _).trans_le h`.
For `rw` or `grw`, unfold the abbreviation first. These tactics look for the head symbol
`Std.WP.WP.wp`, which `simp only [wp_bind]` already leaves in the goal.

`OracleComp.Lower.instWP_eq_expectationWPMonad` identifies this scoped interpretation with
PolyFun's free-program expectation reading. The default query rule integrates the exact
postcondition, while `OracleComp.Lower.Pointwise` lets `vcgen` descend through each answer.

Use `finiteness` for `wp oa post ≠ ⊤` when the result type is finite and the postcondition is
pointwise finite. An arbitrary quantitative postcondition may still take the value `⊤`.
The regression module `VCVioTest/ProgramLogic/GCongr.lean` checks the support binders and the
explicit raw-WP script, so these examples can be pasted into ordinary-import proofs.

For directional rewriting, explicitly import `Mathlib.Tactic.GRewrite`. With
`h : ∀ x, f x ≤ g x`, `grw [h]` rewrites through `wp` and expectation integrals `∫⁻ x, f x ∂𝒟[oa]`. If `h` is restricted
to `support oa`, the rewrite leaves that support premise as a side goal; `grw [h]; assumption`
closes the direct comparison. `gcongr with x hx` remains useful when the pointwise proof needs
the support fact explicitly. The [generalized-relation investigation](../reading/generalized-relation-automation.md)
compares these tactics with `mono`, equality congruence, and relational VCGen, and records which
candidate registrations are experimental.

### Proof Mode Entry

| Tactic | Goal shape | What it does |
|--------|-----------|--------------|
| `by_equiv` | `g₁ =ᵈ g₂` or `𝒟[g₁] = 𝒟[g₂]` | Enters relational proof mode (`RelTriple`) |
| `game_trans g₂` | `g₁ =ᵈ g₃` | Splits into `g₁ =ᵈ g₂` and `g₂ =ᵈ g₃` |
| `by_dist` | `AdvBound game ε` | Splits into a second game's bound and a `measureETVDist` bound |
| `by_upto bad` | identical-until-bad `measureETVDist` goals | Applies the `simulateQ` up-to-bad bound |
| `by_hoare` | `Pr{let x ← oa}[p x] = ...` | Enters quantitative WP reasoning, including conditional branches |

`by_equiv` enters the coupling-based `RelTriple` shell, so that `rvcstep` / `rvcgen` can keep
decomposing the relational goal.

`by_dist ε` is the explicit variant that fixes the TV-distance contribution to `ε`
before generating the remaining subgoals.

### Relational (pRHL) Tactics

| Tactic | Goal shape | What it does |
|--------|-----------|--------------|
| `rvcstep` | `g₁ =ᵈ g₂`, `𝒟[g₁] = 𝒟[g₂]`, `⟪oa ~ ob \| R⟫`, or `⦃f⦄ oa ≈ₑ ob ⦃g⦄` | Lowers into relational mode if needed, then applies one obvious relational step |
| `rvcstep using t` | same | Supplies the explicit witness needed by the current shape (bind cut relation, bijection, traversal input relation, or simulation state relation) |
| `rvcstep with thm` | same | Force one explicit relational theorem/assumption step |
| `rvcstep left` / `rvcstep right` | raw `VCVio.ProgramLogic.rwp` or folded `VCVio.ProgramLogic.RelTriple` goals | Exposes a controlled one-sided bind step |
| `rvcstep sym` | qualitative `RelTriple` goals | Swaps the two sides and the relational postcondition |
| `rvcstep upto R` | qualitative `RelTriple` goals | Changes the current postcondition to an explicit intermediate relation |
| `rvcstep trans mid` | qualitative `RelTriple` goals | Splits through an explicit intermediate computation using an `EqRel` transport side |
| `rvcstep swap left` / `rvcstep swap right` | qualitative `RelTriple` goals | Commutes two adjacent independent binds on one side through `EqRel` transport |
| `rvcstep swap left using R` / `rvcstep swap right using R` | qualitative `RelTriple` goals | Commutes the binds, then immediately decomposes the aligned residual bind using cut relation `R` |
| `rvcstep?` | same | Performs one relational step and emits a `Try this` script, usually surfacing a needed `using` hint, `with theorem`, or `as ⟨...⟩` clause |
| `rvcgen` | same | Repeats relational VCGen across all current goals until stuck |
| `rvcgen using t` | same | Uses `t` for the first step on the main goal, then continues with ordinary `rvcgen` |
| `rvcgen using [t₁, t₂, ...]` | same | Applies explicit cut hints in sequence, introducing and substituting EqRel continuation equalities between cuts |
| `rvcgen with thm` | same | Uses `thm` for the first step on the main goal, then continues with ordinary `rvcgen` |
| `rvcfinish` | residual relational VCs | Runs the opt-in consequence/search finishing pass |
| `rvcgen!` | same | Runs `rvcgen`, then `rvcfinish` |
| `rvcgen?` | same | Runs `rvcgen` and emits the corresponding explicit script |
| `rel_conseq` | `⟪oa ~ ob \| R'⟫` | Weakens/strengthens postcondition |
| `rel_inline foo` | `⟪... ~ ... \| R⟫` | Unfolds definitions, simplifies |
| `rel_dist` | `⟪oa ~ ob \| EqRel α⟫` | Exits relational mode: reduces the goal to `oa =ᵈ ob` (every event has the same probability under both sides) |

### Optional arguments

- `rvcstep using R` — on bind goals, provide the intermediate relation explicitly
- `rvcstep using f` — on random/query goals, provide the coupling bijection explicitly.
  On a synchronized bind goal whose left/right scrutinees are uniform samples or queries,
  the same `using f` form is also accepted as a *bijection-coupling bind*: it cuts with
  `R := fun a b => b = f a`, closes the sample subgoal via
  `relTriple_uniformSample_bij` (or `relTriple_query_bij`), and substitutes the equality
  on the continuation, leaving the user with the continuation goal followed by the
  `Function.Bijective f` side condition
- `rvcstep using Rin` — on `List.mapM` / `List.foldlM` goals, provide the input relation
- `rvcstep using R_state` — on `simulateQ` goals, provide the state invariant relation
- `rvcstep with thm` — force one explicit registered/local relational theorem
- `rvcstep as ⟨x₁, x₂, h⟩` — explicitly name the binders introduced by the current step
- `rvcgen using t` / `rvcgen with thm` — use one explicit first hint/theorem, then keep stepping automatically
- `rel_conseq with R` — provide explicit weaker postcondition

### Quantitative VCGen (`pvcgen`)

A uniform pair splits into two draws by
`SampleableType.prEvent_uniformSample_prod` in the tactic's `pvcgen_events` simp set.

A mask can make a conditional probability constant on an event. After evaluation,
`wp_ite_zero` proves the product of the event probability and that constant. This step
runs only on product equalities and keeps the result only if it closes the goal.

`pvcgen` is the primary unary tactic for new proofs. It accepts `Triple` goals, raw `wp` bounds,
probability goals and support goals, and puts each into a form that core `Std.WP` handles: a
triple for core `vcgen`, a `wp` of the necessary reading, or an expectation for the exact `wp`
equations. It keeps no rules or stepper of its own.
A bare `vcgen` is core Lean's generic verification-condition generator over `Std.WP`: it steps
binds, conditionals, matchers and transformer layers with the `@[spec]` rules in scope and the
triples in the local context, but it does not lower probability goals or evaluate an
expectation. Use core `vcgen` when its rules close the goal and `pvcgen` otherwise; `VCVioTest/VCGenAmbiguity.lean` pins that the two names parse
to distinct tactics. [How `pvcgen` divides work with core
`vcgen`](#how-pvcgen-divides-work-with-core-vcgen) lists what stays VCVio's.

| Tactic | What it does |
|--------|--------------|
| `pvcgen` | Closes a `Triple`, `wp`, probability or support goal by the first of its routes that succeeds: core `vcgen` on a support goal in the necessary reading or on the triple, an event as a triple under the pointwise or the exact rules, or evaluation with the exact `wp` equations |
| `vcstep` | One step of core `vcgen` under the lower reading, which applies one `@[spec]` rule; a probability goal is first lowered to a triple, and a probability equality goes to the planner |
| `vcstep?` | On a probability equality, performs the step the planner chooses and emits the explicit script that replays it |
| `pvcgen?` | Runs `pvcgen` and suggests `pvcgen r` for the route `r` that closed each goal, which skips the routes that fail; when the invariant of a `List.foldlM` loop came from the context, it suggests `pvcgen triple inv (fun _ _ s => …)` |
| `pvcgen r` | Tries only the route `r` (`support`, `triple`, `pointwise`, `lower`, `compute` or `programs`), which must close the goal |
| `pvcgen inv I` | Passes the loop invariant `I` to core `vcgen`, in core's form (`fun pref suff s => …` for `List.foldlM`), and leaves the verification conditions it cannot close |
| `pvcgen using cut` | Splits the bind of a triple with the intermediate postcondition `cut`, then runs `pvcgen` on both goals |
| `pvcgen [h, foo, ← bar]` | Runs `pvcgen` with extra lemmas, in the form of `simp [...]`: first `simp only [...] at *`, which leaves a hypothesis argument as it is, then core `vcgen [...]` (each argument tried as a spec, otherwise used as an equation) and every finishing `simp`; combines with a route, `inv`, `using` and `pvcgen?` |
| `vcstep using cut` | Splits the bind of a triple with the intermediate postcondition `cut` (`Std.WP.Triple.bind`) |
| `vcstep with thm` | Takes the step with the specification `thm`, a theorem or hypothesis |
| `vcstep inv I` | Takes the step with the loop invariant `I`, in the form of core's loop rules (`fun pref suff s => …` for `List.foldlM`) |
| `vcstep rw` | One explicit top-level bind-swap rewrite on a probability equality |
| `vcstep rw under n` | One bind-swap rewrite under `n` shared outer bind prefixes |
| `vcstep rw normalize` | Run the bounded probability-equality planner explicitly |
| `vcstep rw congr` | Expose one or more shared binds plus their support hypotheses |
| `vcstep rw congr'` | Expose one or more shared binds without support hypotheses |
| `exp_norm` | Normalize indicator (`propInd`) and expectation (`wp`) arithmetic |

**One step of core `vcgen`**: `vcstep` runs `vcgen (stepLimit := some 1)` under
`open scoped OracleComp.Lower`, after introducing leading binders and turning a bound
`pre ≤ wp⟦oa⟧ post` into a triple (`triple_toLE`). Core's step applies one rule: a bind
decomposition, a conditional or matcher split, a loop rule, or one `@[spec]` rule. A surface
operation such as `modify`, `throw` or `tryCatch` takes one step to unfold to its primitive and
another to apply the primitive's rule. Conditions that hold by reflexivity are closed; the others
are left as goals. When no rule applies, `vcstep` fails with core's "No spec found" message.

**Probability-goal handling in `vcstep`**: `vcstep` handles three classes of probability goals:

1. **`Pr{...}[...] = 1` lowering** → rewrites into `Triple` form for structural decomposition:
   - `Pr{let x ← oa}[p x] = 1` → `Triple 1 oa (fun x => 𝟙⟦p x⟧)`; a singleton output
     `Pr{let y ← oa}[y = x]` is the event `p := (· = x)`
   - an event over several draws, `Pr{let x ← oa; let y ← ob x}[p x y] = 1`, is the probability
     `prEvent mx` of a proposition-valued computation and lowers to
     `Triple 1 mx (fun P => 𝟙⟦P⟧)` (`triple_propInd_self_iff_prEvent_eq_one`)

2. **Lower-bound event goals** → stay inside unary VCGen by reusing the same `Triple` shell:
   - `r ≤ Pr{let x ← oa}[p x]` / `Pr{let x ← oa}[p x] ≥ r` → `Triple r oa (fun x => 𝟙⟦p x⟧)`,
     and over several draws `Triple r mx (fun P => 𝟙⟦P⟧)` (`triple_propInd_self_iff_le_prEvent`)

3. **Probability equalities** (`Pr{...}[...]`, applied `𝒟[...]` masses, or output measures):
   - Plain `vcstep` first normalizes common `map`/`bind` surface syntax (`map_eq_bind_pure_comp`,
     `bind_assoc`), then preview-selects the best bounded swap/congruence plan from the fast path
   - `vcstep rw` performs exactly one top-level bind-swap rewrite
   - `vcstep rw under n` rewrites one swap beneath `n` shared outer bind prefixes
   - `vcstep rw normalize` runs the deeper bounded planner used for explicit suggestions
   - `vcstep rw congr` / `vcstep rw congr'` expose one or more shared binds explicitly
   - Swaps use `OracleComp.prEvent_bind_bind_swap` / `OracleComp.evalDist_bind_bind_swap`
     (countable responses) or their `_of_uniform` variants; congruence uses
     `OracleComp.prEvent_bind_congr_of_support` / `OracleComp.evalDist_bind_apply_congr_of_support`,
     leaving the continuations at the possible outputs of the shared prefix

Other probability goals are not steps: `by_hoare` rewrites an event probability as an
expectation `wp oa (fun x => 𝟙⟦p x⟧)`, and `pvcgen` evaluates it.

**The routes of `pvcgen`** (`Tactics/Unary/Pvcgen.lean`). Before routing, `1 = Pr{…}[…]` is
turned around, and the laws of the simp set `pvcgen_events` rewrite the goal and the hypotheses:
a complement becomes a difference (`prEvent_not_eq_one_sub`), `oa =ᵈ ob`
becomes an equality of every expectation (`evalDistEq_iff_forall_wp_eq`), and the mass
`𝒟[p <$> oa] {True}` becomes the event `Pr{let x ← oa}[p x]`. When the goal or a hypothesis
mentions `OptionT`, the laws of the simp set `pvcgen_optionT` then read an event of an `OptionT`
program as the expectation of its indicator in the lower reading, with an absent result counted
`0` (`prEvent_OptionT_eq_wp`), and step it through binds, lifts and `OptionT.mk` to the
`OracleComp` programs it runs (`wp_OptionT_bind`, `wp_OptionT_liftM`, `wp_OptionT_mk` in
`Unary/WP/Lower.lean`). Their keys match every event and every expectation of a bind, in any
monad, so they run only then. Each goal then takes the first route that closes it, in the order
below, except that a comparison of two expectations (a bound `e ≤ e'` whose left side is an
expectation or an event) tries `compute` before `pointwise` and `lower`. A finish closes what each
route leaves (below). While `pvcgen` runs, the lemmas tagged `@[pvcgen_simp]`
(`Tactics/Unary/PvcgenAttr.lean`) are in the default simp set, as `attribute [local simp]` would
put them, so the finish, the comparison and the `programs` route use them: equations that should
not be global `simp` lemmas because they change a normal form other proofs rely on, such as the
summand lemmas `QueryImpl.simulateQ_add_liftM_left` and `_right`. The arguments of `pvcgen [...]`
join every one of these calls. Before routing they rewrite the goal and the hypotheses, except that
a hypothesis among them is not rewritten by itself: `simp only [h] at *` would make it `True`, and
a triple `h` would no longer be a specification for core `vcgen`. A route starts only when its
first step applies to the goal: core `vcgen` only on a triple, a `wp` application or a `⊑` bound
on one, read with core's own `Lean.Elab.Tactic.VCGen.inferProgType?` after unfolding reducible
constants, since `vcgen` prepares the goal for `grind` before it rejects it; the `support` route
only on `∀ x ∈ support oa, …`, `∀ x ∈ finSupport oa, …`, `∀ x, CanReturn oa x → …`,
`AllOutputs p oa` or `support oa ⊆ s`; the lowerings of events only when the goal mentions
`prEvent`; the run bridges only when it mentions `StateT.run` or `ReaderT.run`; the handler runs
only when it mentions `simulateQ`.

1. `support`: `∀ x ∈ support oa, p x`, or the same over `finSupport`
   (`mem_finSupport_iff_mem_support`), `∀ x, CanReturn oa x → p x`, `AllOutputs p oa` or
   `support oa ⊆ s`, as `wp oa p ⊥` in the necessary reading
   (`OracleComp.Necessary.wp_iff_forall_support`, and the others by definition), stepped by core
   `vcgen` with the `@[spec]` rules of `Unary/WP/NecessarySpecs.lean`. Where `vcgen` stops at a
   program it has no rule for, the route replaces the program by its support, as `Spec.ofSupport`
   would: it introduces the output, named after the program's bound variable, and its support
   hypothesis, inaccessible; splits the result of an `OptionT` or `ExceptT` program by its
   constructors; and runs `vcgen` again. A specification passed as an argument, such as
   `Spec.ofSupport (verify _ _).run`, takes precedence, and that run is then not split. The code
   after a conditional is proved once (`vcgen +jp`), under the disjunction of the branches that
   reach it: `n` conditionals in sequence leave one condition with `n` disjunctions, not `2ⁿ`
   conditions. Core `vcgen` shares that code only for a precondition `⊤`, which every support goal
   has and a probability goal does not, so the other routes still step each branch to the end. The
   finish closes the conditions it can, and `grind` those that remain: it splits the disjunctions
   as it needs them, and instantiates hypotheses about the support of a sub-program.
   When the first call in a bind has a head and arity in the simp index, `pvcgen` tries the
   finishing `simp` before all of this. Primitive queries still go to core. An equation about a
   one-message protocol run can require an instance on a reducible protocol specification that
   `vcgen` would unfold. On other support goals it tries this simplification only if the support
   route leaves conditions. If both attempts fail, the conditions remain. A simplification success
   replays with `pvcgen compute`. Explicit `pvcgen support` runs the support route alone.
2. `triple`: core `vcgen` with the `@[spec]` rules of `Unary/WP/LowerSpecs.lean`, on the goal as
   stated. Core steps binds, conditionals, matchers and transformer layers, and uses the triples
   in the local context as rules. A `List.foldlM` loop without an invariant tries the goal's
   postcondition, and the postcondition of each hypothesis about the loop body, as the invariant
   `fun _ _ s => I s`.
3. `pointwise`: `Pr{…}[…] = 1` or `r ≤ Pr{…}[…]` as a triple
   (`triple_propInd_self_iff_prEvent_eq_one`, `triple_propInd_self_iff_le_prEvent`), stepped with
   the pointwise rules (`OracleComp.Lower.Pointwise`), which descend through every draw.
4. `lower`: `r ≤ Pr{…}[…]` as a triple, stepped with the exact rules, which keep the value of a
   fractional event.
5. `compute`: every event as an expectation (`prEvent_eq_wp`), evaluated by the `ExactWPMonad`
   equations and the oracle, loop and simulation equations of `Unary/HoareTriple.lean` and
   `Unary/SimulateQ.lean`, uniform draws as finite averages. The goal is evaluated once, and both
   the finishing `simp` and the comparison start from that evaluation. A comparison of two
   expectations of one program becomes a comparison of their postconditions on its support
   (`wp_mono_of_support`), by cases on each indicator. When neither closes the goal, a whole run
   of the logging oracle, or of the lazy random oracle, is rewritten into the program it runs
   (`Unary/HandlerRuns.lean`) and evaluated again: a logged run has the expectations of the
   program, and a lazy random oracle has those of a uniform table sampled up front. A bound
   `Pr{…}[p] ≤ Pr{…}[q] + ε` on one program is proved up to bad: each hypothesis
   `∀ x, A x → …` offers the complement of `A` as the bad event, off which `p` must imply `q`
   (`prEvent_le_prEvent_add_prEvent_of_imp`), and the route evaluates the probability of the bad
   event against `ε`. A candidate counts only if both halves close; otherwise the next one is
   tried.
6. `programs`: queries and simulations in normal form for the default simp set.

**Support goals, events and `wp`.** The routes read `wp` in three ways. A support goal
`∀ x ∈ support oa, p x` is `wp oa p ⊥` in the necessary reading, by definition
(`OracleComp.Necessary.wp_iff_forall_support` holds by `Iff.rfl`). An event
`Pr{let x ← oa}[p x]` is the expectation `wp oa (fun x => 𝟙⟦p x⟧)` in the exact reading
(`prEvent_eq_wp_propInd`), and `Pr{…}[p] = 1` and `r ≤ Pr{…}[p]` are the triples
`⦃1⦄ oa ⦃𝟙⟦p ·⟧⦄` and `⦃r⦄ oa ⦃𝟙⟦p ·⟧⦄` of the lower reading. Under uniform answers the readings
agree at probability one: `Pr{let x ← oa}[p x] = 1 ↔ ∀ x ∈ support oa, p x`
(`OracleComp.prEvent_eq_one_iff`), and the necessary `wp` of `p` holds exactly when the expectation
of its indicator is one (`OracleComp.WP.Coherence.wp_qual_iff_wp_prob_indicator_eq_one`). Each
bridge is an equation or an equivalence, so it also rewrites backwards:
`rw [← prEvent_eq_wp_propInd]` reads an expectation of an indicator as an event, and
`rw [OracleComp.ProgramLogic.triple_propInd_self_iff_prEvent_eq_one]` a triple as an event; the
simp set `wp_to_prEvent` collects these backward readings. A lemma
about the support of a sub-program serves every route: as a hypothesis or argument for the finish,
or as `Spec.ofSupport` for core `vcgen`. PolyFun's angelic reading
(`MonadAttach.toWPMonadAngelic`), in which `wp oa p ⊥` says that `p` holds at some possible
output, would serve existential support goals; VCVio does not expose it, and `pvcgen` has no route
for it.

The finishing `simp` reindexes a sum along a bijection in its body with the simprocs
`reindexSum` and `reindexTsum` (`ToMathlib/Tactic/Simproc/ReindexSum.lean`): when every
occurrence of `x` in `F x` lies inside a subterm `g x` of the index type, and `g` is bijective,
`∑ x, F x` becomes `∑ y, G y` with `F x = G (g x)`. The bijection comes from a hypothesis
`Function.Bijective g`, an equivalence, a group translation (`a + x`, `x + a`, `x - a`, `a * x`,
`x * a`) or an involution that `simp` checks (`m ^^^ x`, `-x`, `c - x`). So an event of `m ^^^ k`
for a uniform `k`, as in a one-time pad, has the probability of the same event of `k`, and a
uniform draw re-randomized through `k ↦ m ^^^ k` changes no expectation. Outside `pvcgen`, pass
them to `simp` as `simp [↓reindexSum, ↓reindexTsum]`, before other lemmas rewrite the body.
The finish also evaluates a filter of an explicit finite set element by element
(`Finset.filter_insert`, `Finset.filter_singleton`): the default simp set counts a uniform `Bool`
draw as `{x ∈ {true, false} | p x}.card`, which becomes a number once each `p x` is decided.
The finishing `simp` leaves out `IsEmpty.forall_iff` and `IsEmpty.exists_iff`, unless a
hypothesis says that a type is empty (`IsEmpty α` or `¬Nonempty α`): their instance argument
starts a failing instance search at every quantifier, which cost a tenth of a second or more per
search on goals with many binders. When the finishing `simp` and `simp_all` leave a goal with a
conditional on a free condition, and the goal mentions no `wp`, event, sum or `ENNReal`, the finish
splits it (`split_ifs`) and runs `simp_all` in each case, and keeps the split only when that closes
the goal. A conditional in a returned value, as in `pure (if b then n else 0)` after a coin `b`, is
not a conditional of the program: core `vcgen` leaves it in the verification condition
`(if b = true then n else 0) < 5`, and no `simp` lemma splits it. Indicators are conditionals in
`ENNReal` that the finishing `simp` has already decided where the hypotheses decide them; splitting
them as well closed no further goal of the program-logic tests and cost up to 1.8 times as much on
some goals.

Before the finishing `simp`, the finish tries `grind` on a statement of logic about supports: a
proposition that mentions `support`, mentions no `wp`, event, sum or `ENNReal`, mentions no
program outside a `support`, and in which neither it nor a hypothesis takes the support of a
bind, a pure value, a map, a conditional or a match, which the finishing `simp` evaluates first.
The support lemmas carry `grind` annotations (`support_bind`, `mem_support_bind_iff`,
`support_map`, `support_query`, `support_uniformSample`, …), and `HasQuery.instOfMonadLift_query`
rewrites a query written `query t` into the lifted primitive query those lemmas are stated for, so
`grind` combines hypotheses such as `∀ x ∈ support oa, P x` with the goal. The test is syntactic
and runs before `grind`, because a `grind` that fails still pays its setup, often more than a
whole finishing `simp`.

In the event routes, the run of a `StateT` or `ReaderT` program is handed back to the
transformer (`StateT.wp_run_eq`, `ReaderT.wp_run_eq` in `Unary/WP/Run.lean`), so that core's
transformer rules and loop invariants apply. When no route closes a goal whose evaluation looks
up a cache at a query other than the one stored there (`(c.cacheQuery t u) t'` or
`Function.update f t v t'`), `pvcgen` splits on whether `t' = t` and tries the routes on each
case, up to two nested splits. If neither a route nor a split closes the goal, `pvcgen` leaves
the conditions of the `support` route on a support goal, and otherwise leaves the goal as far as
evaluation takes it: the state the `compute` route reached, evaluated and finished, or only
evaluated when the finish reaches the recursion limit, or the goal as it was when the evaluation
itself reaches that limit. It then reads the expectations and
triples of indicators in the goal and the hypotheses back as events with the simp set
`wp_to_prEvent`, so that the lemmas about `Pr` apply to what it leaves:
`wp oa (fun x => 𝟙⟦p x⟧)` and `wp oa (fun x => if p x then 1 else 0)` become
`Pr{let x ← oa}[p x]` (the reverse of `prEvent_eq_wp_propInd` and `prEvent_eq_wp_indicator`),
a constant factor comes out of the expectation, nested expectations become the event of a bind
(the reverse of `ExactWPMonad.wp_bind`), `⦃r⦄ oa ⦃𝟙⟦p ·⟧⦄` becomes `r ≤ Pr{let x ← oa}[p x]`, and
`OracleComp.ProgramLogic.wp_punit_eq_wp` turns the `PUnit.unit` that `simp` writes for the
exception postcondition back into `wp`. The set reverses lemmas of the default simp set, so use it
as `simp only [wp_to_prEvent]`; `pvcgen` applies it only to the goals it leaves, never inside a
route.
`VCVioTest/ProgramLogic/VCGenCoreDelegation.lean`, `VCVioTest/ProgramLogic/HandlerRuns.lean` and
the north-star suite `VCVioTest/ProgramLogic/NorthStar.lean` exercise it,
`VCVioTest/ProgramLogic/PvcgenLemmas.lean` the arguments, the simp sets and the goals it leaves,
and `VCVioTest/ProgramLogic/PvcgenSupport.lean` support goals.

Each route runs without error recovery, as an alternative of `first` does, so a step that fails
fails the route instead of admitting its goal with an error, and the state and info trees of a route
that does not close the goal are discarded. Each fixed list of lemmas that a step rewrites with is
a simp set, registered in `Tactics/Unary/Pvcgen.lean` and declared in
`Tactics/Unary/PvcgenAttr.lean`: `pvcgen_events` and `pvcgen_optionT` before routing,
`pvcgen_triple`, `pvcgen_structure`, `pvcgen_uniform` and `pvcgen_wp` for the evaluation,
`pvcgen_bridge` for the run bridges, `pvcgen_runs` for the handler runs, `pvcgen_programs` for the
`programs` route and `pvcgen_finish` for the finishing `simp`. A set is indexed when its lemmas are registered, where a
list in a tactic is elaborated again by every call.

**Loop invariants in `vcstep`**: use `vcstep inv I` to pass the invariant of a `List.foldlM` or
`List.mapM` loop, in the form of core's loop rules. Under the lower reading, `oa.replicate (n + 1)`
and `oa.replicate 0` unfold by `OracleComp.replicate_succ_bind` and `OracleComp.replicate_zero`.

**Naming and suggestions**: plain `rvcstep` keeps the stable execution path. `rvcstep?` runs a
planner-backed version of the same next move and emits a concrete `Try this` script, typically
surfacing an explicit `using ...` hint, `with theorem`, or `as ⟨...⟩` clause that you can paste
back into the proof. `vcstep?` does the same on a probability equality, and may emit a grouped
multi-step replay when the best explanation is an explicit rewrite chain.

**Unary specifications**: tag a unary triple with core's `@[spec]` (`@[local spec]`, or
`scoped[NS] attribute [spec]` for one reading) to make it available to `vcstep`, core `vcgen` and
`pvcgen`, or pass it once with `vcstep with thm`. Core matches a bare theorem name against the
goal and leaves its hypotheses as conditions; an applied term with implicit arguments left open
may fail to match, so fix them (`thm (spec := spec) h`) or pass the bare name. VCVio's rules for
the oracle primitives are in `Unary/WP/LowerSpecs.lean` and `Unary/WP/NecessarySpecs.lean`; the
generic rules for `StateT`, `ReaderT`, `WriterT`, `OptionT` and `ExceptT` are core's and
PolyFun's. `@[vcspec]` rejects unary theorems.

**Relational lookup**: mark a relational `RelTriple`, `RelWP`, or quantitative
`VCVio.ProgramLogic.RelTriple` theorem with `@[vcspec]` to register it for bounded lookup by the
heads of its two computations.
This is especially useful for automation-oriented `simulateQ` transport lemmas whose outer
computation heads are stable but whose inner invariants or projection arguments still come from
the local context. Relational registered rules are tiered internally:
plain `rvcstep` / `rvcgen` use default-safe structural and leaf entries, while
rules that choose cuts, bijections, or broad theorem search are reached through
`rvcstep with thm`, `rvcstep using t`, `rvcfinish`, or `rvcgen!`.
This keeps ordinary rule ordering stable when new `@[vcspec]` lemmas are added.

### Handler Normalization

| Tactic | Goal shape | What it does |
|--------|-----------|--------------|
| `handler_step` | handler-heavy `FreeM` / `QueryImpl` / `simulateQ` / transformer goals | Runs one `simp only [handler_nf, handler_simp]` normalization pass to expose the next handler body or run-shape |

`handler_step` is deliberately thin. Use it when a proof is stuck behind
handler combinators such as cache overlays, logging handlers, counting
handlers, or state-transformer maps; then continue with `vcstep`, `rvcstep`,
`rvcgen`, or direct proof steps.

PolyFun owns the generic `handler_nf` rules for `FreeM`,
`PFunctor.Handler.Stateful`, `StateT`, and standard `WriterT`. VCVio's
`handler_simp` set adds oracle simulation, query instrumentation,
caching, and local WriterT compatibility equations. It also carries the two
`StateT` equations for a handler that reads its state and then branches
(`StateT.run_get_bind`, `StateT.run_ite`), which `handler_nf` lacks.
Downstream code can use the two sets independently. `handler_step` rewrites
with both at once, in a single `simp only [handler_nf, handler_simp]` call.

**Raw `wp` equations**: an equation between `wp` terms is not a step. Rewrite with PolyFun's
`ExactWPMonad.wp_pure`, `wp_bind`, `wp_map`, `wp_ite` and `wp_dite` and VCVio's equations for the
oracle primitives (`wp_query`, `wp_HasQuery_query`, `wp_uniformSample`, the `replicate`, `mapM`
and `foldlM` unfoldings, and the `simulateQ` and `liftComp` transport rules), or let the `compute`
route of `pvcgen` evaluate it.

**Bind normalization**: `rvcstep` (and therefore `rvcgen`) runs a best-effort
`simp only [bind_assoc, pure_bind, bind_pure_comp, Functor.map_map, map_pure]` pre-pass on the
relational goal before deciding which structural rule to apply. This flattens nested binds and
strips pure-bind layers so that the bind decomposition rule fires on aligned shapes, and so that
goals that simplify to pure-pure or refl close immediately.

**Augmented leaf closure**: the relational leaf closer (`tryCloseRelGoalImmediate`, plus the
cheap leaf finish at the end of `rvcgen`) tries, in order:
1. `assumption`
2. `relTriple_refl` / `relTriple_eqRel_of_eq rfl` / `relTriple_pure_pure` /
   quantitative `VCVio.ProgramLogic.RelTriple` pure (canonical reflexive and pure-pure leaves);
3. a `subst_vars`-driven retry of the same closers (resolves syntactically-distinct pure
   values unified by local equality hypotheses);
4. a symmetric `relTriple_pure_pure ∘ symm` step for postconditions written in the swapped
   direction;
5. `relTriple_post_const` with `trivial`, only when the postcondition has been classified as
   vacuous (it reduces to a trivially provable proposition such as `() = ()` after
   introduction).

The structural core of `rvcstep` / `rvcgen` (`runRVCGenCore`) also closes a goal with a
vacuous postcondition, trying `relTriple_true _ _` (the postcondition is structurally
`fun _ _ => True`, discharged via the universal product coupling, since `OracleComp` has no
failure mass) and then `relTriple_post_const`.

Consequence/search closing is opt-in through `rvcfinish` or `rvcgen!`; plain
`rvcgen` keeps to structural steps plus cheap leaf closure so rule-order changes
stay predictable.

**Explicit relational strategies**: `rvcstep sym`, `rvcstep upto R`,
`rvcstep trans mid`, and `rvcstep swap left/right` are strategy commands, not
default automation.
The initial `trans` support is the equality-transport shape: it splits
`⟪oa ~ ob | R⟫` into either `⟪oa ~ mid | EqRel _⟫` / `⟪mid ~ ob | R⟫`
or the dual `⟪oa ~ mid | R⟫` / `⟪mid ~ ob | EqRel _⟫`.
The `swap` variants use that EqRel transport shape with the independent-bind
commutativity lemma, then leave the aligned relational goal. The `using R`
variants immediately take the next aligned bind step with cut relation `R`.
Do not emulate stronger coupling transitivity with broad theorem search until
the full semantic gluing lemma and goal shape are added.

**Pass budget**: exhaustive `rvcgen` runs are bounded by
`set_option vcvio.vcgen.maxPasses <n>`. The default is conservative so large proofs stay
predictable; if you intentionally want a longer exhaustive run, raise the option locally around
that proof.

**Trace output**: set `set_option vcvio.vcgen.traceSteps true` to log the chosen planned step,
goal delta, and any planner alternatives that were previewed while debugging tactic choice.

### Raw WP Tactics

Raw `wp` bounds (`_ ≤ wp _ _`) use the same unary entrypoints rather than a separate tactic
family: `vcstep` and `pvcgen` treat the bound as a triple (`triple_toLE`).


### Probability Equality Control

All probability-equality control now lives under `vcstep`.

| Tactic | What it does |
|--------|--------------|
| `vcstep` | Fast dispatcher for common probability-equality steps: syntax normalization, swap, congruence, and bounded compositions chosen by preview |
| `vcstep rw` | Rewrites one top-level bind swap without trying to close the goal |
| `vcstep rw under n` | Rewrites one bind swap under `n` shared outer bind prefixes on one side |
| `vcstep rw normalize` | Runs the bounded probability-equality planner explicitly, without broadening plain `vcstep` |
| `vcstep rw congr` | Reduces `Pr{let y ← mx >>= f₁}[q y] = Pr{let y ← mx >>= f₂}[q y]` to a pointwise goal, auto-introducing `x` and `hx : x ∈ support mx`; the explicit `as ⟨...⟩` form can peel multiple shared binds at once |
| `vcstep rw congr'` | Same, but without the support restriction; the explicit `as ⟨...⟩` form can peel multiple shared binds at once |

### Automation

| Tactic | What it does |
|--------|--------------|
| `rvcgen` | Exhaustive relational VCGen over all open goals, with automatic lowering from `=ᵈ` / output-measure equality and cheap leaf closure |
| `rvcfinish` / `rvcgen!` | Opt-in residual search and consequence closing |
| `rel_dist` | Turns `RelTriple oa ob (EqRel α)` into `oa =ᵈ ob` |

## Probability Equality Guide

### What plain `vcstep` handles

On probability equalities, plain `vcstep` already tries the common bind-swap and
bind-congruence patterns:

1. **Direct event equalities**: `Pr{let z ← mx >>= ... >>= ...}[q z] = Pr{let z ← my >>= ... >>= ...}[q z]`
2. **Nested bounded rewrites**: automatically peels small shared-bind prefixes and prefers a
   closing swap/congruence plan when one is available
3. **Surface `map` wrappers**: normalizes the common `map_eq_bind_pure_comp` / `bind_assoc` shape
   before searching for swaps or congruence

### When to use the explicit `rw` subcommands

- **Need to keep going after a swap**: use `vcstep rw`
- **Need to swap below shared outer binds**: use `vcstep rw under n`
- **Need the bounded planner to choose a swap/congruence chain now**: use `vcstep rw normalize`
- **Need to expose one or more common outer binds with support information**: use `vcstep rw congr`
- **Need the support-free congruence variant**: use `vcstep rw congr'`
- **Need the full explicit replay for a bounded nested swap**: use `vcstep?`
- **Need a deeper swap than the current bounded automation knows**: peel outer layers manually, or
  use `vcstep?` to see the best bounded replay the planner found before finishing the rest by hand

### Key insight: events vs output measures

The underlying bind-swap lemmas are `OracleComp.prEvent_bind_bind_swap` for events and
`OracleComp.evalDist_bind_bind_swap` for output measures. A point mass `Pr{let y ← oa}[y = x]` is the event
`(· = x)`, and `Pr{…}[…]` elaborates its final draw as a map, so the `vcstep`
probability-equality machinery normalizes with `map_eq_bind_pure_comp` / `bind_assoc` before
matching either shape.

### Patterns

**Standalone swap**:
```lean
vcstep
```

**Rewrite one swap and continue**:
```lean
vcstep rw
```

**Rewrite under one shared bind**:
```lean
vcstep rw under 1
```

**Run the bounded probability-equality planner explicitly**:
```lean
vcstep rw normalize
```

**Expose one common bind with support information**:
```lean
vcstep rw congr
exact h _ ‹_›
```

**Expose one common bind without support information**:
```lean
vcstep rw congr'
rename_i x
```

**Expose two shared binds explicitly at once**:
```lean
vcstep rw congr' as ⟨x, y⟩
```

## Relational Infrastructure

### RelTriple (pRHL coupling)

```lean
abbrev RelPost (α β : Type) := α → β → Prop
def EqRel (α : Type) : RelPost α α := fun x y => x = y

-- ⟪oa ~ ob | R⟫
abbrev RelTriple (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β)
    (R : RelPost α β) : Prop
```

Key rules:

| Rule | Use |
|------|-----|
| `relTriple_pure_pure` | Both sides are `pure`, prove `R a b` |
| `relTriple_bind` | Decompose bind on both sides |
| `relTriple_refl` | Same computation → `EqRel` |
| `relTriple_eqRel_of_eq` | Definitionally equal → `EqRel` |
| `relTriple_eqRel_of_evalDistEq` | Equal in distribution (`=ᵈ`) → `EqRel` |
| `relTriple_query` | Same query → `EqRel` on response |
| `relTriple_query_bij` | Same query with bijection `f` → `fun a b => f a = b` |
| `relTriple_uniformSample_bij` | Uniform sampling with bijection |
| `relTriple_if` | Synchronized conditional |
| `relTriple_post_mono` | Weaken postcondition |
| `evalDistEq_of_relTriple_eqRel` | Extract `oa =ᵈ ob` from an `EqRel` triple; `evalDist_eq_of_relTriple_eqRel` gives the output measures in any structure |
| `prEvent_eq_of_relTriple_eqRel` | Equal event probabilities from `EqRel` triple |
| `prEvent_le_of_relTriple` | Event inequality from an implication along the coupling |

### Comparing observable traces

Choose what the observer sees and put it in the second component of each computation's output.
For two runs with the same public inputs, use `OracleComp.Leakage.TraceNoninterference` when
you can couple the runs so that their traces agree almost surely. Use
`OracleComp.Leakage.ProbLeakFree` to compare the two trace laws directly, or
`OracleComp.Leakage.LeakageBound` to bound the probability gap for every trace event.
If the observer sees a ciphertext as well as a side channel, use the pair as the trace.
See the [leakage judgments and composition rules](../../VCVio/ProgramLogic/Relational/Leakage.lean).

The [one-time-pad trace proof](../../Examples/OneTimePad/LeakageFree.lean) uses a `Unit` cost.
Even an empty sequence of queries gives the same trace as a nonempty one.
For an exact count, the [explicit fair-bit key sampler](../../Examples/OneTimePad/ComputationalComplexity.lean)
makes one coin query per bit on every complete path.

### Relational simulateQ

For oracle simulation with state invariants:

```lean
relTriple_simulateQ_run :
  (∀ t s₁ s₂, R_state s₁ s₂ → RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
    (fun p₁ p₂ => p₁.1 = p₂.1 ∧ R_state p₁.2 p₂.2)) →
  R_state s₁ s₂ →
  RelTriple ((simulateQ impl₁ oa).run s₁) ((simulateQ impl₂ oa).run s₂)
    (fun p₁ p₂ => p₁.1 = p₂.1 ∧ R_state p₁.2 p₂.2)
```

### Handler `@[spec]` catalog (`Unary/HandlerSpecs.lean`)

Per-call `Std.WP.Triple` specs under `open scoped OracleComp.Necessary`, tagged `@[spec]`
for core `vcgen` to compose through multi-query handler programs:

| Handler | Spec | Postcondition |
|---------|------|---------------|
| `cachingOracle` | `cachingOracle_triple` | `cache₀ ≤ cache' ∧ cache' t = some v` (shared live-query + cache-monotonicity) |
| `seededOracle` | `seededOracle_triple` | branch on `seed t`: `nil → no-op`, `cons u us → pop head` |
| `loggingOracle` | `loggingOracle_triple` | `log' = log₀ ++ [⟨t, v⟩]` (always extend the log) |
| `countingOracle` | `countingOracle_triple` | `toAdd qc' = qc₀ + QueryCount.single t` (additive writer via the monoid bridge) |
| `costOracle` | `costOracle_triple` | `s' = s₀ * costFn t` for arbitrary `[Monoid ω]` |

The `WriterT`-based handlers come in both `Append`-parameterized
(`loggingOracle`) and `Monoid`-parameterized (`countingOracle`,
`costOracle`) flavors. Their core interpretations are `WriterT.AppendWP` and
`WriterT.MonoidWP`.

### Whole-program invariant preservation

The support-based rules lift a property preserved by each query through `simulateQ`.
The [state rules](../../VCVio/OracleComp/SimSemantics/StateT/PreservesInv.lean) track the
state passed to each handler call. The [writer rules](../../VCVio/OracleComp/SimSemantics/WriterT/PreservesInv.lean)
track the product of the increments the calls emit.

| Definition | Shape | Meaning |
|------------|-------|---------|
| `QueryImpl.PreservesInv` | `σ → Prop` | every `(impl t).run σ₀` keeps the state invariant |
| `QueryImpl.WriterPreservesInv` | `ω → Prop` under `[Monoid ω]` | for every prefix `s₀` satisfying `Inv` and every supported query increment `w`, the product `s₀ * w` satisfies `Inv` |
| `QueryImpl.WriterPreservesInv.of_mul_closed` | — | if `Inv` is closed under multiplication, it suffices to prove it for each supported increment |
| `OracleComp.simulateQ_run_preservesInv` | — | lift per-query `PreservesInv` to whole simulation |
| `OracleComp.simulateQ_run_writerPreservesInv` | — | writer analogue |

`Std.WP.Triple`-fronted whole-program lifts (`Unary/HandlerSpecs.lean`):

| Theorem | Shape |
|---------|-------|
| `simulateQ_triple_preserves_invariant` | `StateT` version |
| `simulateQ_writerT_triple_preserves_invariant` | `WriterT` (monoid) version |

Both instantiate PolyFun's `PFunctor.FreeM.triple_liftM_invariant`, which lifts a per-call
invariant through `PFunctor.FreeM.liftM` into any `Std.WP.WPMonad`.

For `countingOracle`, adding a query preserves a lower bound on the accumulated count.
For `costOracle`, if each charge belongs to a submonoid, every run starting in that
submonoid stays in it. A fixed upper bound asks a different question. A natural-number
counter at `B` satisfies `s ≤ B`, but a query that costs one takes it to `B + 1`.
To bound the total charge on every completed path of a particular program, use
[`WorstCaseCostBound`](../../VCVio/OracleComp/QueryTracking/CostModel.lean).

Worked examples in `HandlerSpecs.lean`:

| Example | What it shows |
|---------|---------------|
| `simulateQ_cachingOracle_preserves_cache_le` | Whole-simulation cache monotonicity for `cachingOracle` (`StateT`) |
| `simulateQ_cachingLoggingOracle_preserves_cache_le` / `..._log_prefix` | Stacked `StateT` handler preserves each component's invariant |
| `simulateQ_countingOracle_preserves_le` | Whole-simulation count monotonicity for `countingOracle` via the `WriterT` lift with `I qc := qc₀ ≤ Multiplicative.toAdd qc` |
| `simulateQ_costOracle_preserves_submonoid` | Submonoid closure: if `costFn t ∈ S` for every `t`, the accumulated cost stays in `S` |

### Unary-to-relational handler lift (`Relational/HandlerFromUnary.lean`)

For plain `OracleComp` computations, `Relational/FromUnary.lean` pairs two core triples under the
necessary reading (`open scoped OracleComp.Necessary`) with the product coupling:
`relTriple_prod_of_triple` takes `⦃ True ⦄ oa ⦃ P ⦄` and `⦃ True ⦄ ob ⦃ Q ⦄` and gives
`RelTriple oa ob (fun a b => P a ∧ Q b)`. The handler lift below is its stateful analogue.

If each handler has a `Std.WP.Triple` spec (produced by core `vcgen` or a
`@[spec]` lemma), you do not have to assemble per-call `RelTriple`s by
hand. The lift converts unary handler specs plus a synchronization
condition into a whole-program `RelTriple`:

```lean
relTriple_simulateQ_run_of_triples :
  (∀ t s, Triple (impl₁ t) ⌜· = s⌝ (⇓a s' => ⌜Q₁ t s a s'⌝)) →
  (∀ t s, Triple (impl₂ t) ⌜· = s⌝ (⇓a s' => ⌜Q₂ t s a s'⌝)) →
  (hsync : Q₁ ∧ Q₂ ⇒ output equality + R_state preservation) →
  R_state s₁ s₂ →
  RelTriple ((simulateQ impl₁ oa).run s₁) ((simulateQ impl₂ oa).run s₂)
    (fun p₁ p₂ => p₁.1 = p₂.1 ∧ R_state p₁.2 p₂.2)
```

### Choosing a per-query simulation rule

Choose a rule from the per-query fact available to the proof. For a sum of stateful handlers,
`relTriple_add_apply_run` combines the two per-query couplings. Apply it recursively for a nested
sum. For guards on related states, `relTriple_if_of_iff` takes the equivalence of the two guards.

| Variant | Use when |
|---------|----------|
| `relTriple_simulateQ_run`, `relTriple_simulateQ_run'` | Related states and equal answers at each query. Keep the final state or project it away. |
| `relTriple_simulateQ_run_mono` | Answers may differ and the per-step proof also couples their continuations. |
| `prEvent_le_of_relTriple_simulateQ_run` | The joint postcondition implies one event from the other. |
| `relTriple_simulateQ_run'_of_impl_evalDistEq` | Per-query joint laws agree on equal starting states. |
| `relTriple_simulateQ_run_of_impl_eq_preservesInv`, `relTriple_simulateQ_run_eqRel_of_impl_eq_preservesInv` | Equal steps on an invariant. Keep the invariant or conclude equality of pairs. |
| `relTriple_simulateQ_run'_of_query_map_eq` | One handler projects to the other under a state map. |
| `QueryImpl.AgreeUntilBad.add`, `QueryImpl.DominatedUntilBad.add` | Each summand agrees up to bad or satisfies a one-sided event bound under a state projection. See [StateT/UntilBad](../../VCVio/OracleComp/SimSemantics/StateT/UntilBad.lean). |
| `relTriple_simulateQ_run_until_bad` | From related states whose first state is not bad, each query can be coupled so that the first state becomes bad, or the answers are equal in related states, and the first handler keeps bad states bad. `prEvent_simulateQ_run_le_add_prEvent_bad` and `measureETVDist_simulateQ_run'_le_prEvent_bad_of_relTriple` give the event and total-variation bounds. See [UntilBadCoupling](../../VCVio/ProgramLogic/Relational/SimulateQ/UntilBadCoupling.lean). |
| `relTriple_simulateQ_run_of_triples` | Full `(value, state)` postcondition (`StateT`) |
| `relTriple_simulateQ_run'_of_triples` | Only `EqRel α` on projected outputs (`StateT`) |
| `relTriple_simulateQ_run_of_impl_eq_triple` | Two handlers agreeing on `Inv`; preservation spec is a `Std.WP.Triple`; conclude `EqRel (α × σ)` |
| `relTriple_simulateQ_run_writerT` | Whole-program `WriterT` coupling from per-query `RelTriple`s plus a monoid-congruence hypothesis on the accumulated writers |
| `relTriple_simulateQ_run_writerT'` | Output-projection of `relTriple_simulateQ_run_writerT` (drops the writer component, yielding `EqRel α` on outputs) |
| `relTriple_simulateQ_run_writerT_of_impl_eq` | `WriterT` analogue of `relTriple_simulateQ_run_of_impl_eq_preservesInv`: two handlers with identical `.run` outputs yield `EqRel (α × ω)` on whole simulations |
| `relTriple_simulateQ_run_writerT_of_triples` | `WriterT` handler-level whole-program lift from unary triples (monoid variant) |
| `relTriple_simulateQ_run_writerT'_of_triples` | Output-projection of `relTriple_simulateQ_run_writerT_of_triples` |
| `relTriple_run_of_triple` | Per-call product coupling for `StateT` |
| `relTriple_run_writerT_of_triple` | Per-call product coupling for `WriterT` (`Append` variant, e.g. `loggingOracle`) |
| `relTriple_run_writerT_of_triple_monoid` | Per-call product coupling for `WriterT` (`Monoid` variant, e.g. `countingOracle`, `costOracle`) |
| `support_preservesInv_of_triple` | Convert `Std.WP.Triple` preservation into `support`-based preservation consumed by `SimulateQ.lean` (`StateT`) |
| `writerPreservesInv_of_triple` | `WriterT` analogue: produces `QueryImpl.WriterPreservesInv impl Inv` from a per-query `Std.WP.Triple` |

Whenever the handler's invariant-preservation proof already lives as a
`Std.WP.Triple`, prefer `relTriple_simulateQ_run_of_impl_eq_triple` over
the raw `relTriple_simulateQ_run_of_impl_eq_preservesInv` — the bridge
saves you from re-expressing the preservation as a `support`-based
quantifier.

With `QueryImpl.AgreeUntilBad.prEvent_simulateQ_run_le_add_bad_left`, preservation of bad by
the first handler charges an event difference to its final bad probability. With a state
projection, `QueryImpl.DominatedUntilBad.prEvent_simulateQ_run_le_map_or_bad` bounds the
second run's event by the projected event or bad in the first run.

The [two-oracle counter](../../Examples/ProgramLogic/ProofMode.lean) uses `handler_step` to
dispatch a count or reset query. Its whole-program proof applies `relTriple_simulateQ_run'`
with the invariant `min i 3 = min j 3`, then uses `relTriple_add_apply_run` to prove the count
and reset cases separately. To use a support hypothesis about a sequence of steps, peel
the bind with `mem_support_bind_iff` and identify the reset state with `mem_support_pure_iff`.
After normalizing the count step, `membership` with the same local rule identifies the final pair.

For a real-valued bound on two Boolean games, use `Measure.toReal_boolDist` on their finite
output measures. Applying `ENNReal.toReal_mono` needs a finite upper bound, as in the
[checked Boolean game example](../../Examples/ProgramLogic/ProofMode.lean). For one finite measure, `Measure.toReal_boolBias` gives the absolute
difference of the two outcome masses. When their sum is one, the bias is twice the distance
of the success probability from one half, as in `AKE.UAKE.boolBiasAdvantage_eq_two_mul_advantage`.
The checked example takes that total-mass equation explicitly and turns a finite bias bound
into half as large a bound on the real distance from one half.

### Identical Until Bad

```lean
measureETVDist_simulateQ_run'_le_prEvent_bad :
  (∀ t s, ¬bad s → ∀ q, Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
    Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2]) →
  (bad monotone for impl₁) →
  measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀)
    ≤ Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2]
```

The handlers need only agree on good-to-good steps, so they may disagree on the step that sets
a bad flag; `_of_run_eq` and `_of_evalDistEq` take agreement off bad input states instead. Only
the first handler has to keep bad states bad. No measurable structure is needed on the state.

When the handlers also differ on good steps, use
`measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad`. If they are within total
variation `ε t s` on each query `t` from each good state `s`, the runs are within `Pr[bad]` plus
the expected sum of `ε` over the queries the first run answers before its state turns bad. The
sum is `PFunctor.FreeM.cursorSumUntil` of the first handler's rule `handlerSpec impl₁`, a sum
over the positions of the computation, and needs no query budget. Two bounds on it are packaged:
`measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad` gives `qS * ε` for a fixed `ε`
on at most `qS` charged queries, and
`measureETVDist_simulateQ_run'_le_expectedQuerySlack_add_prEvent_bad` gives `expectedQuerySlack`
for a slack that depends on the state (`cursorSumUntil_le_expectedQuerySlack`).

### eRHL (quantitative relational logic)

With `open scoped OracleComp.ProgramLogic OracleComp.Rel.Quantitative`, the triple
`⦃pre⦄ oa ≈ₑ ob ⦃post⦄` means `pre ≤ eRelWP oa ob post`. Think of `post a b` as a reward
for pairing outputs `a` and `b`. To prove a lower bound, choose a coupling and compute its
expected reward. For two fair Boolean draws, the identity pairing gives reward one for
equality on every draw. Pairing each bit with its negation has the same marginals and gives
reward zero. The supremum for equality is one. More generally, a bijection of a uniform
answer space gives a coupling. When one side is `pure`, fixing its output reduces the bound
to the unary expectation on the other side.

The bind rule gives a lower bound because coupling in stages can restrict how the final
outputs are paired. Suppose the left program draws its fair bit before the bind and the
right program draws its bit in the continuation. For each fixed left bit the right draw
matches with probability one half. The two complete programs both return a fair bit, so
their final outputs admit an identity coupling with agreement probability one.

For a relation `R`, the notation `⟪oa ≈[ε] ob | R⟫` requires the supremum for its
indicator to be at least `1 - ε`. For each strictly smaller threshold, there is a coupling
whose expected reward exceeds it.
At zero error the supremum is one. Attainment at one is a separate claim.
Use the qualitative triple `⟪oa ~ ob | R⟫` when the proof needs a coupling under which
`R` holds almost surely. [pRHL](../../REFERENCES.md#prhl14)

For equality of outputs and finite oracle response types, a maximal coupling attains the
supremum. In that case `approxRelTriple_eqRel_iff_statEDist_le` converts the approximate
judgment in either direction to a statistical distance bound of `ε`. The output type
itself can be infinite.
[Maximal coupling construction](../../ToMathlib/MeasureTheory/Measure/Coupling/Maximal.lean)

When extending the rules, prove bounds for numeric postconditions first so that the
indicator case can use the same proof. Check the direction when adapting results from
the literature. Definition 4.1 of the eRHL paper uses the pre-expectation as an upper
bound on the expected postcondition under a witnessing star-coupling. VCVio uses the
precondition as a lower bound on the supremum over output couplings.
[eRHL](../../REFERENCES.md#erhl25)

## Game-Hopping Proof Skeleton

```lean
theorem my_security : g₁ =ᵈ gₙ := by
  game_trans g₂
  · by_equiv            -- g₁ =ᵈ g₂ via coupling
    rvcstep using R
    · rvcstep using f
      · exact hf
      · intro x
        exact hR x
    · intro a b hab
      rvcgen
  · game_trans g₃       -- g₂ =ᵈ gₙ
    · ...
    · ...
```

## Common Pitfalls

1. **Plain `vcstep` may close or progress a probability equality goal**: use
   `vcstep rw` / `vcstep rw under n` when you specifically want a rewrite and
   intend to continue.

2. **Import `VCVio.ProgramLogic.Tactics`**: tactics are defined there. If a file only imports `VCVio.ProgramLogic.Notation`, add/change the import.

3. **`game_rule` simp set**: many tactics use `simp only [game_rule]` internally. Ensure relevant `@[simp]` lemmas are in scope.

4. **`rvcstep using R`**: when Lean can't infer the witness for the current relational shape
   (bind cut, bijection, traversal input relation, or simulation invariant), provide it explicitly.

## Internal Architecture (`Sym`-backed Registries)

### Why `Lean.Meta.Sym.*`?

The planner needs to ask "given this `wp comp post` or `Triple pre comp post`
goal, which registered rules could fire?" *fast*, and without the cost or
surprises of `isDefEq` unfolding. Core Lean has been building a dedicated
symbolic toolkit under `Lean.Meta.Sym` precisely for this: `Sym.Pattern`
records a de Bruijn-encoded skeleton of the indexed sub-expression together
with its normalizing preprocess (`preprocessType` unfolds reducible
abbreviations, beta/zeta/eta-reduces, and elaborates universes); `Sym.DiscrTree`
is a thin wrapper over `Lean.Meta.DiscrTree` whose insertion keys come from
those preprocessed patterns and whose lookup is the pure structural
`getMatch`. Core also ships a `Sym.Simp.Theorems` bundle (discrimination-tree
+ `Sym.Simp.Theorem` records) that core's own Sym-based `vcgen` consumes
(`Lean.Elab.Tactic.VCGen`).

Building on `Sym.Pattern` + `Sym.DiscrTree` means the `@[vcspec]` registry shares the
same pattern preprocessing and lookup cost profile as future core tactics.

**Key alignment invariant**: `Sym.DiscrTree.getMatch` is purely structural, so
goal-side query terms must expose the same oracle-wrapper shapes as the pattern
side. All registry query functions therefore route the extracted computation
through `symMatchKey` (`Tactics/Common/Core.lean`), which recursively unfolds
only `OracleComp`, `OracleQuery`, and `OracleSpec.toPFunctor`. This targeted
normalization is necessary because `OracleComp` is a reducible alias of
`PFunctor.FreeM`, while deliberately avoiding `Sym.preprocessType`: applying
that declaration-oriented preprocessing to terms can unfold reducible user
programs and panic when a matcher contains loose de Bruijn variables. Without
the targeted unfolding, lookup can silently return no candidates (symptom:
`rvcstep` reports that no registered rule applied while the corresponding manual
step works).

### Registries and what they index

| File | Attribute | Role |
|------|-----------|------|
| `VCVio/ProgramLogic/Tactics/Common/Registry.lean` | `@[vcspec]` | Relational `RelTriple` / `RelWP` / quantitative `VCVio.ProgramLogic.RelTriple` rules, indexed by a `Sym.Pattern` on the left computation `oa`, with a secondary `rightHead?` filter on the right one |

Each entry carries a `SpecProof` (reusing the core-Lean type from
`Lean.Elab.Tactic.VCGen.SpecAttr`) so origins can be distinguished between a
global declaration, a local hypothesis, or a raw term. Priorities are parsed
from the attribute's optional priority argument (`@[vcspec (prio := 200)]`).

Unary specifications are core's `@[spec]` rules, indexed by Lean itself.

### Dispatch flow

1. **Unary steps** (`VCVio/ProgramLogic/Tactics/Unary.lean`): `vcstep` runs one step of core
   `vcgen` with the `@[spec]` rules in scope; `pvcgen` (`Tactics/Unary/Pvcgen.lean`) hands the
   whole goal to core `vcgen` or the exact `wp` equations. The probability-equality planner
   (`Tactics/Unary/ProbEq.lean`) chooses bind swaps and congruence steps.
2. **Relational VC-gen** (`VCVio/ProgramLogic/Tactics/Relational/Internals.lean`): on a
   `RelTriple`/`RelWP`/quantitative `VCVio.ProgramLogic.RelTriple` goal, the planner extracts the
   two computations, `whnfReducible`s them, asks the registry for candidate `VCSpecEntry`s via
   `getRegisteredRelationalVCSpecEntries`, filters by `kind` and `spec.compPattern`, previews each
   candidate (via `runRelationalVCSpecRule`, which calls the `runRVCGenStepWithTheoremDirect`
   applicator), and picks the best plan.
3. **Handler `@[spec]` rules**: unary handlers (`loggingOracle`,
   `cachingOracle`, …) use core Lean's `Std.WP.Triple` + `@[spec]` catalogue
   directly; those are indexed by Lean itself and consumed by core `vcgen`.

### Extending the registries

| Want to add… | Tag it with | Expected shape |
|--------------|-------------|----------------|
| A unary triple usable by `vcstep` / `vcgen` / `pvcgen` | core's `@[spec]` (scoped to a reading when it holds only there) | `Std.WP.Triple oa pre post epost`, written `⦃ pre ⦄ oa ⦃ post ⦄` |
| An equation for the `simp` calls of `pvcgen`, and of no other `simp` | `@[pvcgen_simp]` | Any `simp` lemma |
| A law of events that `pvcgen` applies before routing | `@[pvcgen_events]` | A `simp` lemma about `Pr{…}[…]` or `𝒟[…]` |
| A law for the event or expectation of an `OptionT` program, for the events step of `pvcgen` | `@[pvcgen_optionT]` | A `simp` lemma about `Pr{…}[…]` or `wp` of an `OptionT` program |
| A law that reads an expectation or triple as an event, for the goals `pvcgen` leaves | `@[wp_to_prEvent]` | A `simp` lemma whose right side is stated with `Pr{…}[…]` |
| A relational lemma usable by `rvcstep` / `rvcgen` | `@[vcspec]` | `RelTriple oa ob R`, `RelWP oa ob post`, or quantitative `VCVio.ProgramLogic.RelTriple pre oa ob post Lean.Order.bot Lean.Order.bot` |

Priorities (`@[vcspec (prio := 200)]`) follow the standard Lean convention: higher priority
entries are tried first within the same candidate pool.

## SymM Stability Note and Future Proof Repair

`Lean.Meta.Sym.*` is still under active development in core Lean. The APIs
we depend on today (`Sym.Pattern`, `Sym.DiscrTree`, `Sym.insertPattern`,
`Sym.getMatch`, `Sym.mkPatternFromDeclWithKey`, and `SpecProof` in
`Lean.Elab.Tactic.VCGen.SpecAttr`) are also used by core’s `vcgen`. Their interfaces can change between Lean releases. Expect the following classes of churn each
time we bump the toolchain:

- **Signature changes on `Sym.mkPatternFromDeclWithKey`**. If the selector
  signature changes (e.g. becomes `Expr → MetaM (Pattern × α)` instead of
  `Expr → MetaM (Expr × α)`), update `buildVCSpecEntry` in `Registry.lean` to match.
- **`Sym.Pattern` preprocessing behaviour**. If the default reducibility
  used by `preprocessType` shifts (e.g. stops unfolding certain abbreviations
  or starts unfolding more), the "folded vs unfolded head" helpers
  (`relWpBodyParts?`, `relTripleBodyParts?`, etc. in
  `Registry.lean`) may need to grow new cases. All of these live in a
  clearly-marked `Preprocessed-body head matchers` section.
- **`SpecProof` variants**. We only use `.global` today. If core splits or
  merges variants, `VCSpecEntry.declName?` plus the matching `MetaM` inserts need to be
  adjusted.
- **What core `vcgen` accepts**. `pvcgen` calls `vcgen` only on a goal from which core's
  `Lean.Elab.Tactic.VCGen.inferProgType?` reads a program type after `Sym.unfoldReducible`
  (`vcgenApplies` in `Tactics/Unary/Pvcgen.lean`). `vcgen` reads the program type only after it
  has prepared the goal for `grind`, which unfolds reducible constants and is costly on a large
  goal, so a goal it rejects would pay for the preparation first. If core renames either
  function, or `vcgen` starts to accept goals that this check rejects, update `vcgenApplies`; the
  gate section of `VCVioTest/ProgramLogic/VCGenCoreDelegation.lean` pins both sides. A predicate
  from core that answers whether `vcgen` applies would remove the copy.
- **`registerSimpleScopedEnvExtension` purity**. `addEntry` is pure today
  and the registry relies on that; if it changes, the attribute
  handler already computes its patterns inside `MetaM` before calling
  `.add`, so the fix is to thread the `MetaM` result differently, not to
  restructure the registry.

The compensating design choices are: keep `Sym`-aware logic contained to the
registry module (`Registry.lean`), prefer the
structural `getMatch` over `isDefEq`, and keep an explicit `TacticM`
fallback path (`rw` / `simp only`) so failures in any single `Sym` lookup
stage degrade gracefully.

### Core WP and the symbolic rewriter boundary

Lean v4.37 provides lattice-generic `Std.WP.WPMonad`, `Triple`, transformer
instances, and `vcgen`. The unary carriers in `Unary/WP/` consume these directly:

- `open scoped OracleComp.Lower` selects expectation in `ℝ≥0∞` for `OracleComp spec`
  under `[OracleSpec.AnswerMeasure spec]`.
- `open scoped ExpectationWP.Lower` selects expectation in `ℝ≥0∞`
  for any lawful monad with `LawfulEvalDistSemantics`. It also selects this carrier over
  core `Prop` interpretations for monads such as `Option`. Its module is
  `VCVio.ProgramLogic.Unary.WP.Measure`.
- `open scoped OracleComp.Necessary` selects the necessary reading: a postcondition at every
  possible output.
- `open scoped OracleComp.Probabilistic` selects the restricted algebra on `Set.Iic 1`.

Use `open scoped Std.WP` for core triple notation. Carrier choice is local;
importing the library does not install a global unary WP interpretation. Quantitative
expectation does not provide a general structural reachability certificate. The
probability-one coherence theorems state their additional uniformity assumptions.

The coupling interface `VCVio.ProgramLogic.RelWP` is local to VCVio and shares core's
assertion lattices. Instances provide `trans`, `trans_monotone`, `trans_pure` and
`trans_bind_le`. The last law allows sequential composition to give a lower bound on the
optimal coupling. Its three carriers in `Relational/WP/` also use explicit scopes
(`OracleComp.Rel.Quantitative`, `.Qualitative`, `.Probabilistic`). The qualitative reading
and the product coupling built by `relTriple_prod_of_wp` require countable oracle answer
types on each side. The output types can be arbitrary.

When migrating a `RelWP` instance declaration or record update, change the field labels
`rwpTrans` to `trans`, `rwp_trans_monotone` to `trans_monotone`, `rwp_trans_pure` to
`trans_pure`, and `rwp_trans_bind_le` to `trans_bind_le`. References to the old projections
in expressions still elaborate through deprecated aliases.

VCVio's relational tactics consume `@[vcspec]`. Core `vcgen`, `vcstep` and `pvcgen` consume the
core `@[spec]` catalogue. Generic transformer WP comes from
core and PolyFun's WriterT interpretation; VCVio retains its probability rules and
existing transformer equality lemmas. The scoped `WriterT.MonoidWP` interpretation
uses multiplication; `WriterT.AppendWP` handles append-based logs.

The handler catalogue uses core lattice-generic triples under the necessary interpretation
and core `vcgen`.

#### How `pvcgen` divides work with core `vcgen`

Core `Std.WP` is the only unary program logic: VCVio defines readings of `OracleComp` on top of
it and no parallel WP class. `Pr{…}[…]` denotes `prEvent` of the output measure, not a weakest
precondition, and the tactics reach triples from probability goals through the bridge lemmas
`prEvent_eq_wp`, `triple_propInd_self_iff_prEvent_eq_one` and
`triple_propInd_self_iff_le_prEvent`. Generic rules for transformers, lists and loops are core's
or PolyFun's `@[spec]` rules, and VCVio's unary rules for oracle computations are `@[spec]` rules
too; `@[vcspec]` holds only relational rules.

`pvcgen` hands core every goal that core can step, and no other: it reads the program type off
the goal with core's `inferProgType?` before it calls `vcgen`. It keeps only what core cannot do:

- turning probability goals into triples or expectations, since core rejects those goals;
- exact `ℝ≥0∞` expectations: core's lattice splits are a fixed table, so `vcgen` stops at
  `∫⁻`, `∑'`, `+` and `*`, and the `ExactWPMonad` equations and the oracle equations compute
  them;
- the run bridges of `Unary/WP/Run.lean`, and candidate `List.foldlM` invariants;
- the relational logic (`RelTriple`, eRHL, `rvcgen`), which has no counterpart in core.

The oracle equations that `pvcgen` evaluates with hold for every exception postcondition
(`Std.WP.wp oa post epost`), because `simp` turns `Lean.Order.bot : EStack⟨⟩` into `PUnit.unit`,
after which an equation stated through the `wp` abbreviation no longer rewrites. `vcstep` is one
step of core `vcgen`; it keeps only the lowering of probability goals to triples and the
probability-equality planner.

#### Core `vcgen` rules for oracle computations

`Unary/WP/NecessarySpecs.lean` and `Unary/WP/LowerSpecs.lean` register `@[spec]` rules for the
primitives of `OracleComp` (queries, `$ᵗ β`, `$[0..n]` through the `ProbComp.uniformFin`
unfolding, `replicate`, `liftComp`), so core `vcgen` steps through oracle programs in both
readings; `VCVioTest/ProgramLogic/CoreVCGen.lean` exercises them.

- Under `OracleComp.Necessary`, a draw may return any value and `vcgen` descends through every
  draw.
- Under `OracleComp.Lower`, the registered rules are exact: a query integrates the postcondition
  against its answer measure and `$ᵗ β` averages it (`OracleComp.Lower.wp_uniformSample_eq_tsum`).
  Fractional events keep their value, but `vcgen` does not descend under the integral or sum, so
  a draw followed by more program leaves `r ≤ ∫⁻ u, wp (rest u) post ∂μ`; the `wp` equations
  of `Unary/HoareTriple.lean` compute the inner expectations.
- `open scoped OracleComp.Lower.Pointwise` registers the pointwise rules above the exact ones:
  a bound at every answer, as core's indexed infimum, which `vcgen` splits per answer. They serve
  for bounds that hold on every path, such as events of probability one.
- Pass `Spec.ofSupport` explicitly for an opaque sub-program in either reading; on a support goal,
  `pvcgen` supplies it under the necessary reading. The condition
  introduces the output and its support hypothesis. The pointwise replication rule also supplies
  the length of the returned list and the support of each entry.

The v4.35 port adopts the public `Std.WP` namespace and exception stacks (`EStack⟨⟩`,
`EStack⟨ε → L⟩`). An optional failure postcondition is a function from `Unit`; core's
`Lean.Order.pushOption` and `pushExcept` combine success and failure assertions. Direct
`WP` instances for concrete monads take precedence over a `WPMonad`-derived instance, so the
measure scopes install direct interpretations too. PolyFun's `ExactWPMonad` strengthens core's
one-sided laws to equalities; the ordered-algebra adapter constructs this evidence.

The package acknowledges core `vcgen`'s experimental status with `experimental.vcgen`.
See the [namespace change](https://github.com/leanprover/lean4/pull/14783),
[exception-stack change](https://github.com/leanprover/lean4/pull/14836), and
[mvcgen deprecation](https://github.com/leanprover/lean4/pull/14874).
