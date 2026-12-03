# Converting Downstream Code to Measure-Based Probability

VCVio's probability semantics are Mathlib measures: `𝒟[mx]` is the output measure of a
computation and `Pr{let x ← mx}[p x]` is the mass of an event. Earlier versions also had a discrete
surface — `SPMF`, `evalSPMF`/`𝒮[…]`, `probOutput`/`probEvent`/`probFailure` with the `Pr[…]`
notation, and the classes that interpret them — which has been removed. This guide converts code
written against it. Most of the conversion is mechanical: find the removed form in the tables
below, write its replacement, and use the symptom table for what remains.

For proof strategies (bind congruence, common-prefix bounds, coupling, total variation) see the
*Standard proof conversion* table in `docs/design/measure-conversion-roadmap.md`. The design
record is `docs/reading/denotational-probability-semantics.md`.

## Quick path

1. Repin VCVio.
2. Run the codemod over your sources, from the VCVio checkout Lake placed in your project:
   `uv run --no-project --python 3.12 python .lake/packages/VCVio/scripts/migrate-native-probability.py <source directories>`
   (`--dry-run` prints the diff instead of writing). It rewrites what the tables below convert
   mechanically: legacy events and bare draws in `Pr{…}`, `GameEquiv` and `≡ₚ`, oracle
   answer-type binders, the spec classes, renamed declarations, imports of removed modules, and
   `open`s of removed namespaces.
   Every site it leaves is reported as `path:line:` with the entry of this guide that converts
   it; for the most used discrete lemmas the report names the replacement.
3. Build. Work through the reported sites and the remaining errors with the *Symptoms* table.
4. Check that definitions fix their σ-algebras (see *Semantic contract*).

In the unversioned invocation the codemod leaves statistical-distance names for manual review. For recognized qualified
spellings, including `Measure` and `Kernel` forms, it suggests the corresponding VCVio
declaration. Check which declaration the proof uses, especially for unqualified names, dot
notation, and references inside string interpolations. VCVio’s `Measure.statEDist` takes the supremum over measurable events. Mathlib’s
`MeasureTheory.etvDist` measures total variation.

The codemod is textual: it never needs a build and is idempotent, so it can be rerun after a
further repin. It does not convert proofs; a proof that computed with `probOutput` sums, `SPMF`
equalities or `tvDist` follows the *Standard proof conversion* table of the roadmap.

Maintainers converting an open pull request: `scripts/migration-dry-run.sh --worktree DIR --out OUT
PR...` merges each pull request onto the current commit in a built worktree, runs the codemod over
its Lean files and builds their modules; `uv run --no-project --python 3.12 python scripts/classify-migration-errors.py OUT` sorts the
remaining build errors by kind, file scope and whether the codemod knows the name.

## Tagged upgrades

Use a VCVio tooling checkout containing both release entries. From the dependent's root, run
the following after updating its Lean, VCVio and direct toolchain-dependent pins.

```sh
python3 "$VCVIO_TOOLS/scripts/migrate-native-probability.py" \
  --from-tag v4.35.0 --to-tag v4.36.0 --dry-run SecureMessaging ToVCVio
```

Remove `--dry-run` to apply the diff. The interval starts after the old tag and includes the
destination. Entries cover known import moves, report retired modules with no mechanical
replacement, and apply notation and declaration changes at the release that introduced them.
For v4.36.0 the qualified finite-sum lemma for VCVio's statistical distance has a known
replacement. Review projected distance names and uses of `vcgen` in their proof context.
When adding a tag, append its import map to `scripts/toolchain-imports.json` and test the
boundary with the previous tag.

### On-demand downstream build

At a toolchain bump, use an isolated checkout of a real dependent. Build a proof module at its
original lockfile, repin, refresh the lockfile, preview and apply the migration, and preview
again. Build the same module and then the dependent’s normal library targets. Record the
two VCVio commits, the dependent commit, the targets, and the first remaining errors in the
bump PR. For the v4.35.0 → v4.36.0 trial the dependent is secure-messaging at `ce61ea08`. Its
Verso Blueprint dependency also needs the matching toolchain revision.
[Downstream source](https://github.com/Beneficial-AI-Foundation/secure-messaging/tree/ce61ea080e331ac4712d645e331b491e6bed828c)

```sh
lake build ToVCVio.EvalDist.Monad.Basic
lake build SecureMessaging ToVCVio
```

The proof target built on both pins. The tag-scoped run repaired the finite-sum lemma in
[ToVCVio.EvalDist.UniformInjection](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/ce61ea080e331ac4712d645e331b491e6bed828c/ToVCVio/EvalDist/UniformInjection.lean) and reported eight distance expressions for review.
A second preview produced an empty diff. After the rewrite, the package build still needed
measure-distance edits in [SecureMessaging.RKEM.Defs](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/ce61ea080e331ac4712d645e331b491e6bed828c/SecureMessaging/RKEM/Defs.lean) and [ToVCVio.EvalDist.TVDist](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/ce61ea080e331ac4712d645e331b491e6bed828c/ToVCVio/EvalDist/TVDist.lean), and
a Lean port of the finite-index arithmetic in [ToVCVio.LatticeCrypto.FrodoKEM.Bits](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/ce61ea080e331ac4712d645e331b491e6bed828c/ToVCVio/LatticeCrypto/FrodoKEM/Bits.lean).

## Notation and definitions

| Removed | Replacement |
|---|---|
| `Pr[p \| mx]`, `probEvent mx p` | `Pr{let x ← mx}[p x]` |
| `Pr[= x \| mx]`, `probOutput mx x` | `Pr{let y ← mx}[y = x]`; or `𝒟[mx] {x}` when the output has measurable singletons |
| `Pr[⊥ \| mx]`, `probFailure mx` | `prFail mx` (`1 - Pr{let _ ← mx}[True]`); identically `0` for `OracleComp` |
| `Pr{mx}[= a]` (earlier measure API) | `Pr{let x ← mx}[x = a]` |
| `Pr{x ← mx}[p x]` (a bare draw) | `Pr{let x ← mx}[p x]`: the braces hold an ordinary `do` sequence |
| `evalSPMF mx`, `𝒮[mx]`, `SPMF α` | `𝒟[mx] : Measure α`; `evalDistWithFailure mx : Measure (Option α)` records the failure mass at `none` |
| `tvDist mx my` | `measureTVDist mx my` (real) or `measureETVDist mx my` (`ℝ≥0∞`); `Measure.statDist` and `Measure.statEDist` on measures |
| `Measure.tvDist_triangle`, `Measure.etvDist_bind_bind_le_lintegral` | `Measure.statDist_triangle`, `Measure.statEDist_bind_bind_le_lintegral` |
| `expectedValue mx f` | `∫⁻ x, f x ∂𝒟[mx]` |
| `NeverFail mx` | nothing on `OracleComp`; `IsProbabilityMeasure 𝒟[mx]` for failing monads |
| `RelTriple'` | `RelTriple` |
| `GameEquiv g₁ g₂`, `g₁ ≡ₚ g₂`, `letI : MeasurableSpace α := ⊤; 𝒟[g₁] = 𝒟[g₂]` | `g₁ =ᵈ g₂` (`EvalDistEq`); `EvalDistEq.of_evalDist_eq` and `evalDistEq_iff_evalDist_eq` relate it to output measures |

## Classes and binders

| Removed | Replacement |
|---|---|
| `[IsProbabilitySpec spec]` | `[OracleSpec.AnswerMeasure spec]` |
| `[IsUniformSpec spec]` | `[OracleSpec.UniformAnswerMeasure spec]`, plus `[Fintype (spec.Range t)]` where a cardinality appears |
| `[∀ t, MeasurableSpace (spec.Range t)]`, `[∀ t, DiscreteMeasurableSpace (spec.Range t)]` | delete them: answer measures live on the discrete σ-algebra |
| `OracleSpec.addRangeMeasurableSpace`, `OracleSpec.addRangeDiscreteMeasurableSpace` | delete them; no replacement is needed |
| `IsUniformSpec.ofFintypeInhabited spec` | `UniformAnswerMeasure.ofFiniteNonempty spec`, as a local instance; it needs only `Finite` and `Nonempty` answers |
| `PFunctor.IsProbabilitySpec`, `PFunctor.IsUniformSpec` | `PFunctor.AnswerMeasure`, `PFunctor.AnswerMeasure.uniformOfFiniteNonempty` |
| `EvalDistCompatible`, `DiscreteEvalDistCompatible` | no class: from possible outputs to the measure, `evalDist.ae_of_forall_mem_support`; in a general monad the converse (`support` of a lift inside the source's `support`, a positive mass from a possible output) is a hypothesis of the statement that needs it, which holds by `rfl` or by the oracle lemmas at `ProbComp` and `OracleComp spec` |
| `[MonadLiftT m SPMF] [LawfulMonadLiftT m SPMF]` | `[EvalDistSemantics m]` on definitions, adding `[LawfulEvalDistSemantics m]` on the lemmas that decompose a run (the environment linter rejects an unused one on a definition) |
| `[MonadLiftT m SetM] [LawfulMonadLiftT m SetM]` for `support` | `[MonadAttach m]`, with `[LawfulMonadAttach m]` for proofs that eliminate a membership (`LawfulMonadAttach.canReturn_bind_imp'`, `eq_of_canReturn_pure`) and `[ExactMonadAttach m]` for the converse |
| `open scoped ProbComp.DiscreteCompatibility` | delete it |

`unifSpec` and `coinSpec` carry global uniform measure instances. For a concrete specification
whose answer types are abstract, such as `unifSpec + (Unit →ₒ Chal)` with `[Fintype Chal]
[Inhabited Chal]`, declare
`local instance : UniformAnswerMeasure (Unit →ₒ Chal) := .ofFiniteNonempty _` on the component
once per file. The sum then gets its instance from `UniformAnswerMeasure.add`. Do not declare an
instance on the sum itself, since it would compete with that one.

## Query and handler laws

| Removed | Replacement |
|---|---|
| `evalDist_liftM_query : 𝒟[liftM (query t)] = toMeasure t` | `evalDist_liftM_query` gives `(toMeasure t).trim le_top` in any measurable structure on the answer; `MeasureTheory.trim_eq_self` removes the trim under `⊤` (including `Bool`, `Fin n`) |
| `simp [evalDist_liftM_query, toMeasure_singleton]` for `𝒟[liftM (query t)] {u}` | `simp` with the simp lemmas `evalDist_liftM_query_apply` and `UniformAnswerMeasure.toMeasure_singleton` |
| `evalDist_liftM_query_eq_uniformOn_top` | `evalDist_liftM_query_uniform`, in any measurable structure; `evalDist_liftM_unifSpec_query` and `evalDist_liftM_coinSpec_query` for the built-in specifications |
| `evalDist_simulateQ_run_congr_of_forall` | `evalDist_simulateQ_run_congr` with `=ᵈ` step facts; `evalDistEq_simulateQ_run` for the equality in distribution itself |
| `evalDist_liftComp_of_evalDist`, `wp_liftComp_of_evalDist` | `evalDist_liftComp_of_evalDistEq`, `wp_liftComp_of_evalDistEq` |
| per-query hypotheses `𝒟[impl t] = 𝒟[liftM (query t)]` or `𝒟[(h q).run s] = 𝒟[(h' q).run s]` (`evalDist_simulateQ_congr`, `wp_simulateQ_eq`, `wp_simulateQ_run'_eq`, `evalDist_simulateQ_run'_eq_of_forall`, `MeasureDistEquiv.of_step`, `of_step_bij`, `parSum_congr`) | the same statements with `=ᵈ`, which need no measurable space on answers or states |

To reuse an existing per-query measure equality `h` proved for an arbitrary measurable structure,
supply `fun q s => by let : MeasurableSpace (spec.Range q × σ) := ⊤; exact
EvalDistEq.of_evalDist_eq (h q s)`. Restating the step lemma with `=ᵈ` is better: its
statement then needs no measurable space at all.

## Lemma names

Replacement lemmas keep the removed name with the probability head replaced:

| Removed name part | Replacement name part | Example |
|---|---|---|
| `probEvent_` | `prEvent_` | `le_probEvent_isSome_contextFork` → `le_prEvent_isSome_contextFork` |
| `probOutput_` | `prEvent_` or `evalDist_` | `IND_CPA_Game_probOutput_eq_branch` → `IND_CPA_Game_evalDist_eq_branch` |
| `evalSPMF_` | `evalDist_` | `evalSPMF_simulateQ_run_congr` → `evalDist_simulateQ_run_congr` |
| `tvDist_` | `measureETVDist_` (`ℝ≥0∞`) or `measureTVDist_` (real) | `tvDist_simulateQ_le_probEvent_bad` → `measureETVDist_simulateQ_run'_le_prEvent_bad` |

Other renames: `AdvBound.of_tvDist` → `AdvBound.of_measureETVDist` (and `AdvBound` takes an
`ℝ≥0∞` bound); root `evalDist_uniformSample` → `SampleableType.evalDist_uniformSample`;
`relTriple_eqRel_of_evalSPMF_eq` → `relTriple_eqRel_of_evalDistEq`;
`evalSPMF_eq_of_relTriple_eqRel` → `evalDistEq_of_relTriple_eqRel`; in the identical-until-bad
family `_plus_probEvent_bad` → `_add_prEvent_bad` (for example
`advantage_le_expectedQuerySlack_add_prEvent_bad_of_inv_preserved`) and `tvDist_simulateQ_…` →
the `measureETVDist_simulateQ_run…` lemmas in `Relational/SimulateQ/UntilBad.lean`.

The bridges between the two representations have no replacement; state the measure fact
directly:
- `evalDist_apply_singleton` → `prEvent_eq_evalDist_singleton` (read backwards);
- `evalDist_apply_setOf` → `prEvent_eq_evalDist_of_discrete`;
- `evalDist_apply_univ` → `prFail_eq_one_sub_evalDist_univ` or
  `prEvent_true_eq_evalDist_apply_univ`, or `OptionT.evalDist_apply_univ`;
- `probOutput_bind_eq_tsum`, `probEvent_bind_eq_tsum` → `prEvent_bind_eq_lintegral` (with
  `_of_discrete` for a discrete draw), then `lintegral_fintype` for a finite sum;
- `wpProp_iff_probEvent_eq_one`, from the retired `Std.Do` bridge →
  `OracleComp.Necessary.wp_iff_forall_support` with `OracleComp.prEvent_eq_one_iff`.

Statements of equality in distribution now use `=ᵈ`:
- `prEvent_congr_of_evalDist_eq mx my h p` → `(EvalDistEq.of_evalDist_eq h).prEvent_eq p`;
- `evalDist_bind_congr_of_evalDist_eq mx my h f` → `((EvalDistEq.of_evalDist_eq h).bind_left f).evalDist_eq`;
- `evalDist_map_congr_of_evalDist_eq mx my h f` → `((EvalDistEq.of_evalDist_eq h).map f).evalDist_eq`;
- lemmas named `…_of_evalDist_eq` whose hypothesis was a discrete measure equality become
  `…_of_evalDistEq`, e.g. `relTriple_of_evalDistEq_left`, `support_eq_of_evalDistEq`,
  `measureETVDist_simulateQ_run'_le_prEvent_bad_of_evalDistEq`;
- lemmas whose conclusion was one become `evalDistEq_…`, e.g. `evalDistEq_generateSeed_of_countEq`,
  `evalDistEq_of_forall_prEvent_eq_output`, `SampleableType.evalDistEq_uniformSample_vector_succ`;
- `AdvBound.of_gameEquiv` → `AdvBound.of_evalDistEq`.

Expectation laws have `wp` and `∫⁻` forms: `expectedValue_bind` → `wp_bind` or
`lintegral_evalDist_bind`; `expectedValue_map` → `wp_map` or `lintegral_evalDist_map_of_discrete`;
`expectedValue_mono_of_support` → `wp_mono_of_support`; `expectedValue_ne_top_of_finite` →
`wp_ne_top_of_finite`; `expectedValue_finsetSum` → `wp_finsetSum`; `expectedValue_iSup` →
`lintegral_iSup`; the `WithoutReplacement` length equations → `lintegral_evalDist_length_…`.

Proofs that compute with sums of point masses convert to `VCVio.OracleComp.EvalDist.Sum`. For
oracle computations with finite answer types, `lintegral_evalDist_eq_tsum` identifies
`∫⁻ x, f x ∂𝒟[oa]` with `∑' x, Pr{let y ← oa}[y = x] * f x`, with no countability assumption on
the output type. The sum forms follow from it:
- `probOutput_bind_eq_tsum` → `OracleComp.prEvent_bind_eq_tsum`;
- `tsum_probOutput_eq_one` → `tsum_prEvent_eq_one`, and `tsum_prEvent_le_one`;
- bind, `pure` and map sums → `tsum_prEvent_bind_mul`, `tsum_prEvent_pure_mul`,
  `tsum_prEvent_map_mul`;
- `tsum_prEvent_mul_of_const_on_support` and `tsum_prEvent_mul_le_add_of_le`;
- `tvDist_bind_left_le` → `measureETVDist_bind_left_le_tsum`, where `measureETVDist` takes the
  place of `ENNReal.ofReal (tvDist …)`, or `measureTVDist_bind_left_le_tsum` for a real bound.

`prEvent_le_one`, `prEvent_ne_top`, `prEvent_eq_zero_of_not_mem_support` and the oracle-computation
sums `tsum_prEvent_le_one` and `tsum_prEvent_eq_one` take the computation explicitly where the
removed lemmas left it implicit; the codemod writes `(prEvent_le_one _)`, and a never-fail argument
of the removed form is dropped. A real-valued distance inside a definition needs its discrete
structure in the body (`letI : MeasurableSpace X := ⊤; measureTVDist …`), and so does every term
that inhabits it.

Real-valued total variation keeps the real arithmetic of a proof: `tvDist_bind_right_le` →
`measureTVDist_bind_right_le` (`measureETVDist_bind_right_le` in `ℝ≥0∞`; `measureTVDist_bind_le`
for a measurable continuation in any monad), `tvDist_map_le` → `measureTVDist_map_le`,
`tvDist_nonneg`/`tvDist_triangle`/`tvDist_le_one` → `measureTVDist_nonneg`/`measureTVDist_triangle`/
`measureTVDist_le_one`, `abs_probOutput_toReal_sub_le_tvDist` →
`abs_prEvent_toReal_sub_le_measureTVDist`, and `measureTVDist_eq_toReal_measureETVDist` moves
between the two forms. After a common prefix, a uniform bound on the continuations gives
`measureTVDist_bind_left_le_of_forall_le`, and continuations equal in distribution off a bad
prefix event give `measureTVDist_bind_left_le_prEvent_of_evalDistEq` (both with `ℝ≥0∞` forms).
The complement of an event is `prEvent_not_eq_one_sub` on `OracleComp`, and independent draws
commute inside a two-draw event by `prEvent_bind_map_swap`.

## Converted theorem families

These families changed statement shape as well as names. The codemod renames the declarations;
callers restate the hypotheses they supply.

| Family | Removed statement | Current statement |
|---|---|---|
| `SigmaProtocol.HVZK`, `IdenSchemeWithAbort.HVZK` | `ζ_zk : ℝ` with `0 ≤ ζ_zk`, and `tvDist real sim ≤ ζ_zk` | `ζ_zk : ℝ≥0∞`, and `measureETVDist real sim ≤ ζ_zk` on the discrete transcript σ-algebra; the nonnegativity hypothesis goes |
| `PerfectHVZK` | `𝒮[real] = 𝒮[sim]` | `real =ᵈ sim`; `perfectHVZK_iff_hvzk_zero` relates it to `HVZK … 0` |
| `simCommitPredictability` | `Pr[= c₀ \| Prod.fst <$> simT x] ≤ β` | `Pr{let t ← simT x}[t.1 = c₀] ≤ β` |
| Fiat–Shamir CMA-to-NMA loss (`euf_cma_to_nma`, `euf_cma_bound`) | `ENNReal.ofReal (qS * ζ_zk)` | `qS * ζ_zk` |
| Charged steps of the per-query slack bounds (`expectedQuerySlack`, `advantage_le_expectedQuerySlack_add_prEvent_bad` and its variants) | `ENNReal.ofReal (tvDist ((h₀ t).run (s, false)) ((h₁ t).run (s, false))) ≤ ε s` | `letI : MeasurableSpace (E.Range t × σ × Bool) := ⊤; measureETVDist … ≤ ε s` |
| Uncharged steps of the same bounds | `∀ p, (h₀ t).run p = (h₁ t).run p` | `∀ s, (h₀ t).run (s, false) = (h₁ t).run (s, false)`: only good states are compared |
| `expectedQuerySlack` step | `∑'`-weighted continuation | the unary expectation `wp` of the continuation |
| Rényi divergence of programs (`renyiDiv a mx my`, `PMF.renyiDiv`) | on `SPMF` or `PMF` | `InformationTheory.renyiDiv a 𝒟[mx] 𝒟[my]` on the output measures, with `⊤` fixed on the output inside definitions |
| Rényi bounds | `PMF.renyiDiv_prob_bound`, `renyiDiv_le_of_pointwise_le`, `renyiDiv_prod`, `maxDiv`, `etvDist_le_of_maxDiv`, `etvDist_sq_le_of_renyiDiv` | `measure_rpow_div_renyiDiv_le` (an event `s` instead of a predicate), `renyiDiv_le_of_le_smul` (`μ ≤ c • ν`), `renyiDiv_prod` (absolutely continuous factors), `maxDiv`, `statEDist_le_one_sub_inv_maxDiv`, `statEDist_rpow_two_le_one_sub_inv_renyiDiv` |
| Randomized oracles and executable responders (`ProbHandler`, `ProbResponder.IsExecutable.answerSPMF`, `ofSPMF`, `ofStateQueryImpl`) | `SPMF`-valued, with `𝒮` transport from `ProbComp` handlers | `ProbComp`-valued: `answerComp` whose `𝒟` is the kernel, `ofQueryImpl` from `StateT σ ProbComp`; the run bridge is `rfl`, and the executable layer lives in `Type` |
| `discreteGaussianDist σ μ hσ : PMF ℤ` | pointwise mass | `discreteGaussianMeasure σ μ : Measure ℤ`, with `discreteGaussianMeasure_singleton` and `isProbabilityMeasure_discreteGaussianMeasure` |

The Fiat–Shamir extraction bounds `nma_to_hard_relation_bound`, `euf_nma_bound` and
`euf_cma_bound` no longer take the extractor-failure hypothesis `hss_nf`, which holds for every
`OracleComp`; drop that argument at call sites. Their conclusions and `Fork.advantage` are
`Pr{let x ← …}[x = true]` events.

For an aborting identification scheme whose loss is a real-valued formula, keep `ζ_zk : ℝ` and
pass `ENNReal.ofReal ζ_zk` to `HVZK`, as `FiatShamirWithAbort.euf_cma_to_nma` does.

## Modules

| Removed or renamed module | Import instead |
|---|---|
| `ToMathlib.ProbabilityTheory.SPMF`, `ToMathlib.Probability.ProbabilityMassFunction.Measure` | nothing; state facts with Mathlib measures |
| `ToMathlib.Probability.ProbabilityMassFunction.Lemmas` | `Mathlib.Probability.Distributions.Uniform` |
| `VCVio.EvalDist.Defs.Basic` | `VCVio.EvalDist.Defs.Measure`, `VCVio.EvalDist.ProbabilityNotation` |
| `VCVio.EvalDist.Defs.AlternativeMonad`, `VCVio.EvalDist.Defs.NeverFails` | `VCVio.EvalDist.Defs.Support.Failure`, `VCVio.EvalDist.ProbabilityNotation` |
| `VCVio.EvalDist.FailureMeasure` | `VCVio.EvalDist.Defs.Measure` (`OptionT.evalDist_eq_dropNone`), `PolyFun.Control.Monad.Measure.WithFailure` |
| `VCVio.EvalDist.Bool`, `VCVio.EvalDist.BitVec`, `VCVio.EvalDist.Option` | `VCVio.EvalDist.Monad.Map`; event laws live in `PolyFun.Control.Monad.Measure.Event`, and `VCVio.EvalDist.ProbabilityNotation` adds the `Pr{…}[…]` notation |
| `VCVio.EvalDist.Fintype` | `VCVio.EvalDist.Monad.Basic` |
| `VCVio.EvalDist.PFunctor` | `VCVio.EvalDist.PFunctorSupport` |
| `VCVio.EvalDist.PFunctorMeasure` | `PolyFun.PFunctor.Free.Measure.EvalDist`, with `VCVio.EvalDist.Defs.Measure.Core` for `𝒟[…]` |
| `VCVio.OracleComp.EvalDist.UniformCompatibility` | `VCVio.OracleComp.EvalDist.Measure`, `VCVio.OracleComp.EvalDist.AnswerMeasure` |
| `VCVio.OracleComp.Constructions.SampleableType.MeasureCompatibility`, `VCVio.OracleComp.Constructions.SampleableType.NativeMeasure` | `VCVio.OracleComp.Constructions.SampleableType.Measure` |
| `VCVio.Native` | `VCVio.Foundations` |
| `VCVio.OracleComp.SimSemantics.WriterT.Basic` | `VCVio.OracleComp.SimSemantics.WriterT.Core` |
| `VCVio.OracleComp.QueryTracking.LoggingOracle` | `VCVio.OracleComp.QueryTracking.LoggingOracle.Core` |
| `VCVio.OracleComp.QueryTracking.CountingOracle` | `VCVio.OracleComp.QueryTracking.CountingOracle.Core` |
| `VCVio.OracleComp.QueryTracking.Tracing` | `VCVio.OracleComp.QueryTracking.Tracing.Core` |
| `VCVio.OracleComp.SimSemantics.QueryImpl.Constructions` | `VCVio.OracleComp.SimSemantics.QueryImpl.Constructions.Core` |
| `VCVio.OracleComp.SimSemantics.StateT.Basic.Native` | `VCVio.OracleComp.SimSemantics.StateT.Basic` |
| `VCVio.OracleComp.Coercions.Add` | `VCVio.OracleComp.Coercions.Add.Basic` |
| `VCVio.OracleComp.Constructions.Fork` | `VCVio.OracleComp.Constructions.Fork.Basic` |
| `VCVio.CryptoFoundations.ForkMeasure` | `VCVio.CryptoFoundations.ReplayFork`, `VCVio.CryptoFoundations.SeededFork` |
| `VCVio.CryptoFoundations.SymmEncAlg.MeasureCompatibility` | `VCVio.CryptoFoundations.SymmEncAlg` |
| `VCVio.EvalDist.TVDist`, `VCVio.EvalDist.MeasureTVDist` | `VCVio.EvalDist.MeasureTVDist.Basic` (with `.Bind` and `.Event` for composition rules) |
| `VCVio.EvalDist.TVDist.Positivity` | `VCVio.EvalDist.MeasureTVDist.Positivity` (`positivity` on `measureTVDist`) |
| `VCVio.ProgramLogic.Relational.SimulateQ.Epsilon` | `VCVio.ProgramLogic.Relational.SimulateQ.UntilBad` |
| `VCVio.EvalDist.Expectation`, `VCVio.EvalDist.ExpectationMeasure` | `VCVio.ProgramLogic.Unary.HoareTriple` (`wp`) or `PolyFun.Control.Monad.Measure` (`∫⁻` laws) |
| `VCVio.EvalDist.RenyiDivergence`, `ToMathlib.Probability.ProbabilityMassFunction.RenyiDivergence`, `ToMathlib.Probability.Divergence.RenyiDiscrete`, `ToMathlib.Probability.ProbabilityMassFunction.RadonNikodym` | `ToMathlib.Probability.Divergence.Renyi` |
| `ToMathlib.Probability.ProbabilityMassFunction.TotalVariation` | `ToMathlib.MeasureTheory.Measure.TotalVariation`; `ToMathlib.Probability.Divergence.RenyiTotalVariation` for the Rényi comparisons |
| `VCVio.StateSeparating.Advantage` | `VCVio.StateSeparating.Advantage.Measure` |
| `VCVio.EvalDist.Monad.Disagreement` | `VCVio.EvalDist.Monad.Disagreement.Measure` |
| `VCVio.EvalDist.Instances.FinRatPMF`, `ToMathlib.ProbabilityTheory.FinRatPMF.PMF` | `ToMathlib.ProbabilityTheory.FinRatPMF.Measure` |
| `VCVio.EvalDist.Instances.ReaderT` | `VCVio.EvalDist.MeasureSemantics` (`readerTKernel`) |
| `VCVio.EvalDist.Defs.Semantics` | `VCVio.EvalDist.MeasureSemantics` |
| `ToMathlib.ProbabilityTheory.Coupling`, `ToMathlib.ProbabilityTheory.OptimalCoupling` | `ToCslib.MeasureTheory.Measure.Coupling`, `ToMathlib.MeasureTheory.Measure.Coupling.Maximal` |
| `VCVio.ProgramLogic.Relational.Measure.Oracle` | `VCVio.ProgramLogic.Relational.Basic` |
| `VCVio.ProgramLogic.Relational.SimulateQ.Basic` | `VCVio.ProgramLogic.Relational.SimulateQ.Coupling`, `VCVio.ProgramLogic.Relational.SimulateQ.UntilBad` |
| `VCVio.ProgramLogic.Relational.WP.Coherence` | `VCVio.ProgramLogic.Relational.WP.Quantitative` |
| `VCVio.Prelude` | the modules it re-exported, e.g. `VCVio.Prelude.Core` |

### Measure imports on Lean v4.36

The codemod expands each removed import to the direct imports in the table and preserves
public re-exports. Clients that use only the underlying declarations can import their defining
module alone.

| Removed module | Import instead |
|---|---|
| `ToMathlib.MeasureTheory.DiscreteInstances` | `ToCslib.MeasureTheory.MeasurableSpace.Instances` |
| `ToMathlib.MeasureTheory.Function.AEMeasurable` | `ToCslib.MeasureTheory.Function.AEMeasurable` |
| `ToMathlib.MeasureTheory.MeasurableSpace.Except` | `ToCslib.MeasureTheory.MeasurableSpace.Except` |
| `ToMathlib.MeasureTheory.MeasurableSpace.Option` | `ToCslib.MeasureTheory.MeasurableSpace.Option` |
| `ToMathlib.MeasureTheory.Measure.Coupling` | `ToCslib.MeasureTheory.Measure.Coupling` |
| `ToMathlib.MeasureTheory.Measure.Coupling.Bind` | `ToCslib.MeasureTheory.Measure.Coupling.Bind`, `ToCslib.MeasureTheory.Function.AEMeasurable`, `ToMathlib.MeasureTheory.Measure.GiryMonad`, `ToMathlib.MeasureTheory.Measure.Monotone` |
| `ToMathlib.MeasureTheory.Measure.Except` | `ToCslib.MeasureTheory.Measure.Except`, `ToMathlib.MeasureTheory.Measure.GiryMonad` |
| `ToMathlib.MeasureTheory.Measure.Option` | `ToCslib.MeasureTheory.Measure.Option`, `ToMathlib.MeasureTheory.Measure.GiryMonad` |
| `ToMathlib.MeasureTheory.Measure.Prop` | `ToCslib.MeasureTheory.Measure.Prop` |
| `ToMathlib.MeasureTheory.Measure.Subprobability` | `ToCslib.MeasureTheory.Measure.Subprobability` |
| `ToMathlib.Probability.Kernel.Subprobability` | `ToCslib.Probability.Kernel.Subprobability` |
| `ToMathlib.Probability.UniformOn` | `ToCslib.Probability.UniformOn` |
| `VCVio.EvalDist.Defs.Measure.Deterministic` | `PolyFun.Control.Monad.Measure.Deterministic`, `ToMathlib.Control.Except`, `ToMathlib.Control.Option`, `VCVio.EvalDist.ProbabilityNotation` |
| `VCVio.EvalDist.Defs.Measure.ExceptT` | `PolyFun.Control.Monad.Measure.ExceptT`, `ToMathlib.MeasureTheory.Measure.GiryMonad`, `VCVio.EvalDist.Defs.Measure.Core` |
| `VCVio.EvalDist.Defs.Measure.Failure` | `PolyFun.Control.Monad.Measure.Failure`, `VCVio.EvalDist.Defs.Measure.Core` |
| `VCVio.EvalDist.Defs.Measure.OptionT` | `PolyFun.Control.Monad.Measure.OptionT`, `ToMathlib.MeasureTheory.Measure.GiryMonad`, `VCVio.EvalDist.Defs.Measure.Core` |
| `VCVio.EvalDist.Defs.Semantics.Core` | `PolyFun.Control.Monad.Measure.SemanticsVia`, `ToMathlib.MeasureTheory.Measure.GiryMonad`, `VCVio.EvalDist.Defs.Measure.Core` |
| `VCVio.EvalDist.Lossless` | `PolyFun.Control.Monad.Measure.Lossless`, `Mathlib.MeasureTheory.Measure.ProbabilityMeasure`, `VCVio.EvalDist.Defs.Measure.Core` |
| `VCVio.EvalDist.Monad.Failure` | `PolyFun.Control.Monad.Measure.Failure`, `VCVio.EvalDist.ProbabilityNotation` |
| `VCVio.EvalDist.PFunctorKernel` | `PolyFun.PFunctor.Free.Measure.Kernel`, `ToCslib.MeasureTheory.Function.AEMeasurable`, `ToCslib.MeasureTheory.Measure.Coupling.Bind`, `ToMathlib.MeasureTheory.Measure.GiryMonad`, `ToMathlib.MeasureTheory.Measure.Monotone` |
| `VCVio.EvalDist.PFunctorKernelTransport` | `PolyFun.PFunctor.Free.Measure.Kernel.Transport`, `ToCslib.MeasureTheory.Function.AEMeasurable`, `ToCslib.MeasureTheory.Measure.Coupling.Bind`, `ToMathlib.MeasureTheory.Measure.GiryMonad`, `ToMathlib.MeasureTheory.Measure.Monotone` |
| `VCVio.EvalDist.PFunctorMeasure.Core` | `PolyFun.PFunctor.Free.Measure.EvalDist`, `Mathlib.MeasureTheory.Measure.ProbabilityMeasure`, `VCVio.EvalDist.Defs.Measure.Core` |
| `VCVio.EvalDist.PFunctorPath` | `PolyFun.PFunctor.Free.Measure.Path`, `Mathlib.MeasureTheory.Measure.ProbabilityMeasure`, `PolyFun.PFunctor.Free.Measure.EvalDist`, `VCVio.EvalDist.Defs.Measure.Core` |
| `VCVio.EvalDist.WiringKernel` | `PolyFun.PFunctor.Wiring.Measure`, `ToCslib.MeasureTheory.Function.AEMeasurable`, `ToCslib.MeasureTheory.Measure.Coupling.Bind`, `ToMathlib.MeasureTheory.Measure.GiryMonad`, `ToMathlib.MeasureTheory.Measure.Monotone` |
| `VCVio.EvalDist.WithFailure` | `PolyFun.Control.Monad.Measure.WithFailure`, `ToMathlib.MeasureTheory.Measure.GiryMonad`, `VCVio.EvalDist.ProbabilityNotation` |
| `VCVio.ProgramLogic.Relational.Measure` | `PolyFun.Control.Monad.Measure.Relational`, `VCVio.EvalDist.Defs.Measure.Core` |
| `VCVio.ProgramLogic.Relational.Measure.Bind` | `PolyFun.Control.Monad.Measure.Relational.Bind`, `ToMathlib.MeasureTheory.Measure.GiryMonad`, `ToMathlib.MeasureTheory.Measure.Monotone`, `VCVio.EvalDist.Defs.Measure.Core` |
| `VCVio.ProgramLogic.Relational.Measure.Deterministic` | `PolyFun.Control.Monad.Measure.Relational.Deterministic`, `ToMathlib.Control.Except`, `ToMathlib.Control.Option`, `VCVio.EvalDist.ProbabilityNotation` |

The hubs `VCVio.OracleComp.EvalDist`, `VCVio.OracleComp.ProbComp`,
`VCVio.OracleComp.Coercions.SubSpec` and `VCVio.OracleComp.Constructions.SampleableType` remain
and import the measure semantics of their area. `import VCVio.Foundations` is an entry point for
the oracle and probability foundations whose import closure excludes Mathlib's `PMF`.

## Names of the measure API's first release

The first release of the measure API kept qualifiers that set it apart from the discrete layer it
replaced. The codemod maps both spellings to the final names.

| Removed first-release name | Replacement |
|---|---|
| `OracleSpec.IsMeasureSpec`, `PFunctor.IsMeasureSpec` | `OracleSpec.AnswerMeasure`, `PFunctor.AnswerMeasure` |
| `IsUniformMeasureSpec` (+ `.add`, `.ofFiniteNonempty`, `.unifSpec`, `.coinSpec`, `.toMeasure_singleton`) | `UniformAnswerMeasure` |
| `toIsMeasureSpec`, `unitArrowSpecIsUniformMeasureSpec`, `fairCoinMeasureSpec` | `toAnswerMeasure`, `unitArrowSpecUniformAnswerMeasure`, `fairCoinAnswerMeasure` |
| `MeasureDistEquiv`, `MeasureDistEquiv₀` (notation `≡ᵈ`, `≡ᵈ₀` unchanged) | `DistEquiv`, `DistEquiv₀` |
| `MeasureSemanticsVia`, `toMeasureSemanticsVia` | `SemanticsVia`, `toSemanticsVia` |
| `MeasureProgramLogic`, `.toMAlgOrdered`, `.Quantitative` | `ExpectationWP`, `.algebra`, `.Lower` |
| `OracleComp.Qualitative`, `OracleComp.Quantitative` (the unary readings) | `OracleComp.Necessary`, `OracleComp.Lower` |
| `SymmEncAlg.measureComplete`, `measurePerfectSecrecyAt` | `completeWith`, `ciphertextRowsEqualWith` |
| `restrictedSigma_hvzk_measure` | `restrictedSigma_hvzk` |
| `OracleSpec.probHandler`, `simulateQ_probHandler` | `OracleSpec.uniformHandler`, `simulateQ_uniformHandler` |
| modules `VCVio.OracleComp.EvalDist.MeasureSpec`, `VCVio.StateSeparating.MeasureDistEquiv`, `VCVio.ProgramLogic.Unary.WP.Qualitative`, `VCVio.ProgramLogic.Unary.WP.Quantitative` | `VCVio.OracleComp.EvalDist.AnswerMeasure`, `VCVio.StateSeparating.DistEquiv`, `VCVio.ProgramLogic.Unary.WP.Necessary`, `VCVio.ProgramLogic.Unary.WP.Lower` |
| the `usesRetiredProbability` environment linter | `usesPMF` (`ToMathlib/Lint/UsesPMF.lean`) |

## Symptoms

| Symptom | Fix |
|---|---|
| failed to synthesize `OracleSpec.AnswerMeasure spec` | add the binder from *Classes and binders*, or the local instance for a concrete specification |
| failed to synthesize `MeasurableSpace (spec.Range t)` inside a proof | `let : MeasurableSpace (spec.Range t) := ⊤` (use `let`, not `letI`, in a proposition-valued goal); in a statement, state the fact with `=ᵈ` or `Pr{…}[…]`, or take `{_ : MeasurableSpace (spec.Range t)}` |
| `rw`/`simp` does not find a query law such as `evalDist_liftM_query_apply` when the answer type appears reduced (`Bool` rather than `spec.Range t`) | name the specification: `evalDist_liftM_query_apply (spec := S) t hs` |
| two instances for a sum specification disagree (e.g. a local `UniformAnswerMeasure (A + B)`) | declare the local instance on the components and let `AnswerMeasure.add` build the sum |
| failed to synthesize `MeasurableSingletonClass α` for `𝒟[mx] {x}` | state the event as `Pr{let y ← mx}[y = x]` |
| `rw` fails on a `𝒟[…]` term whose measurable-space instance is equal but spelled differently (e.g. Mathlib's `Fin` instance against a local `⊤`) | close with `exact`, `.trans` or `convert`, which unify up to definitional equality |
| a goal shows `(toMeasure t).trim le_top` | `MeasureTheory.trim_eq_self` when the answer's measurable space is `⊤` by definition; otherwise evaluate measurable sets with `evalDist_liftM_query_apply` or `trim_measurableSet_eq` |
| `unexpected …; expected '}['` in a `Pr{…}` whose action continues on the next line | the braces hold a `do` sequence: indent the continuation past its `let`, start the sequence on its own line as in a `do` block, or parenthesize the action |
| two events that should agree differ only in how their binds and maps are arranged | `simp only [prEvent_norm]` brings both into the normal form of `Pr{…}[…]` |
| `simp only [bind_assoc, pure_bind]` no longer normalizes a multi-draw event | an event is a bind followed by a map of the selector: `simp only [prEvent_norm]`; on a single `pure` draw, `simp only [map_pure]` or `prEvent_pure`; `bind_map_left` becomes `Functor.map_map` |
| `prEvent_bind_bind_swap` does not match a two-draw event `Pr{let a ← mx; let b ← my}[p a b]` | `OracleComp.prEvent_bind_map_swap`, its statement in the event normal form |
| a proof turned a measure equation `h : 𝒟[mx] = 𝒟[my]` into an event equation | `(EvalDistEq.of_evalDist_eq h).prEvent_eq p` after `let _ : MeasurableSpace α := ⊤`, or `(evalDistEq_iff_evalDist_eq.mpr h).prEvent_eq p` when `h` is stated under `letI … := ⊤` |
| `prEvent_mono_of_support _ fun …` reports a type mismatch | the computation and both events are explicit: `prEvent_mono_of_support _ _ _ fun …` |
| a helper about `Pr{let x ← A >>= K}[x = true]` no longer matches after `simp only [map_bind]` | the goal became the sequence `Pr{let a ← A; let x ← K a}[x = true]`: state the helper in that form, or fold back with `rw [← map_bind (f := fun x => x = true)]` (an unrestricted `← map_bind` also unfolds `set` variables) |
| `rw [map_eq_bind_pure_comp]` on a `Pr{…}` goal rewrites the event's own map first | rewrite the inner draw with `bind_map_left`, or state the step with `prEvent_map` |
| `rw` with an `=ᵈ` fact fails | `=ᵈ` is not an equation: transport events with `h.prEvent_eq p`, measures with `h.evalDist_eq`, and chain with `.trans`, `EvalDistEq.bind_left`/`bind_right`/`map` |
| `𝒟[(liftM mx : m β)] = 𝒟[mx]` for an arbitrary `β` fails to synthesize `MeasurableSpace β` | state the faithfulness of a lift as `(liftM mx : m β) =ᵈ mx` and read events with `(h _).prEvent_eq` |
| a derivation of a lift's `support` from the equality of its measures no longer typechecks in a general monad | that used the removed compatibility class: take `support (liftM mx : m β) ⊆ support mx` as a hypothesis (it holds by `rfl` at `ProbComp`) |
| `prEvent_pure_prop` fails to synthesize `Decidable` | it needs a decidable proposition; outputs that hold caches or functions need `classical` first |
| `simp` loops on `prEvent_bind_eq_tsum_prEvent` | do not put `map_eq_bind_pure_comp` in the same simp set |
| a lemma that synthesizes a measurable structure on an output (`measureETVDist_map_le`) fails although a `letI : MeasurableSpace X := ⊤` appears in the `have` statement | a `letI` in a statement is inlined: introduce it with `let` in the proof, or pass the type explicitly `(β := X)` |
| the oracle-computation `tsum` lemmas (`tsum_prEvent_eq_one`, `tsum_prEvent_mul_of_const_on_support`) ask for the computation and no never-fail proof | they take the computation explicitly; drop the old `(by simp)` never-fail argument and its second bullet |
| a lemma about `Pr{let y ← mx >>= f}[q y]` no longer matches after `simp` pushed the event into the bind | apply the lemma before `simp`, or state it for `prEvent (mx >>= g)` with `g : α → m Prop` |
| a proof relied on `Pr{…}[…]` unfolding to `𝒟[… >>= fun x => pure …] {True}` | `simp only [prEvent_def, map_eq_bind_pure_comp, Function.comp_def]` recovers that form; better, use the laws keyed on `prEvent` |
| `simp [prEvent_def]` loops | `simp` rewrites `𝒟[mx] {True}` back to `prEvent mx`; use `rw [prEvent_def]` or `simp only` |
| `rw` does not find an event lemma whose selector's type depends on an implicit argument | supply that argument, e.g. the query index: `rw [prEvent_liftM_query_eq_card_div t]` |
| `simp only [f]` leaves a partially applied predicate `f a b` in an event | the event selector is eta-reduced; `unfold f` instead |
| an event selector `p ∘ f` does not match `fun x => p (f x)` | the selector is eta-reduced; `simp only [Function.comp_def]` |
| an event computation that destructures its input (`let (a, b) ← mx` in a `do` block) stays in bind form, so `prEvent_mono` does not apply | `prEvent_bind_mono_of_support _ _ _ fun ⟨a, b⟩ _ => prEvent_pure_mono h`, or `prEvent_bind_congr_of_support` for equalities |
| `prEvent_le_one mx p` no longer applies | it takes the event computation alone: `prEvent_le_one _`, or `prEvent_le_one (p <$> mx)` when `_` leaves `EvalDistSemantics ?m` unsolved; `prEvent_ne_top` for finiteness |
| `simp` leaves `Pr{let a ← mx; let b ← f a}[True]` (or `[False]`) on `OracleComp` | `simp` pushes the constant selector into the binds; `simp [-map_bind]` keeps it outside, where `OracleComp.prEvent_true_eq_one` and `prEvent_false` apply |
| laws about `pure` (`prEvent_pure`, `map_pure`) do not fire on `pure v` written with an `OracleComp` ascription | that `pure` elaborates through `PFunctor.FreeM.instPure` rather than the monad; `erw [prEvent_pure]`, or state the term through the `do` block that produced it |
| measurability hypotheses of the `_ae` and `lintegral` event laws | they take the map form `Measurable fun x => 𝒟[p <$> f x]` |
| an event transported between monads (`ProbComp` and `OracleComp spec`) | take `.prEvent_eq p` of an equality in distribution such as `uniformSampleImpl.evalDistEq_simulateQ` or `OracleComp.evalDistEq_liftComp_uniform` |
| `x ∈ support mx ↔ 0 < mass` needs a uniform specification | use `mem_support_iff_evalDist_singleton_pos_of_fullSupport` with a full-support hypothesis for other answer measures |
| probability one from reachability | `prEvent_eq_one_of_forall_mem_support`; the converse `prEvent_eq_one_iff` needs uniform answers |
| heartbeat timeout on raw `PFunctor.FreeM` terms | normalize with `FreeM.bind_eq_bind`, `FreeM.map_eq_map`, `FreeM.pure_eq_pure`, or state the helper at the `OracleComp` level |
| unknown identifier `SPMF`, `probOutput`, `evalSPMF`, … or unknown `Pr[…]` syntax | run the codemod, then convert with the tables above |
| failed to synthesize `MeasurableSpace α` at `prEvent_true_eq_evalDist_apply_univ` | it takes the output's measurable space as an instance: `let : MeasurableSpace α := ⊤` first, or use `OracleComp.prEvent_true_eq_one` for an oracle computation |
| unknown namespace `OracleComp.EvalDist` in an `open` | delete it from the `open`; the codemod does this |
| failed to synthesize `EvalDistSemantics ProbComp` or `EvalDistSemantics (OracleComp spec)` | import `VCVio.OracleComp.EvalDist.Measure`; removed hubs used to supply it transitively |
| failed to synthesize `EvalDistSemantics (ExceptT ε m)` | the error type needs a measurable space: supply `MeasurableSpace ε` (e.g. `⊤`) or use an error type that has one |
| a measure lemma does not fire on `liftM mx : OptionT m α` | `OptionT.evalDist_liftM` (a `simp` lemma) |

## Semantic contract

- **Fix σ-algebras inside definitions.** A definition stated with `𝒟[…]` depends on the
  measurable space its caller supplies; under `⊥` an equality of measures says nothing. Security
  definitions state equality in distribution with `=ᵈ`, which needs no measurable space, as
  `SymmEncAlg.ciphertextRowsEqualAt` does. A definition about the measures themselves puts
  `letI : MeasurableSpace α := ⊤` inside, as `PerfectlyHiding` and `SymmEncAlg.perfectSecrecyAt`
  do.
- **Events need no measurable space; singletons do.** `Pr{…}[…]` works on any output type,
  while `𝒟[mx] {x}` needs measurable singletons.
- **Support is operational.** `support mx` is the set of structurally reachable outputs. It
  coincides with the positive-mass outputs only when every answer has positive mass, which the
  uniform specifications provide.
- **Discrete answers.** `OracleSpec` answer measures live on the discrete σ-algebra, so
  oracle programs carry no measurable-space hypotheses on answers. Continuous answer measures
  belong at the `PFunctor.FreeM` level, where `PFunctor.AnswerMeasure` takes any measurable
  structure.
