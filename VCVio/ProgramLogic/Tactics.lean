/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public meta import VCVio.ProgramLogic.Tactics.Handler
public meta import VCVio.EvalDist.MeasureTVDist.Positivity
public meta import VCVio.ProgramLogic.Tactics.Unary
public meta import VCVio.ProgramLogic.Tactics.Relational

/-!
# Program-Logic Tactics

Import this file for proofs in VCVio's program logics. It provides the tactics that step through
`OracleComp` computations in unary goals (quantitative triples, `wp` goals and probability
goals), in relational goals (couplings and equalities of distributions), and in goals about
query handlers. It also imports the `positivity` extension for `measureTVDist`.

Core Lean's `vcgen` is a different tactic: the generic verification-condition generator over
`Std.WP`. Each pass of `pvcgen` hands quantitative triples to it before VCVio's own steps.

Tag a theorem with `@[vcspec]` to make it available to the lookup of `vcstep`, `pvcgen`,
`rvcstep` and `rvcgen`. The `?` variants choose their steps with a planner and suggest a script
that replays them.

## Tactics

Unary tactics (`VCVio.ProgramLogic.Tactics.Unary`), on `Triple`, `wp` and probability goals:
* `vcstep`: one step. Variants: `using cut`, `with thm`, `inv I`, and on probability equalities
  `rw`, `rw under n`, `rw normalize`, `rw congr` and `rw congr'`. Most forms accept
  `as ⟨x, hx, …⟩` to name what the step introduces.
* `vcstep?`: one planner-chosen step, with a suggested replay.
* `pvcgen`, `pvcgen using cut`, `pvcgen inv I`: step every goal until no step applies, then
  try to close what remains.
* `pvcgen?`: passes of planner-chosen steps, with a suggested replay script.
* `exp_norm`: normalizes expectation and indicator arithmetic.
* `by_hoare`: rewrites event probabilities as expectations `wp oa (fun x => 𝟙⟦p x⟧)`.

Relational tactics (`VCVio.ProgramLogic.Tactics.Relational`), on `RelTriple`, `RelWP` and
distribution-equality goals:
* `rvcstep`: one step. Variants: `using t`, `with thm`, `left`, `right`, `sym`, `upto R`,
  `trans mid`, `swap left` and `swap right` (optionally with `using R`), and `as ⟨…⟩`.
* `rvcstep?`: one planner-chosen step, with a suggested replay.
* `rvcgen`, `rvcgen using t`, `rvcgen using [t₁, …]`, `rvcgen with thm`: step every goal until
  no step applies, then close the immediate leaves. The list form takes only the listed steps.
* `rvcgen!`: `rvcgen` followed by `rvcfinish`.
* `rvcgen?`: passes of planner-chosen steps, with a suggested replay script.
* `rvcfinish`: tries leaf rules, registered rules and postcondition weakening on every goal.
* `rel_conseq`, `rel_conseq with R`: change the postcondition of a `RelTriple` goal.
* `rel_inline`, `rel_inline foo …`: unfold, simplify with `game_rule`, and try the leaf rules.
* `by_equiv`: turns `g₁ =ᵈ g₂` or `𝒟[g₁] = 𝒟[g₂]` into `⟪g₁ ~ g₂ | EqRel α⟫`.
* `rel_dist`: turns `⟪oa ~ ob | EqRel α⟫` into `oa =ᵈ ob`.
* `game_trans g₂`: splits `g₁ =ᵈ g₃` into `g₁ =ᵈ g₂` and `g₂ =ᵈ g₃`.
* `by_dist`, `by_dist ε`: bounds an advantage through a second game and a total variation bound.
* `by_upto bad`: the identical-until-bad bound for two `simulateQ` runs.

Handler normalization (`VCVio.ProgramLogic.Tactics.Handler`):
* `handler_step`: rewrites with the `handler_nf` and `handler_simp` simp sets.

## Options

`VCVio.ProgramLogic.Tactics.Common.Core` registers these options:
* `vcvio.vcgen.maxPasses`: the pass limit of exhaustive runs (default `64`).
* `vcvio.vcgen.traceSteps`: log the steps that the `?` variants choose.
* `vcvio.vcgen.core`: let `pvcgen` hand quantitative triples to core `vcgen` (default `true`).
* `vcvio.vcgen.time`: report the time each exhaustive run spends in each phase.
* `vcvio.vcgen.traceCachedRules`: log hits and misses in the cache of `@[vcspec]` rules.
-/

public meta section
