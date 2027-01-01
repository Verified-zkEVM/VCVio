/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.ProgramLogic.Relational.SimulateQ.Coupling
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling
public import VCVio.ProgramLogic.Relational.SimulateQ.StateDependent
public import VCVio.ProgramLogic.Relational.SimulateQ.Resource

/-!
# Relational rules for `simulateQ`

This file imports the relational rules that compare two runs of the same computation under two
oracle handlers, the main tool of game-hopping proofs. They cover couplings of two `simulateQ`
runs, also up to a bad event, the identical-until-bad lemma with its ε-perturbed and
state-dependent versions, and bounds on the probability that a bad flag is set at the end of a run.
The results live in the five imported files `SimulateQ/Coupling.lean`, `SimulateQ/UntilBad.lean`,
`SimulateQ/UntilBadCoupling.lean`, `SimulateQ/StateDependent.lean` and `SimulateQ/Resource.lean`.

All declarations below are in the namespace `OracleComp.ProgramLogic.Relational`.

## Main definitions

* `expectedQuerySlack`: the expected sum of the per-query slack `ε s` over the charged queries
  that a run makes, defined by recursion on the computation. The slack may depend on the state.
* `expectedQuerySlackStep`: one query step of `expectedQuerySlack`.
* `avgBadM`: the probability that a run ends with its bad flag set, averaged over starting states
  with a weight function `ν`. `postStepJointM` and `postStepOutM` give the weights after one query.

## Main statements

* `relTriple_simulateQ_run`: if one query to each of two stateful handlers can be coupled with
  equal answers and an invariant `R_state` on the two states, then the two runs of any
  computation can be coupled with equal outputs and `R_state`-related final states.
  `relTriple_simulateQ_run'` keeps only the outputs, and `relTriple_simulateQ_run_mono` allows
  different answers in exchange for a coupling hypothesis on every continuation.
* `relTriple_simulateQ_run_writerT`: the `WriterT` version, for a relation on the written logs
  that holds at `1` and is preserved by multiplication.
* `relTriple_simulateQ_run_until_bad`: if one query to each of two stateful handlers can be
  coupled so that the first state becomes bad, or the answers are equal in related states, and
  the first handler keeps bad states bad, then the two runs of any computation are coupled up to
  the bad event. `measureETVDist_simulateQ_run'_le_prEvent_bad_of_relTriple` bounds the total
  variation of the outputs by the probability that the first run ends in a bad state.
* `measureETVDist_simulateQ_run'_le_prEvent_bad`: identical until bad. If two handlers agree on
  steps between good states and the first keeps bad states bad, the outputs of the two runs are
  within the probability that the first ends in a bad state in total variation. The handlers may
  differ on the step that enters a bad state. The variants `_of_run_eq` and `_of_evalDistEq`
  assume the handlers agree from good states as computations or in distribution.
* `measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad`: the ε-perturbed version,
  where the handlers may differ by `ε` in total variation on each charged query.
* `measureETVDist_simulateQ_run'_le_expectedQuerySlack_add_prEvent_bad`: the state-dependent
  version, where the per-query difference is `ε s` and the bound is `expectedQuerySlack`.
* `prEvent_bad_simulateQ_run_le_expectedQuerySlack`: for a single handler, the probability that
  the bad flag is set at the end is at most an `expectedQuerySlack` whose per-query slack is
  `R s * ε`.
-/
