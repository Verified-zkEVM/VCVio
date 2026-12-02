/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
public import VCVio.OracleComp.SimSemantics.StateT.Basic

/-!
# A lazy random oracle under a stateful handler

Let `impl` be a stateful handler whose steps may query uniform sampling and a random oracle
`OracleSpec.ofFn R` on a finite input type `D`. Running a program `oa` through `impl`, then a
continuation `post` on the result and the final state, all in the random oracle model from the
empty cache, has the output distribution of the following experiment: sample a full table
`g : (d : D) → R d` uniformly, answer every random-oracle query of `impl` and of `post` from `g`,
and sample the uniform queries as they come.

The handler with the table substituted is `fixed.mapStateTBase impl`, where
`fixed := unifFwdAnswerImpl (QueryImpl.ofFn g)` answers random-oracle queries from `g`. It is a
handler in `StateT σ ProbComp`, so lemmas about handlers over `ProbComp` apply to it for each
fixed table, and the bounds they give can then be averaged over `g`.

## Main statements

* `OracleComp.evalDist_simulateQ_romImpl_run'_stateful_eq_table`: the random oracle model run of a
  stateful handler followed by a continuation has the output distribution of the average, over a
  uniform table, of the runs with that table substituted.
-/

public section

open OracleComp OracleSpec MeasureTheory

namespace OracleComp

variable {D ι : Type} [DecidableEq D] [Finite D] {R : D → Type}
  [∀ d, SampleableType (R d)] [SampleableType ((d : D) → R d)]
  {spec : OracleSpec ι} {σ α β : Type} [MeasurableSpace β]

/-- Running `oa` through a stateful handler `impl` from `s` and then `post`, in the random oracle
model for `ofFn R` from the empty cache, has the output distribution of sampling a uniform table
`g` and running the same program with every random-oracle query answered from `g`. -/
theorem evalDist_simulateQ_romImpl_run'_stateful_eq_table
    (impl : QueryImpl spec (StateT σ (OracleComp (unifSpec + ofFn R))))
    (post : α × σ → OracleComp (unifSpec + ofFn R) β)
    (oa : OracleComp spec α) (s : σ) :
    𝒟[(simulateQ (ofFn R).romImpl ((simulateQ impl oa).run s >>= post)).run' ∅] =
    𝒟[$ᵗ ((d : D) → R d) >>= fun g =>
      let fixed := unifFwdAnswerImpl (QueryImpl.ofFn g)
      (simulateQ (fixed.mapStateTBase impl) oa).run s >>= fun x => simulateQ fixed (post x)] := by
  rw [evalDist_simulateQ_romImpl_run'_eq_completeTable]
  simp only [completeTable_empty, simulateQ_bind, QueryImpl.simulateQ_mapStateTBase_run]

end OracleComp
