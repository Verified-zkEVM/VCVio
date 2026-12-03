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
`OracleSpec.ofFn R` on a finite input type `D`. Run a program `oa` through `impl`, then a
continuation `post` on the result and the final state, all in the random oracle model from a cache
`c`. This run has the output distribution of the following experiment. Sample a full table
`g : (d : D) → R d` uniformly. Answer every random-oracle query of `impl` and of `post` from
`OracleComp.completeTable c g`, which keeps the cached answers of `c` and uses `g` elsewhere.
Sample the uniform queries as they come. From the empty cache the table is `g` itself.

The handler with the table substituted is `fixed.mapStateTBase impl`, where `fixed` is
`OracleComp.unifFwdAnswerImpl` of the table. It is a handler in `StateT σ ProbComp`. Lemmas about
handlers over `ProbComp` therefore apply to it for each fixed table, and their bounds average over
`g`.

## Main statements

* `OracleComp.evalDist_simulateQ_romImpl_run'_stateful_eq_completeTable`: the random oracle model
  run of a stateful handler followed by a continuation, from a cache `c`, has the output
  distribution of the average, over a uniform table, of the runs with the table completed by `c`
  substituted.
* `OracleComp.evalDist_simulateQ_romImpl_run'_stateful_eq_table`: the same from the empty cache.
-/

public section

open OracleComp OracleSpec MeasureTheory

namespace OracleComp

variable {D ι : Type} [DecidableEq D] [Finite D] {R : D → Type}
  [∀ d, SampleableType (R d)] [SampleableType ((d : D) → R d)]
  {spec : OracleSpec ι} {σ α β : Type} [MeasurableSpace β]

/-- Run `oa` through a stateful handler `impl` from `s` and then `post`, in the random oracle
model for `ofFn R` from the cache `c`. This has the output distribution of sampling a uniform table
`g` and running the same program with every random-oracle query answered from
`completeTable c g`. -/
theorem evalDist_simulateQ_romImpl_run'_stateful_eq_completeTable
    (impl : QueryImpl spec (StateT σ (OracleComp (unifSpec + ofFn R))))
    (post : α × σ → OracleComp (unifSpec + ofFn R) β)
    (oa : OracleComp spec α) (s : σ) (c : (ofFn R).QueryCache) :
    𝒟[(simulateQ (ofFn R).romImpl ((simulateQ impl oa).run s >>= post)).run' c] =
    𝒟[$ᵗ ((d : D) → R d) >>= fun g =>
      let fixed := unifFwdAnswerImpl (QueryImpl.ofFn (completeTable c g))
      (simulateQ (fixed.mapStateTBase impl) oa).run s >>= fun x => simulateQ fixed (post x)] := by
  rw [evalDist_simulateQ_romImpl_run'_eq_completeTable]
  simp only [simulateQ_bind, QueryImpl.simulateQ_mapStateTBase_run]

/-- Run `oa` through a stateful handler `impl` from `s` and then `post`, in the random oracle
model for `ofFn R` from the empty cache. This has the output distribution of sampling a uniform
table `g` and running the same program with every random-oracle query answered from `g`. -/
theorem evalDist_simulateQ_romImpl_run'_stateful_eq_table
    (impl : QueryImpl spec (StateT σ (OracleComp (unifSpec + ofFn R))))
    (post : α × σ → OracleComp (unifSpec + ofFn R) β)
    (oa : OracleComp spec α) (s : σ) :
    𝒟[(simulateQ (ofFn R).romImpl ((simulateQ impl oa).run s >>= post)).run' ∅] =
    𝒟[$ᵗ ((d : D) → R d) >>= fun g =>
      let fixed := unifFwdAnswerImpl (QueryImpl.ofFn g)
      (simulateQ (fixed.mapStateTBase impl) oa).run s >>= fun x => simulateQ fixed (post x)] := by
  simpa only [completeTable_empty] using
    evalDist_simulateQ_romImpl_run'_stateful_eq_completeTable impl post oa s ∅

end OracleComp
