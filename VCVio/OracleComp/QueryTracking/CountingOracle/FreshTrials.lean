/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.OracleComp.QueryTracking.CountingOracle.ObserveTrials
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Counting fresh accepted answers of a random oracle

This file counts trials on the lazily sampled random oracle `(A →ₒ Y).randomOracle`, which
answers a cache miss with a uniform sample from `Y` and caches it. A query at `a` is a *trial*
when `a` is not in the cache, `eligible a cache` holds for the cache before the query, and fewer
than `q` trials have been counted. The trial succeeds when the fresh answer lies in the finite set
`accepted`. A repeated query returns the cached answer and changes neither count.

`randomOracle.FreshTrials.observe` adds the trial and success counts to the random oracle's
state. If a uniform sample from `Y` lies in `accepted` with probability `p`, it satisfies
`OracleComp.BernoulliMoment.CountsTrials` with rate `p` and cap `q`. The moment identities then
apply: for example, `OracleComp.BernoulliMoment.expected_successes` says that the expected number
of fresh accepted answers is `p` times the expected number of trials.

## Main definitions

* `randomOracle.FreshTrials.State A Y`: the cache, the trial count and the success count.
* `randomOracle.FreshTrials.observe q accepted eligible`: the random oracle with the two counts
  added to its state.

## Main statements

* `randomOracle.FreshTrials.forget`: dropping the counts gives the run of the random oracle,
  including its final cache.
* `randomOracle.FreshTrials.countsTrials`: `observe` counts trials with rate `p` and cap `q`.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace randomOracle.FreshTrials

variable {A Y : Type} [DecidableEq A] [DecidableEq Y] [SampleableType Y]

/-- The state of `randomOracle.FreshTrials.observe`: the random-oracle cache, the number of trials
counted, and the number of successes among them. -/
abbrev State (A Y : Type) := (A →ₒ Y).QueryCache × ℕ × ℕ

/-- `observe q accepted eligible` is `OracleComp.BernoulliMoment.observe` applied to
`(A →ₒ Y).randomOracle`. It answers each query like the random oracle. A query at `a` from cache
`c` is a trial when `c a = none`, `eligible a c` holds, and fewer than `q` trials have been
counted. The trial succeeds when the fresh answer lies in `accepted`. -/
@[expose] def observe (q : ℕ) (accepted : Finset Y) (eligible : A → (A →ₒ Y).QueryCache → Bool) :
    QueryImpl (A →ₒ Y) (StateT (State A Y) ProbComp) :=
  BernoulliMoment.observe (A →ₒ Y).randomOracle q
    (fun a c => (c a).isNone && eligible a c) (fun _ y => decide (y ∈ accepted))

/-- Dropping the counts from a run of `observe q accepted eligible` from `(c, n, v)` gives the run
of `randomOracle` from `c`, including its final cache. -/
theorem forget {γ : Type} (q : ℕ) (accepted : Finset Y) (eligible : A → (A →ₒ Y).QueryCache → Bool)
    (oa : OracleComp (A →ₒ Y) γ) (c : (A →ₒ Y).QueryCache) (n v : ℕ) :
    Prod.map id Prod.fst <$> (simulateQ (observe q accepted eligible) oa).run (c, n, v) =
      (simulateQ randomOracle oa).run c :=
  extendState_run_proj_eq _ _ _ _ _

/-- If a uniform sample from `Y` lies in `accepted` with probability `p`, then
`observe q accepted eligible` satisfies `CountsTrials` with trial count `s.2.1`, success count
`s.2.2`, rate `p` and cap `q`: each counted cache miss is a trial that succeeds with
probability `p`. -/
theorem countsTrials (q : ℕ) (accepted : Finset Y) (eligible : A → (A →ₒ Y).QueryCache → Bool)
    (p : ℝ) (rate : Pr{let y ← $ᵗ Y}[y ∈ accepted] = ENNReal.ofReal p) :
    BernoulliMoment.CountsTrials (observe q accepted eligible) (fun s => s.2.1) (fun s => s.2.2)
      p q := by
  apply BernoulliMoment.counts_observe
  intro a c active
  obtain ⟨cold, _⟩ := Bool.and_eq_true_iff.mp active
  rw [Option.isNone_iff_eq_none] at cold
  simpa [randomOracle.run_eq, cold] using rate

end randomOracle.FreshTrials
