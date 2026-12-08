/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
import Cslib.Tactic.Membership
public import VCVio.OracleComp.QueryTracking.ProgrammingOracle
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# Programming an oracle is identical until bad

This file bounds the cost of programming an oracle. The handler `so.withCaching` answers each
uncached query with `so` and caches the answer. The handler `so.withProgramming policy` answers
an uncached query `t` with the programmed value `v` when `policy t = some v`, and then sets a bad
flag. Otherwise it behaves like `so.withCaching`. The main theorem
`measureETVDist_simulateQ_withCaching_withProgramming_le_prEvent_bad` bounds the total variation
distance between the outputs of the two runs by the probability that the programmed run ends
with its flag set. The flag is set when the computation queries a programmed point that is not
yet in the cache.

The proof goes through the handler `withCachingTrackingPolicy` (defined with `withProgramming` in
`OracleComp/QueryTracking/ProgrammingOracle.lean`), which sets the flag on the same queries as
`withProgramming` but still answers them with `so`.

* From a good state `(cache, false)`, one step of `withProgramming` and one step of
  `withCachingTrackingPolicy` give every event the same probability jointly with a good result.
  On a query that sets the flag, both steps end in a bad state, possibly with different answers
  and caches. This is the agreement that `measureETVDist_simulateQ_run'_le_prEvent_bad` needs.
* `withCachingTrackingPolicy_run'_eq'` shows that the outputs of `withCachingTrackingPolicy` are
  the outputs of `withCaching`, which removes the tracking handler from the final statement.

The bound holds for any base handler `so : QueryImpl spec (OracleComp spec')`, with the policy
acting on the inputs of `spec`. Taking `so := uniformSampleImpl` gives the lazily sampled random
oracle.

All declarations below are in the namespace `OracleComp.ProgramLogic.Relational`.

## Main definitions

* `withProgrammingBadProb so policy oa`: the probability that the run of `oa` under
  `so.withProgramming policy`, from an empty cache, ends with its flag set.

## Main statements

* `measureETVDist_simulateQ_withCaching_withProgramming_le_prEvent_bad`: the outputs of the runs
  under `so.withCaching` and `so.withProgramming policy` from the same cache are within the
  probability that the programmed run ends with its flag set, in total variation.
* `measureETVDist_withProgramming_withCachingTrackingPolicy_run_le_prEvent_bad`: the same bound
  for `withProgramming` against `withCachingTrackingPolicy`, on output-state pairs.
* `programming_collision_bound`: any bound `B` on `withProgrammingBadProb so policy oa` bounds the
  total variation distance between the runs from the empty cache.
  `programming_collision_bound_qP_qH_β` is the case `B = qP * qH * β`.
* `measureETVDist_simulateQ_randomOracle_withProgramming_le_prEvent_bad`: the main theorem for the
  lazily sampled random oracle `OracleSpec.randomOracle`.
-/

@[expose] public section

open ENNReal OracleSpec OracleComp QueryImpl

universe u

namespace OracleComp.ProgramLogic.Relational

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} {ι' : Type} {spec' : OracleSpec ι'}
  {α : Type}

/-! ## Bad-input monotonicity wrappers (`σ × Bool` shape) -/

private lemma withProgramming_mono_pair
    (so : QueryImpl spec (OracleComp spec')) (policy : ProgrammingPolicy spec)
    (t : spec.Domain) (p : spec.QueryCache × Bool) (hp : p.2 = true)
    (z) (hz : z ∈ support ((so.withProgramming policy t).run p)) : z.2.2 = true := by
  rcases p with ⟨cache, b⟩
  subst hp
  exact QueryImpl.withProgramming_bad_monotone (so := so) (policy := policy) t cache z hz

private lemma withCachingTrackingPolicy_mono_pair
    (so : QueryImpl spec (OracleComp spec')) (policy : ProgrammingPolicy spec)
    (t : spec.Domain) (p : spec.QueryCache × Bool) (hp : p.2 = true)
    (z) (hz : z ∈ support ((so.withCachingTrackingPolicy policy t).run p)) :
    z.2.2 = true := by
  rcases p with ⟨cache, b⟩
  subst hp
  exact QueryImpl.withCachingTrackingPolicy_bad_monotone (so := so) (policy := policy) t cache z hz

section measure

variable [AnswerMeasure spec']

/-! ## Per-step agreement on good outputs -/

attribute [local membership =] mem_support_pure_iff mem_support_bind_iff in
/-- From a good input, the programmed oracle and its tracking partner give every event the same
probability on good outputs. -/
private lemma prEvent_withProgramming_and_not_bad_eq
    (so : QueryImpl spec (OracleComp spec')) (policy : ProgrammingPolicy spec)
    (t : spec.Domain) (s : spec.QueryCache × Bool) (hs : ¬s.2 = true)
    (q : spec.Range t × (spec.QueryCache × Bool) → Prop) :
    Pr{let z ← (so.withProgramming policy t).run s}[q z ∧ ¬z.2.2 = true] =
      Pr{let z ← (so.withCachingTrackingPolicy policy t).run s}[q z ∧ ¬z.2.2 = true] := by
  rcases s with ⟨cache, b⟩
  obtain rfl : b = false := by simpa using hs
  cases hcache : cache t with
  | some v =>
    have hL : (so.withProgramming policy t).run (cache, false) =
        (pure (v, (cache, false)) :
          OracleComp spec' (spec.Range t × spec.QueryCache × Bool)) := by
      simp [QueryImpl.withProgramming_apply, hcache]
    have hR : (so.withCachingTrackingPolicy policy t).run (cache, false) =
        (pure (v, (cache, false)) :
          OracleComp spec' (spec.Range t × spec.QueryCache × Bool)) := by
      simp [QueryImpl.withCachingTrackingPolicy_apply, hcache]
    rw [hL, hR]
  | none =>
    cases hpol : policy t with
    | none =>
      have hL : (so.withProgramming policy t).run (cache, false) =
          (so t >>= fun u' => pure (u', (cache.cacheQuery t u', false)) :
            OracleComp spec' (spec.Range t × spec.QueryCache × Bool)) := by
        simp [QueryImpl.withProgramming_apply, hcache, hpol, Functor.map_map]
      have hR : (so.withCachingTrackingPolicy policy t).run (cache, false) =
          (so t >>= fun u' => pure (u', (cache.cacheQuery t u', false)) :
            OracleComp spec' (spec.Range t × spec.QueryCache × Bool)) := by
        simp [QueryImpl.withCachingTrackingPolicy_apply, hcache, hpol, Functor.map_map]
      rw [hL, hR]
    | some v =>
      have hL : (so.withProgramming policy t).run (cache, false) =
          (pure (v, (cache.cacheQuery t v, true)) :
            OracleComp spec' (spec.Range t × spec.QueryCache × Bool)) := by
        simp [QueryImpl.withProgramming_apply, hcache, hpol]
      have hR : (so.withCachingTrackingPolicy policy t).run (cache, false) =
          (so t >>= fun u' => pure (u', (cache.cacheQuery t u', true)) :
            OracleComp spec' (spec.Range t × spec.QueryCache × Bool)) := by
        simp [QueryImpl.withCachingTrackingPolicy_apply, hcache, hpol, Functor.map_map]
      rw [hL, hR, prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 (by membership),
        prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 (by membership)]

/-! ## Total variation bounds -/

/-- Joint (state-included) identical-until-bad bound between `withProgramming policy` and its
tracking partner `withCachingTrackingPolicy policy`. The conclusion keeps the final
`(cache, bad)` state, so a state-dependent continuation (e.g. GPV `verify` reading the run's
cache) can be appended on both sides. -/
theorem measureETVDist_withProgramming_withCachingTrackingPolicy_run_le_prEvent_bad
    [MeasurableSpace (α × spec.QueryCache × Bool)]
    (so : QueryImpl spec (OracleComp spec')) (policy : ProgrammingPolicy spec)
    (oa : OracleComp spec α) (cache : spec.QueryCache) :
    measureETVDist ((simulateQ (so.withProgramming policy) oa).run (cache, false))
        ((simulateQ (so.withCachingTrackingPolicy policy) oa).run (cache, false)) ≤
      Pr{let z ← (simulateQ (so.withProgramming policy) oa).run (cache, false)}[z.2.2 = true] :=
  measureETVDist_simulateQ_run_le_prEvent_bad _ _ (fun s => s.2 = true)
    (prEvent_withProgramming_and_not_bad_eq so policy) (withProgramming_mono_pair so policy)
    (withCachingTrackingPolicy_mono_pair so policy) oa (cache, false)

/-- The total variation between the output measure of `so.withCaching` and the output measure of
`so.withProgramming policy` is bounded by the probability that the bad flag of
`withProgramming policy` is set during the run, which happens when the computation queries a
programmed point that is not yet cached.

This is the user-facing "identical until bad" bound: programming an oracle is indistinguishable
from the unprogrammed oracle until the adversary queries a programmed point. The bound controls
the answer measure under the unprogrammed oracle by the bad-event probability under the
programmed oracle. -/
theorem measureETVDist_simulateQ_withCaching_withProgramming_le_prEvent_bad [MeasurableSpace α]
    (so : QueryImpl spec (OracleComp spec')) (policy : ProgrammingPolicy spec)
    (oa : OracleComp spec α) (cache : spec.QueryCache) :
    measureETVDist ((simulateQ so.withCaching oa).run' cache)
        ((simulateQ (so.withProgramming policy) oa).run' (cache, false)) ≤
      Pr{let z ← (simulateQ (so.withProgramming policy) oa).run (cache, false)}[z.2.2 = true] := by
  rw [← withCachingTrackingPolicy_run'_eq' so policy oa cache false, measureETVDist_comm]
  exact measureETVDist_simulateQ_run'_le_prEvent_bad _ _ (fun s => s.2 = true)
    (prEvent_withProgramming_and_not_bad_eq so policy) (withProgramming_mono_pair so policy)
    (withCachingTrackingPolicy_mono_pair so policy) oa (cache, false)

/-! ## Programming collision bound -/

/-- The probability that the run of `oa` under `so.withProgramming policy`, started from an
empty cache and `bad := false`, ends with its flag set. The flag is set on the first cache miss
at an input `t` with `policy t ≠ none`. A union bound over the programmed points typically bounds
this probability, and `programming_collision_bound` turns such a bound into a bound on total
variation. -/
noncomputable abbrev withProgrammingBadProb
    (so : QueryImpl spec (OracleComp spec'))
    (policy : ProgrammingPolicy spec) (oa : OracleComp spec α) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ (so.withProgramming policy) oa).run (∅, false)}[z.2.2 = true]

/-- **Programming collision bound.**

The total variation between running `oa` under pure caching and under a `policy`-programming
oracle is bounded by any upper bound `B` on the bad-event probability of `withProgramming
policy`.

The usual Fiat-Shamir slack `qP * qH * β` is the case `B := (qP : ℝ≥0∞) * qH * β` (see
`programming_collision_bound_qP_qH_β`). Then `hBad` follows from a union bound over the at most
`qP` programmed points, each hit with probability at most `qH * β` when the programmed inputs
are unpredictable. -/
theorem programming_collision_bound [MeasurableSpace α]
    (oa : OracleComp spec α)
    (so : QueryImpl spec (OracleComp spec'))
    (policy : ProgrammingPolicy spec)
    {B : ℝ≥0∞} (hBad : withProgrammingBadProb so policy oa ≤ B) :
    measureETVDist ((simulateQ so.withCaching oa).run' ∅)
        ((simulateQ (so.withProgramming policy) oa).run' (∅, false)) ≤ B :=
  (measureETVDist_simulateQ_withCaching_withProgramming_le_prEvent_bad so policy oa ∅).trans hBad

/-- The case `B = qP * qH * β` of `programming_collision_bound`: if the probability that the
programmed run sets its flag is at most `qP * qH * β`, the total variation distance between the
two runs is at most `qP * qH * β`. A union bound over at most `qP` programmed points, each hit
with probability at most `qH * β`, typically gives `hBad`. -/
theorem programming_collision_bound_qP_qH_β [MeasurableSpace α]
    (oa : OracleComp spec α) (qH qP : ℕ) (β : ℝ≥0∞)
    (so : QueryImpl spec (OracleComp spec'))
    (policy : ProgrammingPolicy spec)
    (hBad : withProgrammingBadProb so policy oa ≤ (qP : ℝ≥0∞) * qH * β) :
    measureETVDist ((simulateQ so.withCaching oa).run' ∅)
        ((simulateQ (so.withProgramming policy) oa).run' (∅, false)) ≤
      (qP : ℝ≥0∞) * qH * β :=
  programming_collision_bound oa so policy hBad

end measure

/-! ## Programming the lazily sampled random oracle

The specialization to the lazily sampled random oracle
`OracleSpec.randomOracle = uniformSampleImpl.withCaching`, whose base handler answers in
`ProbComp`. It swaps the unprogrammed random oracle for one programmed with `policy`, at the
cost of the probability that the programmed run sets its flag. -/

/-- **Programming the lazily sampled random oracle.**

For a lazy random oracle over a spec with sampleable ranges, the total variation between the
output measure of the unprogrammed run (`simulateQ spec.randomOracle oa`, started from `cache`)
and the programmed run (`simulateQ (uniformSampleImpl.withProgramming policy) oa`, started from
`(cache, false)`) is bounded by the probability that the programming bad flag fires. -/
theorem measureETVDist_simulateQ_randomOracle_withProgramming_le_prEvent_bad
    [∀ t : spec.Domain, SampleableType (spec.Range t)] [MeasurableSpace α]
    (policy : OracleSpec.ProgrammingPolicy spec)
    (oa : OracleComp spec α) (cache : spec.QueryCache) :
    measureETVDist ((simulateQ spec.randomOracle oa).run' cache)
        ((simulateQ (QueryImpl.withProgramming uniformSampleImpl policy) oa).run' (cache, false)) ≤
      Pr{let z ← (simulateQ (QueryImpl.withProgramming uniformSampleImpl policy) oa).run
          (cache, false)}[z.2.2 = true] :=
  measureETVDist_simulateQ_withCaching_withProgramming_le_prEvent_bad
    (spec' := unifSpec) uniformSampleImpl policy oa cache

end OracleComp.ProgramLogic.Relational
