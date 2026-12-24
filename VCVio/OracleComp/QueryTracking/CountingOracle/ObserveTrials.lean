/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.OracleComp.QueryTracking.CountingOracle.AdaptiveMoment
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Counting trials alongside a stateful handler

This file adds a trial count and a success count to a stateful handler
`so : QueryImpl spec (StateT σ ProbComp)` without changing its answers. The handler transformer
`OracleComp.BernoulliMoment.observe so q eligible accept` is `so.extendState` with the counter
update `OracleComp.BernoulliMoment.update`: it answers each query like `so`, keeps the state of
`so`, and keeps a pair `(trials, successes)` next to it. A query `t` in state `s` is a *trial*
when `eligible t s` holds and fewer than `q` trials have been counted. The decision uses the state
before the query and cannot depend on the answer. A trial succeeds when `accept t y` holds for
the answer `y`.

If `so` gives every eligible query an accepted answer with probability `p`, then `observe`
satisfies `OracleComp.BernoulliMoment.CountsTrials` with rate `p` and cap `q`, and the moment
identities of `AdaptiveMoment.lean`, `FirstMoment.lean` and `TrialCharge.lean` apply to it.

## Main definitions

* `OracleComp.BernoulliMoment.update`: the counter update for one query.
* `OracleComp.BernoulliMoment.observe`: `so` with a trial count and a success count added to its
  state.

## Main statements

* `OracleComp.BernoulliMoment.counts_observe`: if every eligible query is accepted with
  probability `p`, then `observe` counts trials with rate `p` and cap `q`.
-/

public section

open OracleSpec OracleComp
open scoped ENNReal

namespace OracleComp.BernoulliMoment

variable {ι σ : Type} {spec : OracleSpec ι}

/-- The counter update for query `t` from state `s` with answer `y`, applied to the counts
`(trials, successes)`. If `eligible t s` holds and `trials < q`, the query is a trial: `trials`
rises by one, and `successes` rises by one when `accept t y` holds. Otherwise the counts are
unchanged. The state of `so` after the query is ignored. -/
@[expose] def update (q : ℕ) (eligible : ι → σ → Bool) (accept : ∀ t, spec.Range t → Bool)
    (t : ι) (s : σ) (y : spec.Range t) (_ : σ) (counts : ℕ × ℕ) : ℕ × ℕ :=
  if eligible t s && counts.1 < q then
    (counts.1 + 1, if accept t y then counts.2 + 1 else counts.2)
  else counts

/-- `observe so q eligible accept` answers each query like `so` and adds a pair
`(trials, successes)` to its state, updated by `OracleComp.BernoulliMoment.update`. The state is
`σ × (ℕ × ℕ)`. It is `so.extendState`: the counts never affect the answers or the state of `so`.
-/
@[expose] def observe (so : QueryImpl spec (StateT σ ProbComp)) (q : ℕ)
    (eligible : ι → σ → Bool) (accept : ∀ t, spec.Range t → Bool) :=
  so.extendState (update q eligible accept)

/-- Suppose that, for every query `t` and state `s` with `eligible t s`, the answer of
`(so t).run s` satisfies `accept t` with probability exactly `p`. Then
`observe so q eligible accept` satisfies `CountsTrials` with trial count `s.2.1`, success count
`s.2.2`, rate `p` and cap `q`: each query is either not counted or one trial that succeeds with
probability `p`. -/
theorem counts_observe (so : QueryImpl spec (StateT σ ProbComp)) (q : ℕ)
    (eligible : ι → σ → Bool) (accept : ∀ t, spec.Range t → Bool) (p : ℝ)
    (rate : ∀ t s, eligible t s → Pr{let z ← (so t).run s}[accept t z.1] = ENNReal.ofReal p) :
    CountsTrials (observe so q eligible accept) (fun s => s.2.1) (fun s => s.2.2) p q := by
  intro t ⟨s, n, v⟩
  by_cases active : eligible t s = true ∧ n < q
  · refine Or.inr ⟨active.2, ?_, ?_⟩
    · simp only [observe, QueryImpl.extendState_apply, bind_pure_comp, prEvent_norm, update,
        active.1, active.2, decide_true, Bool.and_self, ite_true]
      convert rate t s active.1 using 1
      apply congrArg prEvent
      apply congrArg (fun f : spec.Range t × σ → Prop => f <$> (so t).run s)
      funext z
      cases accept t z.1 <;> simp
    · intro z hz
      have cnt := (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz |>.2
      change z.2.2 = update q eligible accept t s z.1 z.2.1 (n, v) at cnt
      simp only [update, active.1, active.2, decide_true, Bool.and_self, ite_true] at cnt
      cases ok : accept t z.1 <;> simp only [ok, Bool.false_eq_true, ite_false, ite_true] at cnt
      · exact ⟨congrArg Prod.fst cnt, Or.inr (show z.2.2.2 = v from congrArg Prod.snd cnt)⟩
      · exact ⟨congrArg Prod.fst cnt, Or.inl (congrArg Prod.snd cnt)⟩
  · left
    intro z hz
    have cnt := (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz |>.2
    change z.2.2 = update q eligible accept t s z.1 z.2.1 (n, v) at cnt
    have unchanged : z.2.2 = (n, v) := by simpa [update, active] using cnt
    exact ⟨congrArg Prod.fst unchanged, congrArg Prod.snd unchanged⟩

end OracleComp.BernoulliMoment
