/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.ProgramLogic.Relational.SimulateQ.StateDependent
public import VCVio.OracleComp.EvalDist.Sum
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Bounds on the probability of a bad event

This file bounds the probability that a single run of a handler ends with a bad event. For the
flag bounds the handler's state is `σ × Bool`, where the flag records a bad event.
`prEvent_bad_simulateQ_run_le_expectedQuerySlack_withBadEntry` takes instead a set `bad` of
states of a handler over `σ`. The identical-until-bad bounds of `SimulateQ/UntilBad.lean` and
`SimulateQ/StateDependent.lean` leave this probability as an additive term. The results here
bound it.

* `prEvent_bad_simulateQ_run_le_expectedQuerySlack` assumes that each charged query from a good
  state `(s, false)` sets the flag with probability at most `R s * ε`, and bounds the
  probability of a set flag by the resulting `expectedQuerySlack`.
* `prEvent_flag_simulateQ_run_le_expectedQuerySlack_withBadEntry` is the same bound for the
  handler `QueryImpl.withBadEntry`, which sets a flag at each step from outside a set of states
  `bad` into it. Its flag records that the run entered `bad` from outside it.
* `prEvent_bad_simulateQ_run_le_expectedQuerySlack_withBadEntry` bounds the probability that a
  run from a state outside `bad` ends in `bad` by the same slack.
* `avgBadM` averages the probability of a set flag over starting states with a weight function
  `ν`, instead of fixing one starting state. It splits off one query at a time like
  `expectedQuerySlack`, with the weights after the query given by `postStepJointM` and
  `postStepOutM`.

All declarations below are in the namespace `OracleComp.ProgramLogic.Relational`.

## Main definitions

* `avgBadM impl ν oa`: the sum over starting states `p` of `ν p` times the probability that
  `(simulateQ impl oa).run p` ends with the flag set.
* `postStepJointM impl ν t`: the weight on answer-state pairs after one query `t` from the
  weighted states `ν`.
* `postStepOutM impl ν t u`: the same weight on states, for the answer `u`.

## Main statements

* `prEvent_bad_simulateQ_run_le_expectedQuerySlack`: the probability that the flag is set at the
  end of a run from a good state is at most `expectedQuerySlack` with slack `R s * ε`.
* `prEvent_flag_simulateQ_run_le_expectedQuerySlack_withBadEntry`: the probability that a run of
  `QueryImpl.withBadEntry` from `(s, false)` enters `bad` from outside it is at most the same
  slack for `QueryImpl.withBadEntry`.
* `prEvent_bad_simulateQ_run_le_expectedQuerySlack_withBadEntry`: the probability that a run from
  a state outside `bad` ends in `bad` is at most the same slack for `QueryImpl.withBadEntry`.
* `avgBadM_query_bind_eq_tsum_output`: `avgBadM` of `query t >>= cont` is the sum over answers
  `u` of `avgBadM` of `cont u` with the weights `postStepOutM impl ν t u`.
-/

public section

open ENNReal OracleSpec OracleComp
open scoped OracleSpec.PrimitiveQuery

namespace OracleComp.ProgramLogic.Relational

/-! ## Bad-flag bound for a single run

A charged query from a good state `(s, false)` may set the flag with probability at most
`R s · ε`, and a free query never sets it. The probability that the flag is set at the end of a
run is then at most `expectedQuerySlack impl charged (fun s => R s · ε)`, which
`expectedQuerySlack_resource_le` and `expectedQuerySlack_expected_resource_le` bound in closed
form. -/

section SingleWorldResourceBad

variable {ι : Type} {spec : OracleSpec ι}
variable {ι' : Type} {spec' : OracleSpec ι'} [AnswerMeasure spec']
variable {σ γ : Type}

/-- **Bad-flag bound for a single run, charged per query.**

For `simulateQ impl oa` over a state `σ × Bool` (a state `σ` that carries the resource `R` and a
bad flag that is never reset), if

* for every continuation `k`, a charged step from `(s, false)` followed by `k` ends with the flag
  set with probability at most `R s · ε` plus the expected probability that `k` sets it from
  the good states after the step (`h_charged_step`), and
* a free step followed by `k` ends with the flag set with probability at most the expected
  probability that `k` sets it from the good states after the step (`h_free_step`),

then the probability that the flag is set after the whole run from a good state is at most
`expectedQuerySlack impl charged (fun s => R s * ε) oa qS (s, false)`.

Both step premises quantify over an *arbitrary* continuation `k`, so a concrete handler
discharges them once per query kind rather than once per computation. `R` and `ε` enter only
through the product `R s * ε`, so a purely state-dependent charge can be supplied through `R`
alone with `ε = 1`. -/
theorem prEvent_bad_simulateQ_run_le_expectedQuerySlack
    (impl : QueryImpl spec (StateT (σ × Bool) (OracleComp spec'))) (charged : spec.Domain → Prop)
    [DecidablePred charged] (R : σ → ℝ≥0∞) (ε : ℝ≥0∞)
    (h_charged_step : ∀ (t : spec.Domain) (s : σ), charged t →
      ∀ (k : spec.Range t × σ × Bool → OracleComp spec' (γ × σ × Bool)),
        Pr{let z ← (impl t).run (s, false) >>= k}[z.2.2 = true] ≤ R s * ε +
          wp ((impl t).run (s, false)) fun z =>
            if z.2.2 then 0 else Pr{let w ← k z}[w.2.2 = true])
    (h_free_step : ∀ (t : spec.Domain) (s : σ), ¬ charged t →
      ∀ (k : spec.Range t × σ × Bool → OracleComp spec' (γ × σ × Bool)),
        Pr{let z ← (impl t).run (s, false) >>= k}[z.2.2 = true] ≤
          wp ((impl t).run (s, false)) fun z =>
            if z.2.2 then 0 else Pr{let w ← k z}[w.2.2 = true])
    (oa : OracleComp spec γ) {qS : ℕ} (h_qb : oa.IsQueryBoundP charged qS) (s : σ) :
    Pr{let z ← (simulateQ impl oa).run (s, false)}[z.2.2 = true] ≤
      expectedQuerySlack impl charged (fun s => R s * ε) oa qS (s, false) := by
  induction oa using OracleComp.inductionOn generalizing qS s with
  | pure x => simp
  | query_bind t cont ih =>
      rw [isQueryBoundP_query_bind_iff] at h_qb
      obtain ⟨hvalid, hcont⟩ := h_qb
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind]
      rw [expectedQuerySlack_query_bind]
      -- Each good post-state forwards its bad mass to the inductive hypothesis.
      have hpt : ∀ z : spec.Range t × σ × Bool,
          (if z.2.2 then 0 else
            Pr{let w ← (simulateQ impl (cont z.1)).run z.2}[w.2.2 = true]) ≤
          expectedQuerySlack impl charged (fun s => R s * ε) (cont z.1)
            (if charged t then qS - 1 else qS) z.2 := by
        rintro ⟨u, s', b⟩
        cases b with
        | true => simp
        | false => exact ih u (hcont u) s'
      by_cases h : charged t
      · rw [expectedQuerySlackStep_costly_pos _ _ _ _ _ _ _ h (hvalid.resolve_left (· h))]
        refine (h_charged_step t s h _).trans (add_le_add le_rfl (wp_mono _ fun z => ?_))
        simpa only [h, ↓reduceIte] using hpt z
      · rw [expectedQuerySlackStep_free _ _ _ _ _ _ _ h]
        refine (h_free_step t s h _).trans (wp_mono _ fun z => ?_)
        simpa only [h, ↓reduceIte] using hpt z

/-- A step followed by a continuation sets the flag with probability at most the probability
that the step sets it, plus the expected probability that the continuation sets it from the
unflagged outputs of the step. -/
private lemma prEvent_flag_bind_le {β δ : Type} (mx : OracleComp spec' (β × σ × Bool))
    (k : β × σ × Bool → OracleComp spec' (δ × σ × Bool)) :
    Pr{let z ← mx >>= k}[z.2.2 = true] ≤ Pr{let z ← mx}[z.2.2 = true] +
      wp mx fun z => if z.2.2 then 0 else Pr{let w ← k z}[w.2.2 = true] := by
  rw [prEvent_eq_wp_indicator (mx >>= k), wp_bind, prEvent_eq_wp_indicator mx, ← wp_add]
  refine wp_mono _ fun z => ?_
  rcases z with ⟨v, s, b⟩
  rw [← prEvent_eq_wp_indicator]
  cases b <;> simp [prEvent_le_one]

/-- **Bad-entry flag bound, charged per query.**

Let `bad` be a set of states of a handler `impl` over `σ`. Suppose that a charged query from a
state `s` outside `bad` leads into `bad` with probability at most `R s * ε` (`h_charged`).
Suppose also that a free query from a state outside `bad` never leads into `bad` (`h_free`). Run
the handler `impl.withBadEntry bad` on a computation making at most `qS` charged queries, from
`(s, false)`. It ends with the flag set with probability at most
`expectedQuerySlack (impl.withBadEntry bad) charged (fun s => R s * ε) oa qS (s, false)`.

The flag of `QueryImpl.withBadEntry` records that the run entered `bad` from outside it, at some
step. This is the event that identical-until-bad arguments use. It follows from
`prEvent_bad_simulateQ_run_le_expectedQuerySlack` applied to `withBadEntry`. -/
theorem prEvent_flag_simulateQ_run_le_expectedQuerySlack_withBadEntry
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop) [DecidablePred bad]
    (charged : spec.Domain → Prop) [DecidablePred charged] (R : σ → ℝ≥0∞) (ε : ℝ≥0∞)
    (h_charged : ∀ (t : spec.Domain) (s : σ), charged t → ¬ bad s →
      Pr{let z ← (impl t).run s}[bad z.2] ≤ R s * ε)
    (h_free : ∀ (t : spec.Domain) (s : σ), ¬ charged t → ¬ bad s →
      Pr{let z ← (impl t).run s}[bad z.2] = 0)
    (oa : OracleComp spec γ) {qS : ℕ} (h_qb : oa.IsQueryBoundP charged qS) (s : σ) :
    Pr{let z ← (simulateQ (impl.withBadEntry bad) oa).run (s, false)}[z.2.2 = true] ≤
      expectedQuerySlack (impl.withBadEntry bad) charged (fun s => R s * ε) oa qS (s, false) := by
  -- From `(s, false)`, the lifted step sets the flag exactly when `impl` enters `bad` from `s`.
  have hflag : ∀ (t : spec.Domain) (s : σ),
      Pr{let z ← (impl.withBadEntry bad t).run (s, false)}[z.2.2 = true] =
        if bad s then 0 else Pr{let z ← (impl t).run s}[bad z.2] := by
    intro t s
    rw [QueryImpl.withBadEntry_apply_run, prEvent_map]
    split_ifs with hb <;> simp [hb]
  exact prEvent_bad_simulateQ_run_le_expectedQuerySlack (impl.withBadEntry bad) charged R ε
    (fun t s ht k => (prEvent_flag_bind_le _ k).trans (add_le_add (by
      rw [hflag]
      split_ifs with hb
      · exact zero_le
      · exact h_charged t s ht hb) le_rfl))
    (fun t s ht k => (prEvent_flag_bind_le _ k).trans_eq (by
      rw [hflag]
      split_ifs with hb
      · exact zero_add _
      · rw [h_free t s ht hb, zero_add]))
    oa h_qb s

/-- **Bad-event bound for a set of states, charged per query.**

Let `bad` be a set of states of a handler `impl` over `σ`. Suppose that a charged query from a
state `s` outside `bad` leads into `bad` with probability at most `R s * ε` (`h_charged`).
Suppose also that a free query from a state outside `bad` never leads into `bad` (`h_free`). Then
a run of a computation making at most `qS` charged queries, from a state `s` outside `bad`, ends
in `bad` with probability at most
`expectedQuerySlack (impl.withBadEntry bad) charged (fun s => R s * ε) oa qS (s, false)`.

It follows from `prEvent_bad_simulateQ_run_le_expectedQuerySlack` applied to `withBadEntry`: a run
that ends in `bad` has set the flag. The flag form is
`prEvent_flag_simulateQ_run_le_expectedQuerySlack_withBadEntry`. The bound needs no monotonicity
of `bad`: the run may leave `bad` and enter it again. If `bad` is monotone (no step leaves it),
then "the final state is in `bad`" is the event "the run ever entered `bad`". This is the
monotone-predicate setting of prEvent_bad_simulateQ_le_q_mul in Google DeepMind's
code-verification repository at `808b4b7` (`Computational/Proofs/GameHop/Fel.lean`).

Related bounds:

* DeepMind's prEvent_bad_simulateQ_le_q_mul charges a constant `δ` from the states outside `bad`
  that satisfy an invariant `I`. When `I` does not depend on the budget, it follows from the
  constant-slack case of this bound for the set `fun s => bad s ∨ ¬ I s`. There
  `expectedQuerySlack_const_le_queryBudget_mul` bounds the slack by `qS * δ`. DeepMind derives
  the budget-indexed case from wp_simulateQ_pot_le with its monotonicity hypothesis.
  `OracleComp.lintegral_run_le_add_mul_of_isQueryBoundP` adapts that statement.
* `OracleComp.prEvent_simulateQ_run_le_sum_of_isQueryBoundP` is the form for `ProbComp` handlers
  with a counter in the state. Their charged step leads into `bad` with probability at most `w`
  of the counter, for a monotone `w`, and raises the counter by at most one. It gives the closed
  form `∑ i < q, w (cnt s + i)` and needs no monotonicity of `bad` either. Use it for such a
  counter. Use this bound for a handler over `OracleComp spec'` with any answer measures, or for a
  slack that the resource folds of `SimulateQ/StateDependent.lean` bound.
* `OracleComp.IsPotentialStep.prEvent_le_expected` bounds the probability that a run of a
  `ProbComp` handler from a state outside a set `P` ends in `P` by the expected final value of a
  potential. Each step out of `P` raises that potential by at least its probability of entering
  `P`. It has no query budget. -/
theorem prEvent_bad_simulateQ_run_le_expectedQuerySlack_withBadEntry
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop) [DecidablePred bad]
    (charged : spec.Domain → Prop) [DecidablePred charged] (R : σ → ℝ≥0∞) (ε : ℝ≥0∞)
    (h_charged : ∀ (t : spec.Domain) (s : σ), charged t → ¬ bad s →
      Pr{let z ← (impl t).run s}[bad z.2] ≤ R s * ε)
    (h_free : ∀ (t : spec.Domain) (s : σ), ¬ charged t → ¬ bad s →
      Pr{let z ← (impl t).run s}[bad z.2] = 0)
    (oa : OracleComp spec γ) {qS : ℕ} (h_qb : oa.IsQueryBoundP charged qS) (s : σ)
    (hs : ¬ bad s) :
    Pr{let z ← (simulateQ impl oa).run s}[bad z.2] ≤
      expectedQuerySlack (impl.withBadEntry bad) charged (fun s => R s * ε) oa qS (s, false) := by
  have hbound := prEvent_flag_simulateQ_run_le_expectedQuerySlack_withBadEntry impl bad charged R
    ε h_charged h_free oa h_qb s
  -- Forgetting the flag gives back the run of `impl`, and on that run `bad` implies the flag.
  have hmap : Prod.map id Prod.fst <$> (simulateQ (impl.withBadEntry bad) oa).run (s, false) =
      (simulateQ impl oa).run s :=
    map_run_simulateQ_eq_of_query_map_eq (impl.withBadEntry bad) impl Prod.fst
      (fun t ⟨s', b⟩ => by simp [Functor.map_map]) oa (s, false)
  have hinv := simulateQ_run_preserves_inv_of_query (impl.withBadEntry bad)
    (fun p : σ × Bool => bad p.1 → p.2 = true) (by
      rintro t ⟨s', b⟩ hb y hy hby
      rw [QueryImpl.withBadEntry_apply_run, support_map] at hy
      obtain ⟨⟨v, s''⟩, -, rfl⟩ := hy
      by_cases h : bad s' <;> simp_all) oa (s, false) (fun h => absurd h hs)
  rw [← hmap, prEvent_map]
  exact (prEvent_mono_of_support _ _ _ fun z hz => hinv z hz).trans hbound

/-- The flag-guarded expectation over a step's outputs is the sum over its unflagged outputs.
This is the form in which a handler discharges the step premises of
`prEvent_bad_simulateQ_run_le_expectedQuerySlack` by summing over its good post-states. -/
theorem wp_ite_flag_eq_tsum [∀ t, Finite (spec'.Range t)]
    (mx : OracleComp spec' (γ × σ × Bool)) (F : γ × σ × Bool → ℝ≥0∞) :
    (wp mx fun z => if z.2.2 then 0 else F z) =
      ∑' z : γ × σ, Pr{let x ← mx}[x = (z.1, z.2, false)] * F (z.1, z.2, false) := by
  rw [wp_eq_tsum, ← (Equiv.prodAssoc γ σ Bool).tsum_eq, tsum_prod']
  refine tsum_congr fun z => ?_
  rw [tsum_bool]
  simp

end SingleWorldResourceBad

/-! ## Bad-flag probability averaged over starting states

The bound for a single run charges `R s · ε` **at a fixed state** `s`. That fits a handler that
samples the hidden value at the read (a lazy or deferred-sampling handler): at each state, the
probability that the read hits is at most `R s · ε < 1`.

It does not fit an **eager** handler that samples the hidden value earlier, for example at
signing time, stores it in its state, and later reads it back without new randomness. At a
fixed state the read hits with probability `0` or `1`, never `ε`. The averaging that produces
`ε` happened at the earlier sample and cannot be charged at any fixed state of the read.

The definitions below therefore average over starting states with a weight function
`ν : σ × Bool → ℝ≥0∞`, for example the distribution of the eager handler's stored value over
the samples still pending. The averaged probability of a set flag

  `avgBadM impl ν oa := ∑' p, ν p · Pr{let z ← (simulateQ impl oa).run p}[z.2.2 = true]`

splits off one query at a time like `expectedQuerySlack`. The charge of a read is then the
`ν`-weighted probability that the read hits, a probability over the stored value.

`ν` need not have total mass one: the identities below use `ν p` only as an `ℝ≥0∞` weight. A
signing step that can abort, whose weights after the step lose the mass of the rejections, is
covered as it is. The lemmas that split a query step, `avgBadM_query_bind_eq` and
`avgBadM_query_bind_eq_tsum_output`, assume that every answer type of `spec'` is finite. -/

section AveragedStateMeasureBad

variable {ι : Type} {spec : OracleSpec ι}
variable {ι' : Type} {spec' : OracleSpec ι'} [AnswerMeasure spec']
variable {σ γ : Type}

/-- **Averaged bad-flag probability.** The probability that `(simulateQ impl oa).run p` ends
with the bad flag set, summed over starting states `p` with weights `ν p`. The weight function
`ν : σ × Bool → ℝ≥0∞` need not have total mass one. It can therefore be the weights after a
step that may abort. `avgBadM_query_bind_eq_tsum_output` computes it one query at a time. -/
@[expose] noncomputable def avgBadM
    (impl : QueryImpl spec (StateT (σ × Bool) (OracleComp spec')))
    (ν : σ × Bool → ℝ≥0∞) (oa : OracleComp spec γ) : ℝ≥0∞ :=
  ∑' p : σ × Bool, ν p * Pr{let z ← (simulateQ impl oa).run p}[z.2.2 = true]

open scoped Classical in
/-- `avgBadM` with all weight on one state `p₀` is the probability that the run from `p₀` ends
with the flag set. -/
lemma avgBadM_pure_state
    (impl : QueryImpl spec (StateT (σ × Bool) (OracleComp spec')))
    (p₀ : σ × Bool) (oa : OracleComp spec γ) :
    avgBadM impl (fun p => if p = p₀ then 1 else 0) oa =
      Pr{let z ← (simulateQ impl oa).run p₀}[z.2.2 = true] := by
  rw [avgBadM, tsum_eq_single p₀ (by intro p hp; rw [ite_eq_right hp, zero_mul]),
    ite_eq_left rfl, one_mul]

open scoped Classical in
/-- **Linearity of `avgBadM` in the weights.** `avgBadM` over `ν` is the `ν`-weighted sum of
`avgBadM` over the weights concentrated on single states. -/
lemma avgBadM_eq_tsum_pure
    (impl : QueryImpl spec (StateT (σ × Bool) (OracleComp spec')))
    (ν : σ × Bool → ℝ≥0∞) (oa : OracleComp spec γ) :
    avgBadM impl ν oa =
      ∑' s' : σ × Bool, ν s' * avgBadM impl (fun p => if p = s' then 1 else 0) oa := by
  rw [avgBadM]
  exact tsum_congr fun s' => by rw [avgBadM_pure_state]

/-- **Base case of `avgBadM`.** A computation with no queries has `avgBadM` equal to the
`ν`-weight of the states whose flag is already set. -/
lemma avgBadM_pure
    (impl : QueryImpl spec (StateT (σ × Bool) (OracleComp spec')))
    (ν : σ × Bool → ℝ≥0∞) (x : γ) :
    avgBadM impl ν (pure x : OracleComp spec γ) =
      ∑' p : σ × Bool, ν p * (if p.2 = true then 1 else 0) := by
  rw [avgBadM]
  refine tsum_congr fun p => ?_
  rw [simulateQ_pure, StateT.run_pure, prEvent_pure]

/-- **One query step of `avgBadM`, as a double sum.** Splits off the first query of
`query t >>= cont`, for any handler and any weights `ν`.

The right-hand side is the double `tsum`, over the starting state `p` and then the step outcome
`z`, with the one-step probability `Pr{let x ← (impl t).run p}[x = z]` left visible. Use this
form when that one-step distribution has to be manipulated. `avgBadM_telescope_eq_tsum_postStep`
regroups the same right-hand side as a single `tsum` against `postStepJointM`, and
`avgBadM_query_bind_eq_tsum_output` combines the two into the sum over answers that an induction
on the computation uses. -/
lemma avgBadM_query_bind_eq
    (impl : QueryImpl spec (StateT (σ × Bool) (OracleComp spec')))
    (ν : σ × Bool → ℝ≥0∞) (t : spec.Domain) [∀ t, Finite (spec'.Range t)]
    (cont : spec.Range t → OracleComp spec γ) :
    avgBadM impl ν (query t >>= cont) =
      ∑' p : σ × Bool, ν p *
        ∑' z : spec.Range t × σ × Bool, Pr{let x ← (impl t).run p}[x = z] *
          Pr{let w ← (simulateQ impl (cont z.1)).run z.2}[w.2.2 = true] := by
  simp only [avgBadM, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind, OracleComp.prEvent_bind_eq_tsum]

/-- **Weights after one query step.** The weight of an answer-state pair `z` after one query
`t` from the weighted states `ν`: the sum over starting states `p` of `ν p` times the
probability that `(impl t).run p` returns `z`. It is a `tsum` because `ν` need not have total
mass one. -/
@[expose] noncomputable def postStepJointM
    (impl : QueryImpl spec (StateT (σ × Bool) (OracleComp spec')))
    (ν : σ × Bool → ℝ≥0∞) (t : spec.Domain) (z : spec.Range t × σ × Bool) : ℝ≥0∞ :=
  ∑' p : σ × Bool, ν p * Pr{let x ← (impl t).run p}[x = z]

open scoped Classical in
/-- **One query step of `avgBadM`, grouped by the result of the step.** The double sum of
`avgBadM_query_bind_eq` is a single `tsum` over answer-state pairs `z`, weighted by
`postStepJointM impl ν t z`, of the probability that the continuation run from the state of `z`
ends with the flag set. -/
lemma avgBadM_telescope_eq_tsum_postStep
    (impl : QueryImpl spec (StateT (σ × Bool) (OracleComp spec')))
    (ν : σ × Bool → ℝ≥0∞) (t : spec.Domain) (cont : spec.Range t → OracleComp spec γ) :
    (∑' p : σ × Bool, ν p *
        ∑' z : spec.Range t × σ × Bool, Pr{let x ← (impl t).run p}[x = z] *
          Pr{let w ← (simulateQ impl (cont z.1)).run z.2}[w.2.2 = true]) =
      ∑' z : spec.Range t × σ × Bool,
        postStepJointM impl ν t z *
          avgBadM impl (fun p => if p = z.2 then 1 else 0) (cont z.1) := by
  classical
  have hstep : (∑' p : σ × Bool, ν p *
        ∑' z : spec.Range t × σ × Bool, Pr{let x ← (impl t).run p}[x = z] *
          Pr{let w ← (simulateQ impl (cont z.1)).run z.2}[w.2.2 = true]) =
      ∑' p : σ × Bool, ∑' z : spec.Range t × σ × Bool,
          ν p * (Pr{let x ← (impl t).run p}[x = z] *
            avgBadM impl (fun q => if q = z.2 then 1 else 0) (cont z.1)) := by
    refine tsum_congr fun p => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [avgBadM_pure_state]
  rw [hstep, tsum_comm]
  refine tsum_congr fun z => ?_
  rw [postStepJointM, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  rw [mul_assoc]

/-- **Weights on states after one query step, for one answer.** The weight
`postStepJointM impl ν t (u, s)` of the answer `u` together with the new state `s`, as a weight
function on states for each fixed `u`. -/
@[expose] noncomputable def postStepOutM
    (impl : QueryImpl spec (StateT (σ × Bool) (OracleComp spec')))
    (ν : σ × Bool → ℝ≥0∞) (t : spec.Domain) (u : spec.Range t) (s : σ × Bool) : ℝ≥0∞ :=
  postStepJointM impl ν t (u, s)

open scoped Classical in
/-- **One query step of `avgBadM`, grouped by answer.** `avgBadM` of `query t >>= cont` is the
sum over answers `u` of `avgBadM` of `cont u` with the weights `postStepOutM impl ν t u` on the
new states. An induction on the computation applies its hypothesis once per answer, to a weight
function rather than a single state. A charge on the weights after the step can therefore be
bounded as a whole. -/
lemma avgBadM_query_bind_eq_tsum_output
    (impl : QueryImpl spec (StateT (σ × Bool) (OracleComp spec')))
    (ν : σ × Bool → ℝ≥0∞) (t : spec.Domain) [∀ t, Finite (spec'.Range t)]
    (cont : spec.Range t → OracleComp spec γ) :
    avgBadM impl ν (query t >>= cont) =
      ∑' u : spec.Range t, avgBadM impl (postStepOutM impl ν t u) (cont u) := by
  classical
  rw [avgBadM_query_bind_eq, avgBadM_telescope_eq_tsum_postStep, tsum_prod']
  refine tsum_congr fun u => ?_
  rw [avgBadM_eq_tsum_pure]
  refine tsum_congr fun s => ?_
  rw [postStepOutM]

/-- **Sums against the weights after one step.** Summing a function `F` of the new state
against the weights `postStepOutM impl ν t u s`, over answers `u` and states `s`, equals the
`ν`-weighted sum over starting states of the expected value of `F` after one step. It exchanges
the order of summation, to push a bound on a per-state charge (for example the growth of a
cache size) through one step.

Unlike `avgBadM_query_bind_eq_tsum_output`, which regroups the bad mass of one specific
continuation, this carries an arbitrary `ℝ≥0∞`-valued functional `F` of the post-state and
mentions no run at all; instantiate `F` at the charge being tracked. -/
lemma tsum_tsum_postStepOutM_mul
    (impl : QueryImpl spec (StateT (σ × Bool) (OracleComp spec')))
    (ν : σ × Bool → ℝ≥0∞) (t : spec.Domain) (F : σ × Bool → ℝ≥0∞) :
    (∑' u : spec.Range t, ∑' s : σ × Bool, postStepOutM impl ν t u s * F s)
      = ∑' p : σ × Bool, ν p *
          ∑' z : spec.Range t × σ × Bool, Pr{let x ← (impl t).run p}[x = z] * F z.2 := by
  rw [← tsum_prod]
  simp only [postStepOutM, postStepJointM, ← ENNReal.tsum_mul_right, mul_assoc]
  exact tsum_comm.trans (tsum_congr fun p => ENNReal.tsum_mul_left)

end AveragedStateMeasureBad

end OracleComp.ProgramLogic.Relational
