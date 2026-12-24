/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.EvalDist.MeasureTVDist.Event
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.EvalDist.MeasureTVDist.Bind
public import VCVio.OracleComp.EvalDist.Sum

/-!
# Identical until bad for `simulateQ`

This file proves the fundamental lemma of game playing for two stateful oracle handlers. A
predicate `bad` on the shared state type marks the bad states. Suppose the handlers `impl₁` and
`impl₂`

* give every event the same probability on steps that start and end in a good state, and
* keep bad states bad: every step from a bad state ends in a bad state.

Then the two runs of any computation from the same starting state give every event the same
probability jointly with a good final state. Their outputs are within total variation distance
`Pr[bad]`, the probability that the first run ends in a bad state.

The handlers must agree only on good-to-good steps. They may differ on the step that enters a
bad state, as when the step that sets a bad flag also answers differently. Agreement from every
good starting state, as equal one-step runs or as equal one-step distributions, is a special case.

The ε-perturbed version lets the handlers differ by total variation at most `ε` on each query in
a set `S` of charged queries from a good state, and asks them to agree on the other queries. A
computation that makes at most `qS` charged queries then has runs within `qS * ε + Pr[bad]`.

Total variation is `measureETVDist`, the total variation distance between the output measures,
with values in `ℝ≥0∞`. All declarations below are in the namespace
`OracleComp.ProgramLogic.Relational`.

## Main statements

* `prEvent_simulateQ_run_and_not_bad_eq`: the two runs give every event the same probability
  jointly with a good final state.
* `prEvent_simulateQ_run_bad_eq`: the two runs end in a bad state with the same probability.
* `measureETVDist_simulateQ_run'_le_prEvent_bad`: identical until bad. The outputs of the two
  runs are within the probability of ending in a bad state in total variation.
  `measureETVDist_simulateQ_run_le_prEvent_bad` states the same for output-state pairs.
* `measureETVDist_simulateQ_run'_le_prEvent_bad_of_run_eq`,
  `measureETVDist_simulateQ_run'_le_prEvent_bad_of_evalDistEq`: the same bound when the handlers
  agree from good states as computations or in distribution.
* `measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad`: the ε-perturbed version,
  with bound `qS * ε + Pr[bad]`.
* `measureETVDist_simulateQ_run_le_queryBoundP_mul`: with no bad states, the bound is `qS * ε`.
-/

public section

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal OracleSpec.PrimitiveQuery

universe u u'

namespace OracleComp.ProgramLogic.Relational

variable {ι : Type u} {spec : OracleSpec.{u, 0} ι} {ι' : Type u'} {spec' : OracleSpec.{u', 0} ι'}
  {α σ : Type}

/-- A simulation started from a bad state ends in a bad state whenever its handler keeps bad
states bad. -/
theorem forall_mem_support_simulateQ_run_of_bad
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl t).run s), bad z.2)
    (oa : OracleComp spec α) {s₀ : σ} (h_bad : bad s₀) :
    ∀ z ∈ support ((simulateQ impl oa).run s₀), bad z.2 := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure a => simpa using h_bad
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff]
    rintro z ⟨us, hus, hz⟩
    exact ih us.1 (h_mono t s₀ h_bad us hus) z hz

variable [AnswerMeasure spec']

/-- A simulation started from a bad state never satisfies an event that requires a good final
state, when its handler keeps bad states bad. -/
private theorem prEvent_simulateQ_run_and_not_bad_eq_zero
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl t).run s), bad z.2)
    (oa : OracleComp spec α) {s₀ : σ} (h_bad : bad s₀) (p : α × σ → Prop) :
    Pr{let z ← (simulateQ impl oa).run s₀}[p z ∧ ¬bad z.2] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h =>
    h.2 (forall_mem_support_simulateQ_run_of_bad impl bad h_mono oa h_bad z hz)

/-- Two simulations whose handlers agree on good-to-good steps and keep bad states bad give every
event the same probability away from a bad final state. -/
theorem prEvent_simulateQ_run_and_not_bad_eq
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) (p : α × σ → Prop) :
    Pr{let z ← (simulateQ impl₁ oa).run s₀}[p z ∧ ¬bad z.2] =
      Pr{let z ← (simulateQ impl₂ oa).run s₀}[p z ∧ ¬bad z.2] := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure a => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind t k ih =>
    by_cases hb : bad s₀
    · rw [prEvent_simulateQ_run_and_not_bad_eq_zero impl₁ bad h_mono₁ _ hb,
        prEvent_simulateQ_run_and_not_bad_eq_zero impl₂ bad h_mono₂ _ hb]
    · let : MeasurableSpace (spec.Range t × σ) := ⊤
      have hrestrict : 𝒟[(impl₁ t).run s₀].restrict {us | ¬bad us.2} =
          𝒟[(impl₂ t).run s₀].restrict {us | ¬bad us.2} := by
        ext A hA
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
        simpa only [prEvent_eq_evalDist_of_discrete, Set.ofPred_and, Set.ofPred_mem_eq] using
          h_agree t s₀ hb (· ∈ A)
      -- the continuation reaches the event only from good states, where the steps agree
      have hsupp : (Function.support fun us : spec.Range t × σ =>
          Pr{let z ← (simulateQ impl₂ (k us.1)).run us.2}[p z ∧ ¬bad z.2]) ⊆ {us | ¬bad us.2} :=
        fun us hus hbad =>
          hus (prEvent_simulateQ_run_and_not_bad_eq_zero impl₂ bad h_mono₂ _ hbad p)
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, prEvent_bind_eq_lintegral_of_discrete, ih]
      rw [← setLIntegral_eq_of_support_subset hsupp, hrestrict,
        setLIntegral_eq_of_support_subset hsupp]

/-- Two simulations whose handlers agree on good-to-good steps and keep bad states bad end in a
bad state with the same probability. -/
theorem prEvent_simulateQ_run_bad_eq
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] =
      Pr{let z ← (simulateQ impl₂ oa).run s₀}[bad z.2] := by
  have hcompl (impl : QueryImpl spec (StateT σ (OracleComp spec'))) :
      Pr{let z ← (simulateQ impl oa).run s₀}[bad z.2] =
        1 - Pr{let z ← (simulateQ impl oa).run s₀}[True ∧ ¬bad z.2] := by
    simpa only [not_not, true_and] using
      prEvent_not_eq_one_sub ((simulateQ impl oa).run s₀) fun z => ¬bad z.2
  rw [hcompl, hcompl, prEvent_simulateQ_run_and_not_bad_eq impl₁ impl₂ bad h_agree h_mono₁ h_mono₂
    oa s₀ fun _ => True]

/-- Computations over flagged outputs that give each unflagged output the same mass agree on every
event of unflagged outputs. This supplies the good-to-good agreement of
`prEvent_simulateQ_run_bad_eq` and `measureETVDist_simulateQ_run_le_prEvent_bad` for the flag
`fun p => p.2 = true` from per-output agreement. -/
theorem prEvent_and_not_flag_eq_of_forall_prEvent_eq [∀ t, Finite (spec'.Range t)] {β : Type}
    {mx my : OracleComp spec' (β × σ × Bool)}
    (h : ∀ b s, Pr{let z ← mx}[z = (b, s, false)] = Pr{let z ← my}[z = (b, s, false)])
    (q : β × σ × Bool → Prop) :
    Pr{let z ← mx}[q z ∧ ¬z.2.2 = true] = Pr{let z ← my}[q z ∧ ¬z.2.2 = true] := by
  classical
  rw [OracleComp.prEvent_eq_tsum_ite, OracleComp.prEvent_eq_tsum_ite]
  refine tsum_congr fun ⟨b, s, f⟩ => ?_
  cases f with
  | false => rw [h]
  | true => simp

/-- Two simulations whose handlers agree on good-to-good steps and keep bad states bad have
output-state pairs within the probability of ending in a bad state in total variation. -/
theorem measureETVDist_simulateQ_run_le_prEvent_bad [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] := by
  simpa only [id_map] using measureETVDist_map_le_prEvent_of_agree ((simulateQ impl₁ oa).run s₀)
    ((simulateQ impl₂ oa).run s₀) id (fun z => bad z.2)
    (prEvent_simulateQ_run_and_not_bad_eq impl₁ impl₂ bad h_agree h_mono₁ h_mono₂ oa s₀)
    (prEvent_simulateQ_run_bad_eq impl₁ impl₂ bad h_agree h_mono₁ h_mono₂ oa s₀).ge

/-- **Identical until bad.** Suppose `impl₁` and `impl₂` give every event the same probability
on steps between good states, and keep bad states bad. Then for every computation `oa` and
starting state `s₀`, the outputs of the two runs are within total variation distance the
probability that the first run ends in a bad state.

Both handlers must keep bad states bad: otherwise one could enter a bad state, diverge, and
return to a good state, giving different outputs with no final bad mass. -/
theorem measureETVDist_simulateQ_run'_le_prEvent_bad [MeasurableSpace α]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] :=
  measureETVDist_map_le_prEvent_of_agree _ _ Prod.fst (fun z => bad z.2)
    (prEvent_simulateQ_run_and_not_bad_eq impl₁ impl₂ bad h_agree h_mono₁ h_mono₂ oa s₀)
    (prEvent_simulateQ_run_bad_eq impl₁ impl₂ bad h_agree h_mono₁ h_mono₂ oa s₀).ge

/-- **Identical until bad** for handlers whose runs coincide off bad input states. -/
theorem measureETVDist_simulateQ_run'_le_prEvent_bad_of_run_eq [MeasurableSpace α]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → (impl₁ t).run s = (impl₂ t).run s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] :=
  measureETVDist_simulateQ_run'_le_prEvent_bad impl₁ impl₂ bad
    (fun t s hs q => by rw [h_agree t s hs]) h_mono₁ h_mono₂ oa s₀

/-- **Identical until bad** for handlers equal in distribution off bad input states. -/
theorem measureETVDist_simulateQ_run'_le_prEvent_bad_of_evalDistEq [MeasurableSpace α]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → (impl₁ t).run s =ᵈ (impl₂ t).run s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] :=
  measureETVDist_simulateQ_run'_le_prEvent_bad impl₁ impl₂ bad
    (fun t s hs _ => (h_agree t s hs).prEvent_eq _) h_mono₁ h_mono₂ oa s₀

/-! ## ε-perturbed identical until bad

The handlers may differ by total variation `ε`, measured in the discrete structure on their
answer-state pairs, on each query in a charged set `S` from a good state, and must coincide on
the other queries from good states. A computation making at most `qS` charged queries then keeps
the two runs within `qS * ε` plus the probability of ending in a bad state. With no bad states,
`measureETVDist_simulateQ_run_le_queryBoundP_mul` gives the bound `qS * ε` alone. -/

section epsilon

variable {κ : Type} {specκ : OracleSpec.{0, 0} κ}

/-- **ε-perturbed identical until bad**, on output-state pairs from any starting state. The
handlers differ by at most `ε` in total variation on each charged query (`S t`) from a good
state, agree on the other queries from good states, and `impl₁` keeps bad states bad. If `oa`
makes at most `qS` charged queries, the two runs are within `qS * ε` plus the probability that the
first run ends in a bad state. -/
theorem measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad
    [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl specκ (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (S : κ → Prop) [DecidablePred S] {ε : ℝ≥0∞}
    (h_step_S : ∀ t, S t → ∀ s, ¬bad s →
      letI : MeasurableSpace (specκ.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε)
    (h_step_nS : ∀ t, ¬S t → ∀ s, ¬bad s → (impl₁ t).run s = (impl₂ t).run s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp specκ α) {qS : ℕ} (h_qb : oa.IsQueryBoundP S qS) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤
      qS * ε + Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] := by
  induction oa using OracleComp.inductionOn generalizing qS s₀ with
  | pure a => simp
  | query_bind t k ih =>
    by_cases hb : bad s₀
    · rw [prEvent_eq_one_of_forall_mem_support _ _ fun z hz =>
        forall_mem_support_simulateQ_run_of_bad impl₁ bad h_mono₁ _ hb z hz]
      exact (measureETVDist_le_one _ _).trans le_add_self
    · rw [isQueryBoundP_query_bind_iff] at h_qb
      obtain ⟨h_can, h_cont⟩ := h_qb
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind]
      let : MeasurableSpace (specκ.Range t × σ) := ⊤
      -- bound the distance of the first steps, plus that of the continuations after `impl₁`
      rw [measureETVDist_comm, prEvent_bind_eq_lintegral_of_discrete]
      refine (measureETVDist_bind_bind_le_add_lintegral _ _ _ _ .of_discrete .of_discrete
        (fun us => ((if S t then qS - 1 else qS : ℕ) : ℝ≥0∞) * ε +
          Pr{let z ← (simulateQ impl₁ (k us.1)).run us.2}[bad z.2])
        (.of_forall fun us => (measureETVDist_comm _ _).trans_le
          (ih us.1 (h_cont us.1) us.2))).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, ← add_assoc]
      gcongr
      split_ifs with hS
      · have hq : ((qS - 1 : ℕ) : ℝ≥0∞) + 1 = qS :=
          mod_cast Nat.sub_add_cancel (h_can.resolve_left (not_not.2 hS))
        rw [← hq, add_mul, one_mul, add_comm, measureETVDist_comm]
        gcongr
        exact h_step_S t hS s₀ hb
      · rw [h_step_nS t hS s₀ hb, measureETVDist_self, zero_add]

/-- **ε-perturbed identical until bad**, on outputs. -/
theorem measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad [MeasurableSpace α]
    (impl₁ impl₂ : QueryImpl specκ (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (S : κ → Prop) [DecidablePred S] {ε : ℝ≥0∞}
    (h_step_S : ∀ t, S t → ∀ s, ¬bad s →
      letI : MeasurableSpace (specκ.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε)
    (h_step_nS : ∀ t, ¬S t → ∀ s, ¬bad s → (impl₁ t).run s = (impl₂ t).run s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp specκ α) {qS : ℕ} (h_qb : oa.IsQueryBoundP S qS) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      qS * ε + Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] := by
  let : MeasurableSpace (α × σ) := ⊤
  exact (measureETVDist_map_le _ _ Prod.fst Measurable.of_discrete).trans
    (measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad impl₁ impl₂ bad S
      h_step_S h_step_nS h_mono₁ oa h_qb s₀)

/-- **Query-bounded total-variation budget.** Handlers that differ by `ε` on each charged query
and coincide on the others keep the runs of a computation making at most `qS` charged queries
within `qS * ε`. -/
theorem measureETVDist_simulateQ_run_le_queryBoundP_mul [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl specκ (StateT σ (OracleComp spec')))
    (S : κ → Prop) [DecidablePred S] {ε : ℝ≥0∞}
    (h_step_S : ∀ t, S t → ∀ s,
      letI : MeasurableSpace (specκ.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε)
    (h_step_nS : ∀ t, ¬S t → ∀ s, (impl₁ t).run s = (impl₂ t).run s)
    (oa : OracleComp specκ α) {qS : ℕ} (h_qb : oa.IsQueryBoundP S qS) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤ qS * ε := by
  have h := measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad impl₁ impl₂
    (fun _ => False) S (fun t hS s _ => h_step_S t hS s) (fun t hS s _ => h_step_nS t hS s)
    (fun _ _ h => h.elim) oa h_qb s₀
  rwa [prEvent_eq_zero_of_forall_not _ _ fun _ h => h, add_zero] at h

end epsilon

end OracleComp.ProgramLogic.Relational
