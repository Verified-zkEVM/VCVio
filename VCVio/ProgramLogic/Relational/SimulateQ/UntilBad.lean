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
public import VCVio.ProgramLogic.Unary.HandlerSpec

/-!
# Identical until bad for `simulateQ`

This file proves the fundamental lemma of game playing for two stateful oracle handlers. A
predicate `bad` on the shared state type marks the bad states. Suppose the handlers `impl₁` and
`impl₂`

* give every event the same probability on steps that start and end in a good state, and
* keep bad states bad: every step from a bad state ends in a bad state.

Then the two runs of any computation from the same starting state give every event the same
probability jointly with a good final state. Their outputs are within total variation distance
`Pr[bad]`, the probability that the first run ends in a bad state. For the distance it is enough
that `impl₁` keeps bad states bad: from a good state both handlers enter a bad state with the
same probability, and the first then stays there.

The handlers must agree only on good-to-good steps. They may differ on the step that enters a
bad state, as when the step that sets a bad flag also answers differently. Agreement from every
good starting state, as equal one-step runs or as equal one-step distributions, is a special case.

The ε-perturbed version lets the handlers differ by total variation at most `ε` on each query in
a set `S` of charged queries from a good state, and asks them to agree on the other queries. A
computation that makes at most `qS` charged queries then has runs within `qS * ε + Pr[bad]`.

The ε-perturbed version is a case of a comparison with no query budget. If the handlers are
within total variation `ε t s` on each query `t` from each good state `s`, the two runs are within
`Pr[bad]` plus the expected sum of `ε` over the queries that the first run answers before its
state turns bad. That sum is PolyFun's sum over the positions of the computation,
`PFunctor.FreeM.cursorSumUntil`, read by the rule of the first handler (`handlerSpec impl₁`).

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
* `measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad`: two handlers within `ε t s`
  on each query from each good state have runs within the sum of `ε` over the positions before a
  bad state, plus `Pr[bad]`.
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

/-! ## Two handlers up to a bad state, as a sum over positions

Read one computation by the rules of two handlers (`handlerSpec`). PolyFun's comparison of two
rules up to a stop (`PFunctor.FreeM.wpFold_le_wpFold_add_cursorSumUntil`) bounds the second
reading by the first plus a sum over positions: each query that the first run answers from a good
state contributes what the two handlers differ by there. The statements of the next section charge
a fixed `ε` at the queries of a set `S`, and bound the sum under a budget on those queries. -/

/-- A postcondition at most one gains at most the total variation between two computations. -/
private theorem wp_le_wp_add_of_measureETVDist_le {X : Type} (m₁ m₂ : OracleComp spec' X) {ε : ℝ≥0∞}
    (h : letI : MeasurableSpace X := ⊤
      measureETVDist m₁ m₂ ≤ ε) (k : X → ℝ≥0∞) (hk : ∀ z, k z ≤ 1) :
    wp m₂ k ≤ wp m₁ k + ε := by
  let : MeasurableSpace X := ⊤
  unfold wp
  rw [wp_eq_lintegral _ _ Measurable.of_discrete, wp_eq_lintegral _ _ Measurable.of_discrete]
  refine (Measure.lintegral_le_add_statEDist _ _ _ Measurable.of_discrete hk).trans
    (add_le_add_right ?_ _)
  rw [Measure.statEDist_comm]
  exact h

/-- **Two handlers, up to a bad state.** At each query `t` from each good state `s`, suppose a
postcondition at most one is worth, under the second handler, at most `ε t s` more than under the
first handler when the first sees one on bad next states. If the first handler keeps bad states
bad, the two runs of a computation are within the expected sum of `ε` over the queries the first
run makes before its state turns bad, plus the probability that the first run ends in a bad
state. -/
theorem measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad_of_wp_le
    [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    [DecidablePred bad] (ε : ι → σ → ℝ≥0∞)
    (h_step : ∀ t s, ¬bad s → ∀ k : spec.Range t × σ → ℝ≥0∞, (∀ z, k z ≤ 1) →
      wp ((impl₂ t).run s) k ≤
        wp ((impl₁ t).run s) (fun z => if bad z.2 then 1 else k z) + ε t s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤
      PFunctor.FreeM.cursorSumUntil (handlerSpec impl₁) oa (fun _ s => decide (bad s))
        (fun cursor => PFunctor.FreeM.headCharge ε cursor.residual) (fun _ _ => 0) s₀ +
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] := by
  classical
  set slack := PFunctor.FreeM.cursorSumUntil (handlerSpec impl₁) oa (fun _ s => decide (bad s))
    (fun cursor => PFunctor.FreeM.headCharge ε cursor.residual) (fun _ _ => 0) s₀ with hslack
  -- every event is at most `slack + Pr[bad]` more likely in the second run
  have key : ∀ p : α × σ → Prop, Pr{let z ← (simulateQ impl₂ oa).run s₀}[p z] ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[p z] +
        (slack + Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2]) := by
    intro p
    have hpost : ∀ (a : α) (s : σ), (if p (a, s) then (1 : ℝ≥0∞) else 0) ≤ 1 := fun a s => by
      split_ifs <;> simp
    have hcmp := PFunctor.FreeM.wpFold_le_wpFold_add_cursorSumUntil
      (handlerSpec_monotone impl₁) (handlerSpec_additive impl₁) (handlerSpec impl₂)
      (fun a s => if p (a, s) then (1 : ℝ≥0∞) else 0) oa (fun _ s => decide (bad s))
      (fun cursor => PFunctor.FreeM.headCharge ε cursor.residual) (fun _ _ => 1)
      (fun t next _ s hs => by
        have h := h_step t s (of_decide_eq_false hs) (fun z => PFunctor.FreeM.wpFold
          (handlerSpec impl₂) (next z.1) (fun a s => if p (a, s) then (1 : ℝ≥0∞) else 0) z.2)
          fun z => wpFold_handlerSpec_le_one impl₂ (next z.1) hpost z.2
        rw [handlerSpec_apply, handlerSpec_apply]
        change _ ≤ _ + ε t s
        simpa only [decide_eq_true_eq] using h)
      s₀ fun _ => wpFold_handlerSpec_le_one impl₂ oa hpost s₀
    rw [PFunctor.FreeM.cursorSumUntil_eq_add (handlerSpec_additive impl₁), wpFold_handlerSpec,
      wpFold_handlerSpec, ← prEvent_eq_wp_indicator, ← prEvent_eq_wp_indicator] at hcmp
    refine hcmp.trans (add_le_add_right (add_le_add_right ?_ _) _)
    refine (PFunctor.FreeM.cursorSumUntil_const_le_wpFold (handlerSpec_monotone impl₁)
      (fun s => decide (bad s)) 1 (fun t k s hs hk => ?_) oa s₀).trans_eq ?_
    · rw [handlerSpec_apply, ← prEvent_eq_one_of_forall_mem_support _ _
        (h_mono₁ t s (of_decide_eq_true hs)), prEvent_eq_wp_indicator]
      refine wp_mono _ fun z => ?_
      split_ifs with hz
      · exact hk z.1 z.2 (decide_eq_true hz)
      · exact zero_le
    · rw [wpFold_handlerSpec, prEvent_eq_wp_indicator]
      simp
  refine iSup_le fun A => ?_
  have hA (impl : QueryImpl spec (StateT σ (OracleComp spec'))) :
      𝒟[(simulateQ impl oa).run s₀] A.val = Pr{let z ← (simulateQ impl oa).run s₀}[z ∈ A.val] := by
    have h := prEvent_eq_evalDist ((simulateQ impl oa).run s₀) (· ∈ A.val) A.property.mem
    rw [Set.ofPred_mem_eq] at h
    exact h.symm
  rw [hA impl₁, hA impl₂]
  refine ENNReal.absDiff_le_iff.2 ⟨?_, key _⟩
  have hc := key fun z => ¬z ∈ A.val
  rw [prEvent_not_eq_one_sub, prEvent_not_eq_one_sub] at hc
  have hfin : 1 - Pr{let z ← (simulateQ impl₁ oa).run s₀}[z ∈ A.val] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  calc Pr{let z ← (simulateQ impl₁ oa).run s₀}[z ∈ A.val] +
        (1 - Pr{let z ← (simulateQ impl₁ oa).run s₀}[z ∈ A.val]) = 1 :=
        add_tsub_cancel_of_le (prEvent_le_one _)
    _ = Pr{let z ← (simulateQ impl₂ oa).run s₀}[z ∈ A.val] +
        (1 - Pr{let z ← (simulateQ impl₂ oa).run s₀}[z ∈ A.val]) :=
        (add_tsub_cancel_of_le (prEvent_le_one _)).symm
    _ ≤ Pr{let z ← (simulateQ impl₂ oa).run s₀}[z ∈ A.val] +
        (1 - Pr{let z ← (simulateQ impl₁ oa).run s₀}[z ∈ A.val] +
          (slack + Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2])) :=
        add_le_add_right hc _
    _ = _ := by ring

/-- **Two handlers within total variation, up to a bad state.** If the handlers are within total
variation `ε t s` on each query `t` from each good state `s`, and the first keeps bad states bad,
then the two runs of a computation are within the expected sum of `ε` over the queries the first
run makes before its state turns bad, plus the probability that the first run ends in a bad
state. -/
theorem measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    [DecidablePred bad] (ε : ι → σ → ℝ≥0∞)
    (h_step : ∀ t s, ¬bad s →
      letI : MeasurableSpace (spec.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε t s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤
      PFunctor.FreeM.cursorSumUntil (handlerSpec impl₁) oa (fun _ s => decide (bad s))
        (fun cursor => PFunctor.FreeM.headCharge ε cursor.residual) (fun _ _ => 0) s₀ +
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] :=
  measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad_of_wp_le impl₁ impl₂ bad ε
    (fun t s hs k hk => (wp_le_wp_add_of_measureETVDist_le _ _ (h_step t s hs) k hk).trans
      (add_le_add_left (wp_mono _ fun z => by split_ifs <;> [exact hk z; exact le_rfl]) _))
    h_mono₁ oa s₀

/-! ## Identical until bad

Handlers that give every event the same probability on steps between good states differ by nothing
at any position before a bad state, so the sum over positions vanishes. -/

/-- Two computations that give every event the same probability away from `bad` give the same
expectation to a postcondition that is one on `bad`. -/
private theorem wp_ite_eq_of_prEvent_and_not_eq {X : Type} (m₁ m₂ : OracleComp spec' X)
    (bad : X → Prop) [DecidablePred bad]
    (h : ∀ q : X → Prop, Pr{let z ← m₁}[q z ∧ ¬bad z] = Pr{let z ← m₂}[q z ∧ ¬bad z])
    (k : X → ℝ≥0∞) :
    wp m₁ (fun z => if bad z then 1 else k z) = wp m₂ (fun z => if bad z then 1 else k z) := by
  let : MeasurableSpace X := ⊤
  have hres : (𝒟[m₁]).restrict {z | ¬bad z} = (𝒟[m₂]).restrict {z | ¬bad z} := by
    refine Measure.ext fun B _ => ?_
    rw [Measure.restrict_apply MeasurableSet.of_discrete,
      Measure.restrict_apply MeasurableSet.of_discrete]
    have h₁ := prEvent_eq_evalDist m₁ (fun z => z ∈ B ∧ ¬bad z) Measurable.of_discrete
    have h₂ := prEvent_eq_evalDist m₂ (fun z => z ∈ B ∧ ¬bad z) Measurable.of_discrete
    exact h₁.symm.trans ((h (· ∈ B)).trans h₂)
  have hval : ∀ m : OracleComp spec' X, wp m (fun z => if bad z then 1 else k z) =
      ∫⁻ z, (if bad z then 1 else k z) ∂(𝒟[m]).restrict {z | ¬bad z} +
        (1 - (𝒟[m]).restrict {z | ¬bad z} Set.univ) := by
    intro m
    unfold wp
    rw [wp_eq_lintegral _ _ Measurable.of_discrete,
      ← lintegral_add_compl _ (MeasurableSet.of_discrete : MeasurableSet {z | ¬bad z})]
    congr 1
    rw [setLIntegral_congr_fun (g := fun _ => 1) MeasurableSet.of_discrete
        (fun z hz => ite_eq_left (not_not.1 hz)),
      setLIntegral_one, prob_compl_eq_one_sub MeasurableSet.of_discrete,
      Measure.restrict_apply_univ]
  rw [hval m₁, hval m₂, hres]

/-- Two simulations whose handlers agree on good-to-good steps, the first of which keeps bad
states bad, have output-state pairs within the probability that the first ends in a bad state, in
total variation. This is the comparison up to a bad state with no slack. -/
theorem measureETVDist_simulateQ_run_le_prEvent_bad [MeasurableSpace (α × σ)]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] := by
  classical
  refine (measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad_of_wp_le impl₁ impl₂
    bad (fun _ _ => 0) (fun t s hs k hk => ?_) h_mono₁ oa s₀).trans_eq ?_
  · rw [add_zero, wp_ite_eq_of_prEvent_and_not_eq _ _ (fun z : spec.Range t × σ => bad z.2)
      (h_agree t s hs)]
    exact wp_mono _ fun z => by split_ifs <;> [exact hk z; exact le_rfl]
  · rw [PFunctor.FreeM.cursorSumUntil_eq_zero (fun t s => handlerSpec_const impl₁ t 0 s) oa _ _ _
      (fun cursor s => by cases cursor.residual <;> rfl) (fun _ _ => rfl) s₀, zero_add]

/-- **Identical until bad.** Suppose `impl₁` and `impl₂` give every event the same probability
on steps between good states, and `impl₁` keeps bad states bad. Then for every computation `oa`
and starting state `s₀`, the outputs of the two runs are within total variation distance the
probability that the first run ends in a bad state.

The second handler may leave a bad state. From a good state the two handlers enter a bad state
with the same probability, and the first then stays bad, so the bound already counts every run on
which they can differ. The first handler must keep bad states bad: otherwise it could enter a bad
state, diverge from the second, and return to a good state with no final bad mass. -/
theorem measureETVDist_simulateQ_run'_le_prEvent_bad [MeasurableSpace α]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] := by
  let : MeasurableSpace (α × σ) := ⊤
  exact (measureETVDist_map_le _ _ Prod.fst Measurable.of_discrete).trans
    (measureETVDist_simulateQ_run_le_prEvent_bad impl₁ impl₂ bad h_agree h_mono₁ oa s₀)

/-- **Identical until bad** for handlers whose runs coincide off bad input states. -/
theorem measureETVDist_simulateQ_run'_le_prEvent_bad_of_run_eq [MeasurableSpace α]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → (impl₁ t).run s = (impl₂ t).run s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] :=
  measureETVDist_simulateQ_run'_le_prEvent_bad impl₁ impl₂ bad
    (fun t s hs q => by rw [h_agree t s hs]) h_mono₁ oa s₀

/-- **Identical until bad** for handlers equal in distribution off bad input states. -/
theorem measureETVDist_simulateQ_run'_le_prEvent_bad_of_evalDistEq [MeasurableSpace α]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → (impl₁ t).run s =ᵈ (impl₂ t).run s)
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] :=
  measureETVDist_simulateQ_run'_le_prEvent_bad impl₁ impl₂ bad
    (fun t s hs _ => (h_agree t s hs).prEvent_eq _) h_mono₁ oa s₀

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
  classical
  refine (measureETVDist_simulateQ_run_le_cursorSumUntil_add_prEvent_bad impl₁ impl₂ bad
    (fun t _ => if S t then ε else 0) (fun t s hs => ?_) h_mono₁ oa s₀).trans
    (add_le_add_left ?_ _)
  · split_ifs with hS
    · exact h_step_S t hS s hs
    · simp only [h_step_nS t hS s hs, measureETVDist_self, le_refl]
  · refine PFunctor.FreeM.cursorSumUntil_headCharge_le_of_isRollBound (B := ℕ)
      (handlerSpec_monotone impl₁) (fun t qb => ¬S t ∨ 0 < qb)
      (fun t qb => if S t then qb - 1 else qb) (fun s => decide (bad s))
      (fun t _ => if S t then ε else 0) (fun (qb : ℕ) _ => (qb : ℝ≥0∞) * ε)
      (fun t qb s hcan _ => ?_) oa qS ((isQueryBoundP_def S oa qS).1 h_qb) s₀
    rw [handlerSpec_const]
    split_ifs with hS
    · obtain ⟨qb, rfl⟩ : ∃ qb', qb = qb' + 1 :=
        ⟨qb - 1, (Nat.sub_add_cancel (hcan.resolve_left (not_not.2 hS))).symm⟩
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    · rw [zero_add]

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
