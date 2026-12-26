/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import PolyFun.PFunctor.Handler.Stateful.Relational.Measure
public import VCVio.EvalDist.MeasureTVDist.Event
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.ProgramLogic.Relational.SimulateQ.Coupling

/-!
# Couplings of two `simulateQ` runs up to a bad event

Two stateful handlers `impl₁` and `impl₂` answer the queries of the same `spec`, each with its own
state type. A state relation `R_state` and a predicate `bad` on the first state describe a
simulation that may break once `bad` holds. Suppose that from related states whose first state is
not bad, one query to each handler can be coupled so that the first state becomes bad, or the
answers are equal and the new states are related. Suppose also that `impl₁` keeps bad states bad.
Then the runs of every computation from related states, or from a bad first state, can be coupled
so that the first run ends in a bad state, or both runs return the same value in related states.

This is the relational rule of `relTriple_simulateQ_run` with the bad event added. It is PolyFun's
coupling rule `PFunctor.Handler.Stateful.relWP_run_until_bad_of_lossless` read for `simulateQ`,
whose runs are the runs of the handler `QueryImpl.toHandler`. Oracle computations never fail, so
the mass hypotheses of the PolyFun rule hold.

The coupling bounds the probability of an event of the output in one run by its probability in the
other run plus the probability that the first run ends in a bad state. For handlers with the same
target monad, the outputs of the two runs are within that probability in total variation.

All declarations below are in the namespace `OracleComp.ProgramLogic.Relational`.

## Main statements

* `relTriple_simulateQ_run_until_bad`: per-query couplings up to the bad event, and a first handler
  that keeps bad states bad, give a coupling of the two runs up to the bad event.
* `prEvent_simulateQ_run_le_add_prEvent_bad`, `prEvent_simulateQ_run_right_le_add_prEvent_bad`:
  the probability of an event of the output in one run is at most its probability in the other run
  plus the probability that the first run ends in a bad state.
* `measureETVDist_simulateQ_run'_le_prEvent_bad_of_relTriple`: the outputs of the two runs are
  within the probability that the first run ends in a bad state in total variation.
* `prEvent_and_not_le_of_relTriple`, `measureETVDist_map_le_prEvent_of_relTriple`: the event
  transfer and the distance bound for any coupling up to a bad event of the first computation.
-/

public section

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

universe u u₁ u₂ u'

namespace OracleComp.ProgramLogic.Relational

variable {ι : Type u} {spec : OracleSpec ι} {α : Type}

section coupling

variable {ι₁ : Type u₁} {ι₂ : Type u₂}
  {spec₁ : OracleSpec.{u₁, 0} ι₁} {spec₂ : OracleSpec.{u₂, 0} ι₂}
  [AnswerMeasure spec₁] [AnswerMeasure spec₂]
  [∀ t, Countable (spec₁.Range t)] [∀ t, Countable (spec₂.Range t)]

/-- **Coupling of two `simulateQ` runs up to a bad event.** Consider each query from related
states whose first state is not bad. Suppose that each such query to the two handlers is coupled so
that the first state becomes bad, or the answers are equal in related states. Suppose also that
`impl₁` keeps bad states bad. Then the runs of `oa` from related states, or from a bad first state,
are coupled so that the first run ends in a bad state, or both return the same value in related
states.

This instantiates PolyFun's `PFunctor.Handler.Stateful.relWP_run_until_bad_of_lossless` at the
handlers `impl₁.toHandler` and `impl₂.toHandler`. Its mass hypotheses hold because oracle
computations never fail. `h_mono` asks for bad states on the support, which implies PolyFun's
almost-sure form. With `bad` everywhere false it gives `relTriple_simulateQ_run`. -/
theorem relTriple_simulateQ_run_until_bad {σ₁ σ₂ : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec₁)))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec₂)))
    (R_state : σ₁ → σ₂ → Prop) (bad : σ₁ → Prop) (oa : OracleComp spec α)
    (himpl : ∀ (t : spec.Domain) (s₁ : σ₁) (s₂ : σ₂), R_state s₁ s₂ → ¬bad s₁ →
      RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
        (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R_state p₁.2 p₂.2)))
    (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (s₁ : σ₁) (s₂ : σ₂) (hs : bad s₁ ∨ R_state s₁ s₂) :
    RelTriple ((simulateQ impl₁ oa).run s₁) ((simulateQ impl₂ oa).run s₂)
      (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R_state p₁.2 p₂.2)) :=
  relTriple_iff_relWP.2 <|
    PFunctor.Handler.Stateful.relWP_run_until_bad_of_lossless impl₁.toHandler impl₂.toHandler
      R_state bad (fun t s₁ s₂ hR hb => relTriple_iff_relWP.1 (himpl t s₁ s₂ hR hb))
      (fun _ _ _ => prFail_eq_zero _)
      (fun t s hb => (ae_mem_support ((impl₁ t).run s)).mono fun z hz => h_mono t s hb z hz)
      (fun _ _ => prFail_eq_zero _) oa s₁ s₂ hs

/-- **Event bound up to a bad event, first run.** Under the hypotheses of
`relTriple_simulateQ_run_until_bad`, the probability of an event `E` of the output of the first
run is at most its probability for the second run plus the probability that the first run ends in
a bad state. This instantiates PolyFun's `PFunctor.Handler.Stateful.prEvent_run_le_add_prEvent_bad`.
-/
theorem prEvent_simulateQ_run_le_add_prEvent_bad {σ₁ σ₂ : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec₁)))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec₂)))
    (R_state : σ₁ → σ₂ → Prop) (bad : σ₁ → Prop) (oa : OracleComp spec α)
    (himpl : ∀ (t : spec.Domain) (s₁ : σ₁) (s₂ : σ₂), R_state s₁ s₂ → ¬bad s₁ →
      RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
        (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R_state p₁.2 p₂.2)))
    (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (s₁ : σ₁) (s₂ : σ₂) (hs : bad s₁ ∨ R_state s₁ s₂) (E : α → Prop) :
    Pr{let z ← (simulateQ impl₁ oa).run s₁}[E z.1] ≤
      Pr{let z ← (simulateQ impl₂ oa).run s₂}[E z.1] +
        Pr{let z ← (simulateQ impl₁ oa).run s₁}[bad z.2] :=
  PFunctor.Handler.Stateful.prEvent_run_le_add_prEvent_bad impl₁.toHandler impl₂.toHandler
    R_state bad (fun t s₁ s₂ hR hb => relTriple_iff_relWP.1 (himpl t s₁ s₂ hR hb))
    (fun _ _ _ => prFail_eq_zero _)
    (fun t s hb => (ae_mem_support ((impl₁ t).run s)).mono fun z hz => h_mono t s hb z hz)
    (fun _ _ => prFail_eq_zero _) E oa s₁ s₂ hs

/-- **Event bound up to a bad event, second run.** Under the hypotheses of
`relTriple_simulateQ_run_until_bad`, the probability of an event `E` of the output of the second
run is at most its probability for the first run plus the probability that the first run ends in
a bad state. This instantiates PolyFun's
`PFunctor.Handler.Stateful.prEvent_run_right_le_add_prEvent_bad`. -/
theorem prEvent_simulateQ_run_right_le_add_prEvent_bad {σ₁ σ₂ : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec₁)))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec₂)))
    (R_state : σ₁ → σ₂ → Prop) (bad : σ₁ → Prop) (oa : OracleComp spec α)
    (himpl : ∀ (t : spec.Domain) (s₁ : σ₁) (s₂ : σ₂), R_state s₁ s₂ → ¬bad s₁ →
      RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
        (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R_state p₁.2 p₂.2)))
    (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (s₁ : σ₁) (s₂ : σ₂) (hs : bad s₁ ∨ R_state s₁ s₂) (E : α → Prop) :
    Pr{let z ← (simulateQ impl₂ oa).run s₂}[E z.1] ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₁}[E z.1] +
        Pr{let z ← (simulateQ impl₁ oa).run s₁}[bad z.2] :=
  PFunctor.Handler.Stateful.prEvent_run_right_le_add_prEvent_bad impl₁.toHandler
    impl₂.toHandler R_state bad (fun t s₁ s₂ hR hb => relTriple_iff_relWP.1 (himpl t s₁ s₂ hR hb))
    (fun _ _ _ => prFail_eq_zero _)
    (fun t s hb => (ae_mem_support ((impl₁ t).run s)).mono fun z hz => h_mono t s hb z hz)
    (fun _ _ => prFail_eq_zero _) E oa s₁ s₂ hs

/-- **Event transfer outside a bad event.** Suppose `oa` and `ob` are coupled so that `bad a`
holds or `E a` implies `E' b`. Then the probability of `E` outside the bad event in `oa` is at
most the probability of `E'` in `ob`. -/
theorem prEvent_and_not_le_of_relTriple {β : Type}
    (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β) (bad E : α → Prop) (E' : β → Prop)
    (h : RelTriple oa ob (fun a b => bad a ∨ (E a → E' b))) :
    Pr{let a ← oa}[E a ∧ ¬bad a] ≤ Pr{let b ← ob}[E' b] :=
  prEvent_le_of_relTriple h fun _ _ hR hE => hR.resolve_left hE.2 hE.1

end coupling

section distance

variable {ι' : Type u'} {spec' : OracleSpec.{u', 0} ι'} [AnswerMeasure spec']
  [∀ t, Countable (spec'.Range t)]

/-- **Total variation up to a bad event.** Let both handlers run in `OracleComp spec'`, under the
hypotheses of `relTriple_simulateQ_run_until_bad`. Then the outputs of the two runs are within the
probability that the first run ends in a bad state in total variation. The bound follows from the
two event bounds `prEvent_simulateQ_run_le_add_prEvent_bad` and
`prEvent_simulateQ_run_right_le_add_prEvent_bad`, applied to every measurable set of outputs. -/
theorem measureETVDist_simulateQ_run'_le_prEvent_bad_of_relTriple [MeasurableSpace α]
    {σ₁ σ₂ : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec')))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec')))
    (R_state : σ₁ → σ₂ → Prop) (bad : σ₁ → Prop) (oa : OracleComp spec α)
    (himpl : ∀ (t : spec.Domain) (s₁ : σ₁) (s₂ : σ₂), R_state s₁ s₂ → ¬bad s₁ →
      RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
        (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R_state p₁.2 p₂.2)))
    (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (s₁ : σ₁) (s₂ : σ₂) (hs : bad s₁ ∨ R_state s₁ s₂) :
    measureETVDist ((simulateQ impl₁ oa).run' s₁) ((simulateQ impl₂ oa).run' s₂) ≤
      Pr{let z ← (simulateQ impl₁ oa).run s₁}[bad z.2] := by
  refine iSup_le fun A => ?_
  have hA {σ : Type} (mz : OracleComp spec' (α × σ)) :
      𝒟[Prod.fst <$> mz] A.val = Pr{let z ← mz}[z.1 ∈ A.val] := by
    have h := prEvent_eq_evalDist (Prod.fst <$> mz) (· ∈ A.val) A.property.mem
    rw [Set.ofPred_mem_eq] at h
    rw [← h, prEvent_map]
  rw [StateT.run'_eq, StateT.run'_eq, hA, hA]
  exact ENNReal.absDiff_le_iff.2
    ⟨prEvent_simulateQ_run_le_add_prEvent_bad impl₁ impl₂ R_state bad oa himpl h_mono s₁ s₂ hs
      (· ∈ A.val),
    prEvent_simulateQ_run_right_le_add_prEvent_bad impl₁ impl₂ R_state bad oa himpl h_mono s₁ s₂
      hs (· ∈ A.val)⟩

/-- **Total variation up to a bad event, from a coupling.** If `oa` and `ob` are coupled so that
`bad a` holds or `f a = g b`, then `f <$> oa` and `g <$> ob` are within the probability of `bad`
in `oa` in total variation. -/
theorem measureETVDist_map_le_prEvent_of_relTriple {β γ : Type} [MeasurableSpace γ]
    (oa : OracleComp spec' α) (ob : OracleComp spec' β) (f : α → γ) (g : β → γ)
    (bad : α → Prop) (h : RelTriple oa ob (fun a b => bad a ∨ f a = g b)) :
    measureETVDist (f <$> oa) (g <$> ob) ≤ Pr{let a ← oa}[bad a] := by
  refine iSup_le fun A => ?_
  have hA {δ : Type} (mz : OracleComp spec' δ) (k : δ → γ) :
      𝒟[k <$> mz] A.val = Pr{let z ← mz}[k z ∈ A.val] := by
    have h := prEvent_eq_evalDist (k <$> mz) (· ∈ A.val) A.property.mem
    rw [Set.ofPred_mem_eq] at h
    rw [← h, prEvent_map]
  rw [hA, hA]
  refine ENNReal.absDiff_le_iff.2 ⟨?_, ?_⟩
  · calc Pr{let a ← oa}[f a ∈ A.val]
        ≤ Pr{let a ← oa}[(f a ∈ A.val ∧ ¬bad a) ∨ bad a] :=
          prEvent_mono _ _ _ fun a ha => (em (bad a)).elim Or.inr fun hb => Or.inl ⟨ha, hb⟩
      _ ≤ Pr{let a ← oa}[f a ∈ A.val ∧ ¬bad a] + Pr{let a ← oa}[bad a] := prEvent_or_le _ _ _
      _ ≤ Pr{let b ← ob}[g b ∈ A.val] + Pr{let a ← oa}[bad a] := by
          gcongr
          exact prEvent_and_not_le_of_relTriple oa ob bad (f · ∈ A.val) (g · ∈ A.val)
            (relTriple_post_mono h fun a b hR =>
              hR.imp_right fun (he : f a = g b) (hf : f a ∈ A.val) => he ▸ hf)
  · calc Pr{let b ← ob}[g b ∈ A.val]
        ≤ Pr{let a ← oa}[f a ∈ A.val ∨ bad a] :=
          prEvent_le_of_relTriple (relTriple_symm h) fun _ _ hR hg =>
            hR.elim Or.inr fun he => Or.inl (he ▸ hg)
      _ ≤ Pr{let a ← oa}[f a ∈ A.val] + Pr{let a ← oa}[bad a] := prEvent_or_le _ _ _

end distance

end OracleComp.ProgramLogic.Relational
