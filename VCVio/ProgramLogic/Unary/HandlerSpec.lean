/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Unary.HoareTriple
public import PolyFun.PFunctor.Free.Measure.Positions
public import PolyFun.PFunctor.Free.WP.StatePullback

/-!
# A stateful handler as a rule for reading queries

A stateful handler `impl : QueryImpl spec (StateT σ (OracleComp spec'))` assigns an expectation to
each query of `spec` in each state: `handlerSpec impl t k s` is the expected value of the
continuation `k` on the answer and next state of `(impl t).run s`. Folding this rule over a
computation gives the expectation of the simulated run (`wpFold_handlerSpec`).

A statement about one computation read by two rules, such as PolyFun's comparison of two rules up
to a stop (`PFunctor.FreeM.wpFold_le_wpFold_add_cursorSumUntil`), then becomes a statement about
its runs under two handlers.

All declarations below are in the namespace `OracleComp.ProgramLogic`.

## Main definitions

* `handlerSpec impl`: the rule of the handler `impl`, a `PFunctor.OpSpec` with values in
  `σ → ℝ≥0∞`.

## Main statements

* `wpFold_handlerSpec`: the fold of `handlerSpec impl` over `oa` from the state `s` is
  `wp ((simulateQ impl oa).run s)`.
* `handlerSpec_monotone`, `handlerSpec_additive`: the rule is monotone and additive in the
  continuation, the hypotheses of PolyFun's sums over positions.
-/

public section

open MeasureTheory OracleSpec OracleComp ENNReal

namespace OracleComp.ProgramLogic

universe u u'

variable {ι : Type u} {spec : OracleSpec.{u, 0} ι} {ι' : Type u'} {spec' : OracleSpec.{u', 0} ι'}
  [AnswerMeasure spec'] {α σ : Type}

/-- The rule by which a stateful handler reads the queries it answers: a query in a state is
worth the expectation of its continuation over the handler's answer and next state. -/
noncomputable def handlerSpec (impl : QueryImpl spec (StateT σ (OracleComp spec'))) :
    PFunctor.OpSpec spec.toPFunctor (σ → ℝ≥0∞) :=
  PFunctor.OpSpec.statePullback (P := spec.toPFunctor) (Q := spec'.toPFunctor) impl
    (@PFunctor.OpSpec.lintegral spec'.toPFunctor (fun _ => ⊤) OracleSpec.AnswerMeasure.toMeasure)

theorem handlerSpec_apply (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (t : ι)
    (k : spec.Range t → σ → ℝ≥0∞) (s : σ) :
    handlerSpec impl t k s = wp ((impl t).run s) fun z => k z.1 z.2 :=
  (wp_eq_wpFold _ _ _).symm

/-- Folding a handler's rule over a computation is the expectation of the simulated run. -/
theorem wpFold_handlerSpec (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (oa : OracleComp spec α) (post : α → σ → ℝ≥0∞) (s : σ) :
    PFunctor.FreeM.wpFold (handlerSpec impl) oa post s =
      wp ((simulateQ impl oa).run s) fun z => post z.1 z.2 := by
  unfold wp
  rw [wp_eq_wpFold]
  exact (PFunctor.FreeM.wpFold_run_liftM (P := spec.toPFunctor) (Q := spec'.toPFunctor) impl _ oa
    post s).symm

theorem handlerSpec_monotone (impl : QueryImpl spec (StateT σ (OracleComp spec'))) :
    (handlerSpec impl).Monotone := by
  let : ∀ a, MeasurableSpace (spec'.toPFunctor.B a) := fun _ => ⊤
  exact PFunctor.OpSpec.statePullback_monotone _ (PFunctor.OpSpec.lintegral_mono _)

theorem handlerSpec_additive (impl : QueryImpl spec (StateT σ (OracleComp spec'))) :
    (handlerSpec impl).Additive := by
  let : ∀ a, MeasurableSpace (spec'.toPFunctor.B a) := fun _ => ⊤
  have : ∀ a, DiscreteMeasurableSpace (spec'.toPFunctor.B a) := fun _ => ⟨fun _ => trivial⟩
  exact PFunctor.OpSpec.statePullback_additive _ (PFunctor.OpSpec.lintegral_additive _)

/-- A handler's rule reads a constant continuation as that constant. -/
theorem handlerSpec_const (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (t : ι)
    (c : ℝ≥0∞) (s : σ) : handlerSpec impl t (fun _ _ => c) s = c := by
  rw [handlerSpec_apply]
  exact wp_const _ c _

/-- A postcondition at most one has value at most one under a handler's rule. -/
theorem wpFold_handlerSpec_le_one (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (oa : OracleComp spec α) {post : α → σ → ℝ≥0∞} (hpost : ∀ a s, post a s ≤ 1) (s : σ) :
    PFunctor.FreeM.wpFold (handlerSpec impl) oa post s ≤ 1 := by
  rw [wpFold_handlerSpec]
  calc wp ((simulateQ impl oa).run s) (fun z => post z.1 z.2)
      ≤ wp ((simulateQ impl oa).run s) (fun _ => 1) :=
        wp_mono _ fun z : α × σ => hpost z.1 z.2
    _ = 1 := wp_const _ 1 _

end OracleComp.ProgramLogic
