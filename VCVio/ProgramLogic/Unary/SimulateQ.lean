/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.ProgramLogic.Unary.HoareTriple
import PolyFun.PFunctor.Free.WP.Upstream
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.Coercions.SubSpec.Measure
public import ToMathlib.MeasureTheory.Measure.UniformTable

/-!
# Expectations under oracle simulation and lifting

A simulation computes the expectation of a postcondition by folding the handler's query
expectations over the source program. The source needs no answer measure for this fold.
If each query keeps its answer distribution, the simulation also preserves the original
expectation. This applies in particular to lifting along a measure-preserving inclusion.

## Main statements

* `OracleComp.ProgramLogic.wp_simulateQ` and `OracleComp.ProgramLogic.wp_simulateQ_run`:
  fold the handler's expectations, retaining the final state in the second equation.
* `OracleComp.ProgramLogic.wp_simulateQ_of_evalDistEq`: query-wise equality in law preserves
  expectations even when the source and target specifications differ.
* `OracleComp.ProgramLogic.wp_simulateQ_eq`: if the handler `impl` answers each query `t` with
  the distribution of `query t`, then `wp (simulateQ impl oa) post = wp oa post`.
* `OracleComp.ProgramLogic.wp_simulateQ_run'_eq`: the same for a handler with state, from any
  initial state, after the final state is discarded.
* `OracleComp.ProgramLogic.wp_liftComp_of_evalDistEq`: lifting from `spec` to `superSpec` keeps
  `wp` when each lifted query has, in `superSpec`, the answer distribution it has in `spec`.
* `OracleComp.ProgramLogic.wp_liftComp`: lifting along a lawful inclusion `spec ˡ⊂ₒ superSpec`
  keeps `wp` when both specifications have uniform answer measures
  (`OracleSpec.UniformAnswerMeasure`).
-/

@[expose] public section

open ENNReal OracleSpec OracleComp MeasureTheory
open scoped OracleComp.Lower OracleSpec.PrimitiveQuery

namespace OracleComp.ProgramLogic

variable {ι : Type*} {spec : OracleSpec ι}
variable {α : Type}

/-- A simulation pulls the target expectation back to a spec on the source queries. -/
theorem wp_simulateQ {ι' : Type*} {target : OracleSpec ι'} [AnswerMeasure target]
    (impl : QueryImpl spec (OracleComp target)) (oa : OracleComp spec α)
    (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (simulateQ impl oa) post epost =
      PFunctor.FreeM.wpFold (P := spec.toPFunctor)
        (fun t k => Std.WP.wp (impl t) k epost) oa post :=
  (PFunctor.FreeM.wpFold_eq_wp_liftM impl.toHandler (fun _ _ => rfl) oa post).symm

/-- A stateful simulation folds the source tree over functions of the current state.
The payoff may inspect the final state, including a log or cache. -/
theorem wp_simulateQ_run {ι' : Type*} {target : OracleSpec ι'} [AnswerMeasure target]
    {σ : Type} (impl : QueryImpl spec (StateT σ (OracleComp target)))
    (oa : OracleComp spec α) (s : σ) (post : α × σ → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp ((simulateQ impl oa).run s) post epost =
      PFunctor.FreeM.wpFold (P := spec.toPFunctor)
        (fun t (k : spec.Range t → σ → ℝ≥0∞) s' =>
          Std.WP.wp ((impl t).run s') (fun z => k z.1 z.2) epost) oa
        (fun a s' => post (a, s')) s := by
  refine (PFunctor.FreeM.wp_run_liftM_eq_wpFold (l := ℝ≥0∞) impl.toHandler oa
    (fun a s' => post (a, s')) s).trans ?_
  apply congrArg (fun Φ : PFunctor.OpSpec spec.toPFunctor (σ → ℝ≥0∞) =>
    PFunctor.FreeM.wpFold Φ oa (fun a s' => post (a, s')) s)
  funext t k s'
  rw [PFunctor.OpSpec.ofHandler_apply, Std.WP.StateT.wp_apply_eq]
  rfl

section answerMeasure

variable [OracleSpec.AnswerMeasure spec]

/-- Query-wise equality in law suffices for expectation transport across interfaces. -/
theorem wp_simulateQ_of_evalDistEq {ι' : Type*} {target : OracleSpec ι'} [AnswerMeasure target]
    (impl : QueryImpl spec (OracleComp target))
    (h : ∀ t, impl t =ᵈ (liftM (spec.query t) : OracleComp spec (spec.Range t)))
    (oa : OracleComp spec α) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (simulateQ impl oa) post epost = Std.WP.wp oa post epost := by
  rw [wp_simulateQ, wp_eq_wpFold]
  congr 1
  funext t k
  let : MeasurableSpace (spec.Range t) := ⊤
  rw [wp_eq_lintegral _ _ Measurable.of_discrete, (h t).evalDist_eq,
    ← wp_eq_lintegral _ _ Measurable.of_discrete epost]
  exact wp_liftM_query t k epost

/-- If every oracle query in `impl` has the same evaluation distribution as the original query,
then `wp` of the simulated computation equals `wp` of the original. -/
@[game_rule] theorem wp_simulateQ_eq
    (impl : QueryImpl spec (OracleComp spec))
    (hImpl : ∀ (t : spec.Domain),
      impl t =ᵈ (liftM (OracleSpec.query t) : OracleComp spec (spec.Range t)))
    (oa : OracleComp spec α) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (simulateQ impl oa) post epost = Std.WP.wp oa post epost :=
  wp_simulateQ_of_evalDistEq impl hImpl oa post epost

/-- Lifting a computation from `spec` to `superSpec` keeps `wp` when each lifted query has, in
`superSpec`, the answer distribution it has in `spec`. -/
theorem wp_liftComp_of_evalDistEq {ι' : Type*} {superSpec : OracleSpec ι'}
    [OracleSpec.AnswerMeasure superSpec]
    [h : spec ⊂ₒ superSpec]
    (hMeasure : ∀ t, (liftM (spec.query t) : OracleComp superSpec (spec.Range t)) =ᵈ
      (liftM (spec.query t) : OracleComp spec (spec.Range t)))
    (mx : OracleComp spec α) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (liftComp mx superSpec) post epost = Std.WP.wp mx post epost :=
  wp_simulateQ_of_evalDistEq (target := superSpec) ⟨fun t => liftM (spec.query t)⟩
    hMeasure mx post epost

end answerMeasure

/-- Lifting along a lawful inclusion `spec ˡ⊂ₒ superSpec` keeps `wp` when both specifications
have uniform answer measures. A lawful inclusion translates the answers of each query by a
bijection, which keeps the uniform distribution. -/
@[game_rule] theorem wp_liftComp [OracleSpec.UniformAnswerMeasure spec]
    {ι' : Type*} {superSpec : OracleSpec ι'}
    [OracleSpec.UniformAnswerMeasure superSpec] [spec ⊂ₒ superSpec] [spec ˡ⊂ₒ superSpec]
    (mx : OracleComp spec α) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (liftComp mx superSpec) post epost = Std.WP.wp mx post epost :=
  wp_liftComp_of_evalDistEq (fun t ↦ evalDistEq_liftM_query_uniform t) mx post epost

section answerMeasure

variable [OracleSpec.AnswerMeasure spec]

/-- If a handler with state `σ` answers each query, from every state, with the distribution of
the query itself, then running `oa` through it from the state `s` and discarding the final state
keeps `wp`. The state type needs no measurable-space instance. -/
@[game_rule] theorem wp_simulateQ_run'_eq {σ : Type}
    (impl : QueryImpl spec (StateT σ (OracleComp spec)))
    (hImpl : ∀ (t : spec.Domain) (s : σ),
      (impl t).run' s =ᵈ (liftM (OracleSpec.query t) : OracleComp spec (spec.Range t)))
    (oa : OracleComp spec α) (s : σ) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp ((simulateQ impl oa).run' s) post epost = Std.WP.wp oa post epost := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_bind', wp_bind]
    simp_rw [ih]
    calc
      _ = Std.WP.wp ((impl t).run' s) (fun u ↦ Std.WP.wp (k u) post epost) epost := by
        simpa only [StateT.run'_eq, Function.comp_def] using
          (wp_map Prod.fst ((impl t).run s) (fun u ↦ Std.WP.wp (k u) post epost) epost).symm
      _ = _ := by
        rw [wp_eq_lintegral _ _ Measurable.of_discrete, (hImpl t s).evalDist_eq,
          ← wp_eq_lintegral _ _ Measurable.of_discrete epost]

end answerMeasure

end OracleComp.ProgramLogic
