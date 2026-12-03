/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Unary.SimulateQ
public import VCVio.ProgramLogic.Unary.WP.LowerSpecs

/-!
# `wp` equations after `simp` normalizes the exception postcondition

The abbreviation `OracleComp.ProgramLogic.wp oa post` is core's `Std.WP.wp oa post epost` at
the exception postcondition `epost = Lean.Order.bot`, and `simp` rewrites that postcondition to
`PUnit.unit`. The `wp` equations of `VCVio.ProgramLogic.Unary.HoareTriple`,
`VCVio.ProgramLogic.Unary.SimulateQ` and `VCVio.ProgramLogic.Unary.WP.LowerSpecs` hold at every
exception postcondition, so `simp only` still rewrites with them afterwards.

Each example fails if one of the equations it names is stated at `Lean.Order.bot` only. The first
example reaches the normalized goal from a goal written with `wp`, and checks with
`wp_pure_bot`, `wp_pure` stated through `wp`, that the goal shape is one such an equation
does not rewrite.
-/

public section

open MeasureTheory OracleComp OracleComp.ProgramLogic
open scoped ENNReal OracleComp.Lower OracleSpec.PrimitiveQuery

namespace VCVioTest.ProgramLogic.WPEquations

variable {ι : Type} {spec : OracleSpec ι} [OracleSpec.AnswerMeasure spec] {α β σ : Type}

/-- `wp_pure` stated through `wp`, at the exception postcondition `Lean.Order.bot`. -/
theorem wp_pure_bot (x : α) (post : α → ℝ≥0∞) :
    wp (pure x : OracleComp spec α) post = post x :=
  wp_pure x post _

/-- `simp` leaves the result of `wp_bind` in the form `Std.WP.wp _ _ Lean.Order.bot`, and its
default lemmas turn that exception postcondition into `PUnit.unit`. `wp_pure_bot` then no longer
rewrites the goal, and `wp_pure` does. -/
example (x : α) (f : α → OracleComp spec β) (post : β → ℝ≥0∞) (c : ℝ≥0∞)
    (h : wp (f x) post = c) :
    wp (pure x >>= f) post = c := by
  simp only [wp_bind, LeanOrder.bot_eq_bot, PUnit.bot_eq]
  fail_if_success simp only [wp_pure_bot]
  simp only [wp_pure]
  exact h

example (c : Prop) [Decidable c] (oa : OracleComp spec α) (f : α → β) (post : β → ℝ≥0∞) :
    Std.WP.wp (oa >>= fun x => if c then pure (f x) else f <$> oa) post PUnit.unit =
      Std.WP.wp oa (fun x => if c then post (f x) else Std.WP.wp oa (post ∘ f) PUnit.unit)
        PUnit.unit := by
  simp only [wp_bind, wp_ite, wp_pure, wp_map]

example (c : Prop) [Decidable c] (oa : c → OracleComp spec α) (ob : ¬c → OracleComp spec α)
    (post : α → ℝ≥0∞) :
    Std.WP.wp (dite c oa ob) post PUnit.unit =
      dite c (fun h => Std.WP.wp (oa h) post PUnit.unit)
        (fun h => Std.WP.wp (ob h) post PUnit.unit) := by
  simp only [wp_dite]

example (oa : OracleComp spec α) (f : α → OracleComp spec β) (g : σ → α → OracleComp spec σ)
    (x : α) (s : σ) (post : List α → ℝ≥0∞) (post' : List β → ℝ≥0∞) (post'' : σ → ℝ≥0∞) :
    Std.WP.wp (oa.replicate 1) post PUnit.unit +
        Std.WP.wp ([x].mapM f) post' PUnit.unit + Std.WP.wp ([x].foldlM g s) post'' PUnit.unit =
      Std.WP.wp oa (fun y => post [y]) PUnit.unit +
        Std.WP.wp (f x) (fun y => post' [y]) PUnit.unit + Std.WP.wp (g s x) post'' PUnit.unit := by
  simp only [wp_replicate_succ, wp_replicate_zero, wp_list_mapM_cons, wp_list_mapM_nil,
    wp_list_foldlM_cons, wp_list_foldlM_nil]

example (oa : OracleComp spec α) (f g : α → ℝ≥0∞) (c : ℝ≥0∞) (s : Finset ℕ)
    (h : ℕ → α → ℝ≥0∞) :
    Std.WP.wp oa (fun x => c * f x + (g x * c + c)) PUnit.unit +
        Std.WP.wp oa (fun x => ∑ i ∈ s, h i x) PUnit.unit =
      c * Std.WP.wp oa f PUnit.unit + (Std.WP.wp oa g PUnit.unit * c + c) +
        ∑ i ∈ s, Std.WP.wp oa (h i) PUnit.unit := by
  simp only [wp_add, wp_mul_const, wp_const_mul, wp_const, wp_finsetSum]

example (t : spec.Domain) (post : spec.Range t → ℝ≥0∞) :
    Std.WP.wp (query t : OracleComp spec (spec.Range t)) post PUnit.unit =
      ∫⁻ u, post u ∂OracleSpec.AnswerMeasure.toMeasure t := by
  simp only [wp_query]

example (t : spec.Domain) (post : spec.Range t → ℝ≥0∞) :
    Std.WP.wp (liftM (query t) : OracleComp spec (spec.Range t)) post PUnit.unit =
      ∫⁻ u, post u ∂OracleSpec.AnswerMeasure.toMeasure t := by
  simp only [wp_liftM_query]

example (t : spec.Domain) (post : spec.Range t → ℝ≥0∞) :
    Std.WP.wp (HasQuery.query t : OracleComp spec (spec.Range t)) post PUnit.unit =
      ∫⁻ u, post u ∂OracleSpec.AnswerMeasure.toMeasure t := by
  simp only [wp_HasQuery_query]

example (t : unifSpec.Domain) (post : unifSpec.Range t → ℝ≥0∞) :
    Std.WP.wp (query t : ProbComp (unifSpec.Range t)) post PUnit.unit =
      ∑ u, (Fintype.card (unifSpec.Range t) : ℝ≥0∞)⁻¹ * post u := by
  simp only [wp_query_uniform]

example (post : Bool → ℝ≥0∞) :
    Std.WP.wp ($ᵗ Bool) (fun b => post (!b)) PUnit.unit =
      (∑' b, post b) / Nat.card Bool := by
  simp only [wp_uniformSample_comp_of_bijective Bool.involutive_not.bijective post,
    Lower.wp_uniformSample_eq_tsum]

example [MeasurableSpace α] (oa : OracleComp spec α) (post : α → ℝ≥0∞) (hpost : Measurable post) :
    Std.WP.wp oa post PUnit.unit = ∫⁻ x, post x ∂𝒟[oa] := by
  simp only [wp_eq_lintegral oa post hpost]

example [∀ t, Finite (spec.Range t)] (oa : OracleComp spec α) (post : α → ℝ≥0∞) :
    Std.WP.wp oa post PUnit.unit = ∑' x, Pr{let y ← oa}[y = x] * post x := by
  simp only [wp_eq_tsum]

example {ι' : Type} {superSpec : OracleSpec ι'} [OracleSpec.UniformAnswerMeasure superSpec]
    [unifSpec ⊂ₒ superSpec] [unifSpec ˡ⊂ₒ superSpec] (oa : ProbComp α) (post : α → ℝ≥0∞) :
    Std.WP.wp (liftComp oa superSpec) post PUnit.unit = Std.WP.wp oa post PUnit.unit := by
  simp only [wp_liftComp]

example (impl : QueryImpl spec (OracleComp spec))
    (hImpl : ∀ t, impl t =ᵈ (liftM (OracleSpec.query t) : OracleComp spec (spec.Range t)))
    (oa : OracleComp spec α) (post : α → ℝ≥0∞) :
    Std.WP.wp (simulateQ impl oa) post PUnit.unit = Std.WP.wp oa post PUnit.unit := by
  simp only [wp_simulateQ_eq impl hImpl]

end VCVioTest.ProgramLogic.WPEquations
