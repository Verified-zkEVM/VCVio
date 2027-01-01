/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.ProgramLogic.Unary.WP.OracleMeasure
public import VCVio.ProgramLogic.Unary.WP.Lower
public import VCVio.EvalDist.ProbabilityNotation
public import VCVio.OracleComp.Constructions.Replicate.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import ToMathlib.MeasureTheory.Measure.Bounds

/-!
# Quantitative Hoare triples

This file defines the expectation `wp oa post` of a postcondition `post : α → ℝ≥0∞` on the output
of a computation `oa : OracleComp spec α`, and the quantitative Hoare triple `Triple pre oa post`,
which says that this expectation is at least `pre`. Each query is answered according to the
answer measures of `OracleSpec.AnswerMeasure spec`. With the indicator of an event as
postcondition, `wp` is the probability of the event and a triple is a lower bound on that
probability. The `wp` equations below let a proof compute an expectation step by step through
`pure`, `bind`, queries, conditionals and loops.

`wp` and `Triple` are core's weakest precondition and triple from `Std.WP`, specialized to the
`ℝ≥0∞`-valued interpretation of `OracleComp`. Their equations follow from the expectation algebra
in `VCVio.ProgramLogic.Unary.WP.Lower`. Core's `⦃ pre ⦄ program ⦃ post ⦄` notation is available
through `open scoped Std.WP OracleComp.Lower`. The definitions `wp` and `Triple` fix the
`ℝ≥0∞` interpretation themselves and need no open scope.

## Main definitions

* `OracleComp.ProgramLogic.propInd P`: `1` if `P` holds and `0` otherwise, as a value in `ℝ≥0∞`.
* `OracleComp.ProgramLogic.wp oa post`: the expected value of `post` on the output of `oa`.
* `OracleComp.ProgramLogic.Triple pre oa post`: the expected value of `post` on the output of
  `oa` is at least `pre`.

## Main statements

* `OracleComp.ProgramLogic.triple_iff_le_wp`: `Triple pre oa post ↔ pre ≤ wp oa post`.
* `OracleComp.ProgramLogic.wp_eq_lintegral`: for a measurable `post`, `wp oa post` is the
  integral of `post` against the output distribution `𝒟[oa]`.
* `OracleComp.ProgramLogic.wp_bind`, `OracleComp.ProgramLogic.wp_query`: the expectation over
  `oa >>= ob` is the expectation over `oa` of the expectation over `ob x`, and a query integrates
  the postcondition against its answer measure.
* `OracleComp.ProgramLogic.prEvent_eq_wp_propInd`: the probability of an event is the
  expectation of its indicator.
* `OracleComp.ProgramLogic.wp_eq_sum_finSupport`: with finite answer types, `wp oa post` is the
  sum over the possible outputs `x` of the probability that `oa` returns `x` times `post x`.
* `OracleComp.ProgramLogic.triple_bind`, `OracleComp.ProgramLogic.triple_conseq`: sequential
  composition and the rule of consequence.
* `OracleComp.ProgramLogic.triple_replicate_inv`, `OracleComp.ProgramLogic.triple_list_mapM_inv`,
  `OracleComp.ProgramLogic.triple_list_foldlM_inv`: loop invariants for `replicate`,
  `List.mapM` and `List.foldlM`.
-/

@[expose] public section

open ENNReal MeasureTheory
open Std.WP
open scoped OracleComp.Lower

universe u

open scoped OracleSpec.PrimitiveQuery

namespace OracleComp.ProgramLogic

/-! ## Prop-to-ℝ≥0∞ indicator -/

open scoped Classical in
/-- `propInd P` is `1` if `P` holds and `0` otherwise, as a value in `ℝ≥0∞`. The expectation of
`fun x => propInd (p x)` is the probability of the event `p` (`prEvent_eq_wp_propInd`).
`VCVio.ProgramLogic.NotationCore` writes it `𝟙⟦P⟧`. -/
noncomputable def propInd (P : Prop) : ℝ≥0∞ := if P then 1 else 0

@[simp] lemma propInd_true : propInd True = 1 := ite_eq_left trivial
@[simp] lemma propInd_false : propInd False = 0 := ite_eq_right id

lemma propInd_eq_ite {P : Prop} [Decidable P] : propInd P = if P then 1 else 0 := by simp [propInd]

open scoped Classical in
@[simp] lemma propInd_and {P Q : Prop} : propInd (P ∧ Q) = propInd P * propInd Q := by
  unfold propInd; split_ifs <;> simp_all

open scoped Classical in
@[gcongr] lemma propInd_mono {P Q : Prop} (h : P → Q) : propInd P ≤ propInd Q := by
  unfold propInd; split_ifs <;> simp_all

lemma propInd_le_one (P : Prop) : propInd P ≤ 1 := by
  unfold propInd; split_ifs <;> simp

open scoped Classical in
lemma propInd_eq_one_iff {P : Prop} : propInd P = 1 ↔ P := by simp [propInd]

open scoped Classical in
lemma propInd_eq_zero_iff {P : Prop} : propInd P = 0 ↔ ¬P := by simp [propInd]

open scoped Classical in
lemma propInd_or_le {P Q : Prop} : propInd (P ∨ Q) ≤ propInd P + propInd Q := by
  unfold propInd; split_ifs <;> simp_all

open scoped Classical in
lemma propInd_not {P : Prop} : propInd (¬P) = 1 - propInd P := by
  unfold propInd; split_ifs <;> simp_all

lemma propInd_option_elim {α : Type*} (o : Option α) (p : α → Prop) :
    propInd (o.elim False p) = o.elim 0 (fun a => propInd (p a)) := by
  cases o <;> simp



variable {ι : Type u} {spec : OracleSpec ι}
variable {α β σ : Type}

section answerMeasure

variable [OracleSpec.AnswerMeasure spec]

/-! ## Expectations and triples

`wp` and `Triple` answer each query according to the answer measures of
`OracleSpec.AnswerMeasure spec`, and their assertions take values in `ℝ≥0∞`. They are
abbreviations of core's `Std.WP.wp` and `Std.WP.Triple`. `OracleComp` raises no exceptions, and
the abbreviations fix the exception postcondition to `Lean.Order.bot`.

The equations compute `Std.WP.wp oa post epost` for any `epost : EStack⟨⟩`. They apply both
before and after `simp` normalizes `Lean.Order.bot` to `PUnit.unit`. On a goal written with the
`wp` abbreviation, use `simp only [wp_bind]` or unfold `wp` before `rw [wp_bind]`.
Inequalities and congruence lemmas keep the abbreviated form. Both `apply` and `gcongr` use
the definitional equality of the two exception postconditions.
-/

/-- The expected value of `post` on the output of `oa`, with each query answered according to the
answer measures of `OracleSpec.AnswerMeasure spec`. It equals `∫⁻ x, post x ∂𝒟[oa]`
(`wp_eq_lintegral`), and for the indicator of an event it is the probability of the event
(`prEvent_eq_wp_propInd`). It is the weakest precondition: the largest `pre` with
`Triple pre oa post`. By definition it is `Std.WP.wp oa post Lean.Order.bot`, core's weakest
precondition with the exception postcondition fixed to `Lean.Order.bot`. -/
noncomputable abbrev wp (oa : OracleComp spec α) (post : α → ℝ≥0∞) : ℝ≥0∞ :=
  Std.WP.wp oa post Lean.Order.bot

/-- `simp` writes the exception postcondition `Lean.Order.bot` of `wp` as `PUnit.unit`. The
`wp_to_prEvent` simp set uses this equation to recover the abbreviated form for event goals. -/
theorem wp_punit_eq_wp (oa : OracleComp spec α) (post : α → ℝ≥0∞) :
    @Std.WP.wp _ _ _ Std.WP.EStackEnd _ _ _ oa post PUnit.unit = wp oa post :=
  rfl

/-- A quantitative weakest precondition integrates the postcondition one oracle call at a time. -/
theorem wp_eq_wpFold (oa : OracleComp spec α) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp oa post epost = PFunctor.FreeM.wpFold
      (@PFunctor.OpSpec.lintegral spec.toPFunctor (fun _ => ⊤) OracleSpec.AnswerMeasure.toMeasure)
      oa post := by
  change ((Lower.instWP (spec := spec)).toWP α).wp oa post epost = _
  rw [Lower.instWP_eq_expectationWPMonad]
  exact @PFunctor.FreeM.expectationWPMonad_wp spec.toPFunctor (fun _ => ⊤)
    OracleSpec.AnswerMeasure.toMeasure _ oa post epost

/-- `Triple pre oa post` says that the expected value of `post` on the output of `oa` is at least
`pre`, that is `pre ≤ wp oa post` (`triple_iff_le_wp`). For the postcondition
`fun x => propInd (p x)`, it says that `oa` returns an output satisfying `p` with probability at
least `pre`. By definition it is `Std.WP.Triple oa pre post Lean.Order.bot`, core's triple with
the exception postcondition fixed to `Lean.Order.bot`. -/
noncomputable abbrev Triple (pre : ℝ≥0∞) (oa : OracleComp spec α)
    (post : α → ℝ≥0∞) : Prop :=
  Std.WP.Triple oa pre post Lean.Order.bot

/-- For a measurable `post`, `wp oa post` is the integral of `post` against the output
distribution `𝒟[oa]`. -/
theorem wp_eq_lintegral [MeasurableSpace α] (oa : OracleComp spec α)
    (post : α → ℝ≥0∞) (hpost : Measurable post) (epost : EStack⟨⟩) :
    Std.WP.wp oa post epost = ∫⁻ x, post x ∂𝒟[oa] :=
  ExpectationWP.Lower.wp_eq_lintegral oa post hpost

/-- `wp oa post` is the integral of the identity against the distribution of `post` applied to
the output of `oa`. Unlike `wp_eq_lintegral`, this needs no measurable structure on `α`. -/
theorem wp_eq_lintegral_map (oa : OracleComp spec α) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp oa post epost = ∫⁻ y, y ∂𝒟[post <$> oa] :=
  ExpectationWP.Lower.wp_eq_lintegral_map oa post

/-- `Triple pre oa post` holds exactly when `pre ≤ wp oa post`. -/
theorem triple_iff_le_wp
    (pre : ℝ≥0∞) (oa : OracleComp spec α) (post : α → ℝ≥0∞) :
    Triple pre oa post ↔
      pre ≤ wp oa post :=
  Std.WP.Triple.iff (eposts := Lean.Order.bot)

/-- Construct a quantitative triple from an expectation inequality. -/
theorem triple_ofLE
    {pre : ℝ≥0∞} {oa : OracleComp spec α} {post : α → ℝ≥0∞}
    (h : pre ≤ wp oa post) :
    Triple pre oa post :=
  (triple_iff_le_wp pre oa post).mpr h

/-- Extract the `≤`-form `pre ≤ wp oa post` from a
`Triple …`. Companion to `triple_iff_le_wp.mp`. -/
theorem triple_toLE
    {pre : ℝ≥0∞} {oa : OracleComp spec α} {post : α → ℝ≥0∞}
    (h : Triple pre oa post) :
    pre ≤ wp oa post :=
  (triple_iff_le_wp pre oa post).mp h

/-! ## `wp` equations -/

@[game_rule] theorem wp_pure (x : α) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (pure x : OracleComp spec α) post epost = post x :=
  ExactWPMonad.wp_pure x post epost

@[game_rule] theorem wp_ite (c : Prop) [Decidable c]
    (oa ob : OracleComp spec α) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (if c then oa else ob) post epost =
      if c then Std.WP.wp oa post epost else Std.WP.wp ob post epost :=
  ExactWPMonad.wp_ite c oa ob post epost

@[game_rule] theorem wp_dite (c : Prop) [Decidable c]
    (oa : c → OracleComp spec α) (ob : ¬c → OracleComp spec α) (post : α → ℝ≥0∞)
    (epost : EStack⟨⟩) :
    Std.WP.wp (dite c oa ob) post epost =
      dite c (fun h => Std.WP.wp (oa h) post epost) (fun h => Std.WP.wp (ob h) post epost) :=
  ExactWPMonad.wp_dite c oa ob post epost

@[game_rule] theorem wp_bind (oa : OracleComp spec α) (ob : α → OracleComp spec β)
    (post : β → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (oa >>= ob) post epost =
      Std.WP.wp oa (fun x => Std.WP.wp (ob x) post epost) epost :=
  ExactWPMonad.wp_bind oa ob post epost

@[game_rule] theorem wp_replicate_zero (oa : OracleComp spec α) (post : List α → ℝ≥0∞)
    (epost : EStack⟨⟩) :
    Std.WP.wp (oa.replicate 0) post epost = post [] := by
  rw [OracleComp.replicate_zero, wp_pure]

@[game_rule] theorem wp_replicate_succ
    (oa : OracleComp spec α) (n : ℕ) (post : List α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (oa.replicate (n + 1)) post epost =
      Std.WP.wp oa
        (fun x => Std.WP.wp (oa.replicate n) (fun xs => post (x :: xs)) epost) epost := by
  simp only [OracleComp.replicate_succ_bind, wp_bind, wp_pure]

@[game_rule] theorem wp_list_mapM_nil
    (f : α → OracleComp spec β) (post : List β → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (([] : List α).mapM f) post epost = post [] := by
  rw [List.mapM_nil, wp_pure]

@[game_rule] theorem wp_list_mapM_cons
    (x : α) (xs : List α) (f : α → OracleComp spec β) (post : List β → ℝ≥0∞)
    (epost : EStack⟨⟩) :
    Std.WP.wp ((x :: xs).mapM f) post epost =
      Std.WP.wp (f x)
        (fun y => Std.WP.wp (xs.mapM f) (fun ys => post (y :: ys)) epost) epost := by
  simp only [List.mapM_cons, wp_bind, wp_pure]

@[game_rule] theorem wp_list_foldlM_nil
    (f : σ → α → OracleComp spec σ) (init : σ) (post : σ → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (([] : List α).foldlM f init) post epost = post init := by
  rw [List.foldlM_nil, wp_pure]

@[game_rule] theorem wp_list_foldlM_cons
    (x : α) (xs : List α) (f : σ → α → OracleComp spec σ)
    (init : σ) (post : σ → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp ((x :: xs).foldlM f init) post epost =
      Std.WP.wp (f init x) (fun s => Std.WP.wp (xs.foldlM f s) post epost) epost := by
  rw [List.foldlM_cons, wp_bind]

/-- `wp` is monotone in the postcondition; `gcongr` descends through it. -/
@[gcongr low]
theorem wp_mono (oa : OracleComp spec α) {post post' : α → ℝ≥0∞}
    (hpost : ∀ x, post x ≤ post' x) :
    wp oa post ≤ wp oa post' :=
  ExpectationWP.Lower.wp_mono oa hpost

/-- `wp` is monotone when the postconditions are ordered on the computation's support. -/
@[gcongr]
theorem wp_mono_of_support (oa : OracleComp spec α) {post post' : α → ℝ≥0∞}
    (hpost : ∀ x ∈ support oa, post x ≤ post' x) : wp oa post ≤ wp oa post' :=
  ExpectationWP.Lower.wp_mono_of_support oa hpost

/-- Finite postconditions over a finite result type have finite weakest precondition. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem wp_ne_top_of_finite [Finite α] (oa : OracleComp spec α) {post : α → ℝ≥0∞}
    (hpost : ∀ x, post x ≠ ⊤) : wp oa post ≠ ⊤ := by
  let c := ⨆ x, post x
  have hc : c ≠ ⊤ := iSup_ne_top hpost
  exact ne_top_of_le_ne_top hc
    (ExpectationWP.Lower.wp_le_const_of_support oa fun x _ ↦ le_iSup post x)

@[game_rule] theorem wp_map (f : α → β) (oa : OracleComp spec α) (post : β → ℝ≥0∞)
    (epost : EStack⟨⟩) :
    Std.WP.wp (f <$> oa) post epost = Std.WP.wp oa (post ∘ f) epost :=
  ExactWPMonad.wp_map f oa post epost

theorem wp_const (oa : OracleComp spec α) (c : ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp oa (fun _ ↦ c) epost = c :=
  ExpectationWP.Lower.wp_const_of_oracle oa c epost

@[game_rule] theorem wp_add (oa : OracleComp spec α) (f g : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp oa (fun x ↦ f x + g x) epost = Std.WP.wp oa f epost + Std.WP.wp oa g epost :=
  ExpectationWP.Lower.wp_add_of_oracle oa f g

theorem wp_const_mul (oa : OracleComp spec α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp oa (fun x ↦ f x * c) epost = Std.WP.wp oa f epost * c := by
  simpa only [mul_comm] using
    (ExpectationWP.Lower.wp_const_mul_of_oracle oa c f)

@[game_rule] theorem wp_mul_const (oa : OracleComp spec α) (c : ℝ≥0∞) (f : α → ℝ≥0∞)
    (epost : EStack⟨⟩) :
    Std.WP.wp oa (fun x ↦ c * f x) epost = c * Std.WP.wp oa f epost :=
  ExpectationWP.Lower.wp_const_mul_of_oracle oa c f

/-- A support-wise postcondition bound controls the quantitative WP. -/
theorem wp_le_const_of_support (oa : OracleComp spec α) {post : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hpost : ∀ x ∈ support oa, post x ≤ c) : wp oa post ≤ c :=
  (wp_mono_of_support oa hpost).trans_eq (wp_const oa c _)

/-- Additive support-wise comparison of quantitative postconditions. -/
theorem wp_le_const_add_of_support (oa : OracleComp spec α) {f g : α → ℝ≥0∞}
    {c : ℝ≥0∞} (hfg : ∀ x ∈ support oa, f x ≤ c + g x) :
    wp oa f ≤ c + wp oa g :=
  (wp_mono_of_support oa hfg).trans_eq <|
    (wp_add oa _ g _).trans (congrArg (· + wp oa g) (wp_const oa c _))

/-- Finite sums of quantitative postconditions commute with expectation. -/
theorem wp_finsetSum {κ : Type*} (oa : OracleComp spec α) (s : Finset κ)
    (f : κ → α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp oa (fun x ↦ ∑ i ∈ s, f i x) epost = ∑ i ∈ s, Std.WP.wp oa (f i) epost :=
  ExpectationWP.Lower.wp_finsetSum_of_oracle oa s f

/-! ## `Triple` lemmas (against `Triple _ _ _`)

`Std.WP.Triple` is an inductive wrapper around `pre ⊑ wp …`. The
accessor `Std.WP.Triple.iff` exchanges between the inductive form and
the `≤`-form; `triple_ofLE` packages a `≤`-proof into the
constructor; pattern matching `match h with | .intro h => h` extracts
the underlying inequality. -/

theorem triple_conseq {pre pre' : ℝ≥0∞} {oa : OracleComp spec α}
    {post post' : α → ℝ≥0∞}
    (hpre : pre' ≤ pre) (hpost : ∀ x, post x ≤ post' x) :
    Triple pre oa post →
      Triple pre' oa post' := fun h =>
  triple_ofLE
    (le_trans hpre (le_trans (triple_toLE h)
      (wp_mono oa hpost)))

theorem triple_bind {pre : ℝ≥0∞} {oa : OracleComp spec α}
    {cut : α → ℝ≥0∞} {ob : α → OracleComp spec β} {post : β → ℝ≥0∞}
    (hoa : Triple pre oa cut)
    (hob : ∀ x, Triple (cut x) (ob x) post) :
    Triple pre (oa >>= ob) post :=
  Std.WP.Triple.bind oa ob cut hoa hob

theorem triple_bind_wp {pre : ℝ≥0∞} {oa : OracleComp spec α}
    {ob : α → OracleComp spec β} {post : β → ℝ≥0∞}
    (h : Triple pre oa
          (fun x => wp (ob x) post)) :
    Triple pre (oa >>= ob) post :=
  triple_ofLE ((triple_toLE h).trans_eq (wp_bind oa ob post _).symm)

theorem triple_pure (x : α) (post : α → ℝ≥0∞) :
    Triple (post x) (pure x : OracleComp spec α) post :=
  Std.WP.Spec.pure x

/-- A quantitative triple with precondition `0` is always true. -/
theorem triple_zero (oa : OracleComp spec α) (post : α → ℝ≥0∞) :
    Triple (0 : ℝ≥0∞) oa post :=
  triple_ofLE (by simp)

theorem triple_ite {c : Prop} [Decidable c] {pre : ℝ≥0∞}
    {oa ob : OracleComp spec α} {post : α → ℝ≥0∞}
    (ht : c → Triple pre oa post)
    (hf : ¬c → Triple pre ob post) :
    Triple pre (if c then oa else ob) post := by
  split_ifs with h
  · exact ht h
  · exact hf h

theorem triple_dite {c : Prop} [Decidable c] {pre : ℝ≥0∞}
    {oa : c → OracleComp spec α} {ob : ¬c → OracleComp spec α} {post : α → ℝ≥0∞}
    (ht : ∀ h : c, Triple pre (oa h) post)
    (hf : ∀ h : ¬c, Triple pre (ob h) post) :
    Triple pre (dite c oa ob) post := by
  split_ifs with h
  · exact ht h
  · exact hf h

open scoped Classical in
/-- An observed event probability is WP of its indicator assertion. -/
lemma prEvent_eq_wp_indicator (oa : OracleComp spec α) (p : α → Prop)
    [DecidablePred p] :
    Pr{let x ← oa}[p x] = wp oa (fun x ↦ if p x then 1 else 0) := by
  refine (ExpectationWP.prEvent_eq_wp (p <$> oa) Lean.Order.bot).trans ?_
  exact (wp_map p oa (Set.indicator {True} 1) Lean.Order.bot).trans (by
    congr 1
    funext x
    by_cases hx : p x <;> simp [hx])

/-- The expected value of a fixed payoff on an event is its probability times the payoff. -/
lemma wp_ite_zero (oa : OracleComp spec α) (p : α → Prop) [DecidablePred p] (c : ℝ≥0∞)
    (epost : EStack⟨⟩) :
    Std.WP.wp oa (fun x ↦ if p x then c else 0) epost = Pr{let x ← oa}[p x] * c := by
  rw [prEvent_eq_wp_indicator, wp, ← wp_const_mul]
  simp only [ite_mul, one_mul, zero_mul]

/-- Event probability is WP of its proposition indicator. -/
lemma prEvent_eq_wp_propInd {ι : Type u} {spec : OracleSpec ι}
    [OracleSpec.AnswerMeasure spec] {α : Type}
    (oa : OracleComp spec α) (p : α → Prop) :
    Pr{let x ← oa}[p x] = wp oa (fun x => propInd (p x)) := by
  classical
  simpa only [propInd_eq_ite] using prEvent_eq_wp_indicator oa p

/-- The probability of a proposition-valued computation is the expectation of its indicator.
An event over several draws, `Pr{let x ← oa; let y ← ob x}[p x y]`, is of this form. -/
lemma prEvent_eq_wp {ι : Type u} {spec : OracleSpec ι} [OracleSpec.AnswerMeasure spec]
    (mx : OracleComp spec Prop) : prEvent mx = wp mx (fun P => propInd P) := by
  simpa using prEvent_eq_wp_propInd mx id

/-- The probability of a proposition-valued optional computation is the expectation of its
indicator in the lower reading of `OptionT`, where an absent result counts `0`. An event over
several draws of an optional computation, such as
`Pr{let a ← liftM oa; let z ← OptionT.mk (mx a)}[p z]`, is of this form. -/
lemma prEvent_OptionT_eq_wp {ι : Type u} {spec : OracleSpec ι} [OracleSpec.AnswerMeasure spec]
    (mx : OptionT (OracleComp spec) Prop) :
    prEvent mx = Std.WP.wp mx (fun P => propInd P) ((fun _ => 0), Lean.Order.bot) := by
  have h : prEvent mx = Pr{let o ← mx.run}[o.elim False id] := by
    simpa using OptionT.prEvent_eq_run mx id
  rw [h, OptionT.wp_apply_eq, prEvent_eq_wp_propInd]
  change wp mx.run _ = wp mx.run _
  congr 1
  funext o
  cases o <;> simp [Lean.Order.pushOption]

/-- Assertions agreeing on possible outputs have equal quantitative WP. -/
lemma wp_congr_of_support (oa : OracleComp spec α) {f g : α → ℝ≥0∞}
    (hfg : ∀ x ∈ support oa, f x = g x) : wp oa f = wp oa g :=
  le_antisymm (wp_mono_of_support oa fun x hx ↦ (hfg x hx).le)
    (wp_mono_of_support oa fun x hx ↦ (hfg x hx).ge)

open scoped Classical in
/-- When every answer type is finite, `wp oa post` is the finite sum over the possible outputs
`x ∈ finSupport oa` of the probability that `oa` returns `x` times `post x`. The output type needs
no measurable-space instance. -/
theorem wp_eq_sum_finSupport [∀ t, Fintype (spec.Range t)] [DecidableEq α] (oa : OracleComp spec α)
    (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp oa post epost = ∑ x ∈ finSupport oa, Pr{let y ← oa}[y = x] * post x := by
  calc
    _ = Std.WP.wp oa (fun y ↦ ∑ x ∈ finSupport oa, if y = x then post x else 0) epost := by
      apply wp_congr_of_support
      intro y hy
      simp [Finset.sum_ite_eq, mem_finSupport_iff_mem_support, hy]
    _ = ∑ x ∈ finSupport oa, Std.WP.wp oa (fun y ↦ if y = x then post x else 0) epost :=
      wp_finsetSum oa _ _ epost
    _ = _ := Finset.sum_congr rfl fun x _ => wp_ite_zero oa (· = x) (post x) epost

open scoped Classical in
/-- When every answer type is finite, `wp oa post` is the sum over all outputs `x` of the
probability that `oa` returns `x` times `post x`. -/
theorem wp_eq_tsum [∀ t, Finite (spec.Range t)] (oa : OracleComp spec α) (post : α → ℝ≥0∞)
    (epost : EStack⟨⟩) :
    Std.WP.wp oa post epost = ∑' x, Pr{let y ← oa}[y = x] * post x := by
  let : DecidableEq α := Classical.decEq α
  let : ∀ t, Fintype (spec.Range t) := fun _ ↦ Fintype.ofFinite _
  rw [wp_eq_sum_finSupport]
  symm
  apply tsum_eq_sum
  intro x hx
  have hn : x ∉ support oa := by simpa only [mem_finSupport_iff_mem_support] using hx
  rw [prEvent_eq_zero_of_not_mem_support oa hn, zero_mul]

/-- A query's quantitative WP integrates against its configured answer measure. -/
@[game_rule] theorem wp_query (t : spec.Domain) (post : spec.Range t → ℝ≥0∞)
    (epost : EStack⟨⟩) :
    Std.WP.wp (query t : OracleComp spec (spec.Range t)) post epost =
      ∫⁻ u, post u ∂OracleSpec.AnswerMeasure.toMeasure t := by
  rw [wp_eq_wpFold]
  exact PFunctor.FreeM.wpFold_lift (P := spec.toPFunctor) _ t post

/-- Lifting a primitive query has the same expectation rule. -/
theorem wp_liftM_query (t : spec.Domain) (post : spec.Range t → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (liftM (query t) : OracleComp spec (spec.Range t)) post epost =
      ∫⁻ u, post u ∂OracleSpec.AnswerMeasure.toMeasure t :=
  wp_query t post epost

/-- The ergonomic query interface integrates the configured answer measure. -/
@[game_rule] theorem wp_HasQuery_query (t : spec.Domain) (post : spec.Range t → ℝ≥0∞)
    (epost : EStack⟨⟩) :
    Std.WP.wp (HasQuery.query t : OracleComp spec (spec.Range t)) post epost =
      ∫⁻ u, post u ∂OracleSpec.AnswerMeasure.toMeasure t := wp_query t post epost

/-- A query lifted into its computation integrates against its answer measure. The equation holds
for every exception postcondition, so that it applies whatever form the exception postcondition
has taken after simplification. -/
theorem wp_monadLift_query (t : spec.Domain) (post : spec.Range t → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (MonadLift.monadLift (OracleSpec.query t) : OracleComp spec (spec.Range t)) post
      epost = ∫⁻ u, post u ∂OracleSpec.AnswerMeasure.toMeasure t :=
  wp_liftM_query t post epost

end answerMeasure

section Uniform

/-- A uniform query's expectation is its finite average. -/
theorem wp_query_uniform [OracleSpec.UniformAnswerMeasure spec]
    (t : spec.Domain) [Fintype (spec.Range t)] (post : spec.Range t → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (query t : OracleComp spec (spec.Range t)) post epost =
      ∑ u, (Fintype.card (spec.Range t) : ℝ≥0∞)⁻¹ * post u := by
  let : MeasurableSpace (spec.Range t) := ⊤
  rw [wp_query, OracleSpec.AnswerMeasure.toMeasure_eq_uniformOn]
  rw [lintegral_fintype]
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_comm]
  congr 1
  simp [ProbabilityTheory.uniformOn_univ]

/-- A uniform query, written through `HasQuery`, has its finite average as expectation, for every
exception postcondition. -/
theorem wp_HasQuery_query_uniform [OracleSpec.UniformAnswerMeasure spec]
    (t : spec.Domain) [Fintype (spec.Range t)] (post : spec.Range t → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (HasQuery.query t : OracleComp spec (spec.Range t)) post epost =
      ∑ u, (Fintype.card (spec.Range t) : ℝ≥0∞)⁻¹ * post u :=
  wp_query_uniform t post epost

end Uniform

/-- A draw from `$[0..n]` has the average of the postcondition over `Fin (n + 1)` as expectation,
for every exception postcondition. The size is the cast of `n + 1`, which `simp` evaluates when `n`
is a numeral. -/
theorem wp_uniformFin (n : ℕ) (post : Fin (n + 1) → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp ($[0..n] : ProbComp (Fin (n + 1))) post epost =
      (∑ i, post i) / ((n + 1 : ℕ) : ℝ≥0∞) := by
  rw [Nat.cast_add_one, ← ProbComp.lintegral_evalDist_uniformFin,
    ← wp_eq_lintegral _ _ (measurable_of_countable _) epost]

section answerMeasure

variable [OracleSpec.AnswerMeasure spec]

/-- The expected value of `post` on a uniform sample `$ᵗ α` is the integral of the identity
against the distribution of `post` applied to the sample. -/
@[game_rule] theorem wp_uniformSample [SampleableType α] (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp ($ᵗ α) post epost = ∫⁻ y, y ∂𝒟[post <$> ($ᵗ α : ProbComp α)] :=
  wp_eq_lintegral_map _ _ epost

/-- Indicator-event probability as an exact quantitative triple. -/
theorem triple_prEvent_indicator (oa : OracleComp spec α) (p : α → Prop) [DecidablePred p] :
    Triple (Pr{let x ← oa}[p x]) oa (fun x => if p x then 1 else 0) :=
  triple_ofLE (by rw [prEvent_eq_wp_indicator])

/-- Lower bounds on an event probability are exactly indicator-postcondition triples. -/
theorem le_prEvent_iff_triple_indicator (oa : OracleComp spec α) (p : α → Prop)
    [DecidablePred p] (r : ℝ≥0∞) :
    r ≤ Pr{let x ← oa}[p x] ↔
      Triple r oa (fun x => if p x then 1 else 0) := by
  rw [triple_iff_le_wp, ← prEvent_eq_wp_indicator]

/-- The support event of an `OracleComp` occurs almost surely. -/
theorem prEvent_mem_support (oa : OracleComp spec α) :
    Pr{let x ← oa}[x ∈ support oa] = 1 := by
  rw [prEvent_congr_of_support oa _ (fun _ ↦ True) (fun _ hx ↦ by simp only [hx]),
    prEvent_eq_evalDist_map]
  simp

/-- Exact probability-1 events are exact quantitative triples. -/
theorem triple_prEvent_eq_one (oa : OracleComp spec α) (p : α → Prop)
    [DecidablePred p] (h : Pr{let x ← oa}[p x] = 1) :
    Triple (1 : ℝ≥0∞) oa (fun x => if p x then 1 else 0) := by
  have := triple_prEvent_indicator (oa := oa) p
  rwa [h] at this

/-- `oa` returns an element of `support oa` with probability `1`. The indicator of the support
serves as the intermediate postcondition `cut` of `triple_bind` when the proof for the
continuation needs its input to be a possible output of `oa`. -/
theorem triple_support (oa : OracleComp spec α) [DecidablePred fun x => x ∈ support oa] :
    Triple (1 : ℝ≥0∞) oa
      (fun x => if x ∈ support oa then 1 else 0) := by
  simpa using
    triple_prEvent_eq_one (oa := oa) (p := fun x => x ∈ support oa)
      (h := prEvent_mem_support (oa := oa))

/-! ## Loop stepping rules (Triple-level) -/

theorem triple_replicate_succ {pre : ℝ≥0∞} {oa : OracleComp spec α} {n : ℕ}
    {post : List α → ℝ≥0∞}
    (h : Triple pre oa
          (fun x => wp (oa.replicate n)
            (fun xs => post (x :: xs)))) :
    Triple pre (oa.replicate (n + 1)) post :=
  triple_ofLE ((triple_toLE h).trans_eq (wp_replicate_succ oa n post _).symm)

theorem triple_list_mapM_cons {pre : ℝ≥0∞} {x : α} {xs : List α}
    {f : α → OracleComp spec β} {post : List β → ℝ≥0∞}
    (h : Triple pre (f x)
          (fun y => wp (xs.mapM f)
            (fun ys => post (y :: ys)))) :
    Triple pre ((x :: xs).mapM f) post :=
  triple_ofLE ((triple_toLE h).trans_eq (wp_list_mapM_cons x xs f post _).symm)

theorem triple_list_foldlM_cons {pre : ℝ≥0∞} {x : α} {xs : List α}
    {f : σ → α → OracleComp spec σ} {init : σ} {post : σ → ℝ≥0∞}
    (h : Triple pre (f init x)
          (fun s => wp (xs.foldlM f s) post)) :
    Triple pre ((x :: xs).foldlM f init) post :=
  triple_ofLE ((triple_toLE h).trans_eq (wp_list_foldlM_cons x xs f init post _).symm)

/-! ## Loop invariant rules -/

/-- Constant invariant through bounded iteration via `replicate`. -/
theorem triple_replicate_inv {I : ℝ≥0∞} {oa : OracleComp spec α} {n : ℕ}
    (hstep : Triple I oa (fun _ => I)) :
    Triple I (oa.replicate n) (fun _ => I) := by
  induction n with
  | zero => exact triple_pure [] (fun _ => I)
  | succ n ih =>
      rw [OracleComp.replicate_succ_bind]
      exact triple_bind hstep fun x => triple_bind ih fun xs =>
        triple_pure (x :: xs) (fun _ => I)

/-- Indexed invariant through `List.foldlM`. -/
theorem triple_list_foldlM_inv {I : σ → ℝ≥0∞}
    {f : σ → α → OracleComp spec σ} {l : List α} {s₀ : σ}
    (hstep : ∀ s x, x ∈ l → Triple (I s) (f s x) I) :
    Triple (I s₀) (l.foldlM f s₀) I := by
  induction l generalizing s₀ with
  | nil => exact triple_pure s₀ I
  | cons a as ih =>
      rw [List.foldlM_cons]
      exact triple_bind (hstep s₀ a (by simp)) fun s =>
        ih fun s x hx => hstep s x (by simp [hx])

/-- Constant invariant through `List.mapM`. -/
theorem triple_list_mapM_inv {I : ℝ≥0∞}
    {f : α → OracleComp spec β} {l : List α}
    (hstep : ∀ x, x ∈ l → Triple I (f x) (fun _ => I)) :
    Triple I (l.mapM f) (fun _ => I) := by
  induction l with
  | nil => exact triple_pure ([] : List β) (fun _ => I)
  | cons a as ih =>
      rw [List.mapM_cons]
      exact triple_bind (hstep a (by simp)) fun y =>
        triple_bind (ih fun x hx => hstep x (by simp [hx])) fun ys =>
          triple_pure (y :: ys) (fun _ => I)

/-- `replicate` invariant with consequence: bridges arbitrary pre/post to the invariant. -/
theorem triple_replicate {I pre : ℝ≥0∞} {oa : OracleComp spec α} {n : ℕ}
    {post : List α → ℝ≥0∞}
    (hpre : pre ≤ I) (hpost : ∀ xs, I ≤ post xs)
    (hstep : Triple I oa (fun _ => I)) :
    Triple pre (oa.replicate n) post :=
  triple_conseq hpre hpost (triple_replicate_inv hstep)

/-- `List.foldlM` invariant with consequence. -/
theorem triple_list_foldlM {I : σ → ℝ≥0∞}
    {f : σ → α → OracleComp spec σ} {l : List α} {s₀ : σ}
    {pre : ℝ≥0∞} {post : σ → ℝ≥0∞}
    (hpre : pre ≤ I s₀) (hpost : ∀ s, I s ≤ post s)
    (hstep : ∀ s x, x ∈ l → Triple (I s) (f s x) I) :
    Triple pre (l.foldlM f s₀) post :=
  triple_conseq hpre hpost (triple_list_foldlM_inv hstep)

/-- `List.mapM` invariant with consequence. -/
theorem triple_list_mapM {I : ℝ≥0∞}
    {f : α → OracleComp spec β} {l : List α}
    {pre : ℝ≥0∞} {post : List β → ℝ≥0∞}
    (hpre : pre ≤ I) (hpost : ∀ ys, I ≤ post ys)
    (hstep : ∀ x, x ∈ l → Triple I (f x) (fun _ => I)) :
    Triple pre (l.mapM f) post :=
  triple_conseq hpre hpost (triple_list_mapM_inv hstep)

/-! ## Congruence under equal distributions -/

/-- `μ oa`, the expected value of a computation with outputs in `ℝ≥0∞`, is `wp oa id`. -/
lemma μ_eq_wp (oa : OracleComp spec ℝ≥0∞) : μ oa = wp oa (fun x ↦ x) := by
  rw [wp, wp_eq_lintegral_map, id_map']
  rfl

/-- If `post` applied to the outputs of `oa` and of `ob` has the same distribution, then `oa`
and `ob` have the same expectation of `post`. -/
lemma wp_congr_evalDist_map {oa ob : OracleComp spec α} (post : α → ℝ≥0∞)
    (h : 𝒟[post <$> oa] = 𝒟[post <$> ob]) : wp oa post = wp ob post :=
  (wp_eq_lintegral_map oa post _).trans (h ▸ (wp_eq_lintegral_map ob post _).symm)

/-- Computations with the same output distribution have the same expectation of every
measurable `post`. -/
lemma wp_congr_evalDist [MeasurableSpace α] {oa ob : OracleComp spec α}
    (h : 𝒟[oa] = 𝒟[ob]) (post : α → ℝ≥0∞) (hpost : Measurable post) :
    wp oa post = wp ob post :=
  (wp_eq_lintegral oa post hpost _).trans (h ▸ (wp_eq_lintegral ob post hpost _).symm)

/-- Two computations are equal in distribution exactly when they have the same expectation of
every postcondition. -/
theorem evalDistEq_iff_forall_wp_eq {oa ob : OracleComp spec α} :
    oa =ᵈ ob ↔ ∀ post, wp oa post = wp ob post := by
  refine ⟨fun h post => ?_, fun h => EvalDistEq.of_forall_prEvent_eq fun p => ?_⟩
  · simp only [wp_eq_lintegral_map]
    rw [(h.map_congr post).evalDist_eq]
  · rw [prEvent_eq_wp, prEvent_eq_wp]
    simp only [wp_map]
    exact h _

/-- Independent computations commute under an expectation: drawing from `mx` and then `my`
gives every postcondition of both outputs the same expectation as drawing in the other order.
The equation holds for every exception postcondition. -/
theorem wp_bind_bind_swap [∀ t, Countable (spec.Range t)]
    (mx : OracleComp spec α) (my : OracleComp spec β) (f : α → β → ℝ≥0∞)
    (e₁ e₂ e₃ e₄ : EStack⟨⟩) :
    Std.WP.wp mx (fun a => Std.WP.wp my (fun b => f a b) e₁) e₂ =
      Std.WP.wp my (fun b => Std.WP.wp mx (fun a => f a b) e₃) e₄ := by
  have h : ∀ oc : OracleComp spec ℝ≥0∞, wp oc id = ∫⁻ y, y ∂𝒟[oc] := fun oc => by
    simp only [wp_eq_lintegral_map, id_map]
  calc wp mx (fun a => wp my (fun b => f a b))
      = wp (mx >>= fun a => my >>= fun b => pure (f a b)) id := by
        simp only [wp_bind, wp_pure, id]
    _ = wp (my >>= fun b => mx >>= fun a => pure (f a b)) id := by
        rw [h, h, OracleComp.evalDist_bind_bind_swap]
    _ = _ := by simp only [wp_bind, wp_pure, id]

/-! ## Uniform samples along a bijection -/

/-- Precomposing the postcondition of a uniform sample with a bijection gives the same
expectation as the uniform sample of the codomain.

This adapts `wp_uniformSample_equiv` in Google DeepMind's code-verification repository at
`808b4b7` (`Computational/Proofs/GameHop/Rnd.lean`), stated there for an equivalence. -/
theorem wp_uniformSample_comp_of_bijective [SampleableType α] [SampleableType β] {f : α → β}
    (hf : Function.Bijective f) (post : β → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp ($ᵗ α) (fun x => post (f x)) epost = Std.WP.wp ($ᵗ β) post epost := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  refine (wp_map f ($ᵗ α) post _).symm.trans (wp_congr_evalDist ?_ post Measurable.of_discrete)
  rw [evalDist_map_of_discrete, SampleableType.evalDist_uniformSample,
    SampleableType.evalDist_uniformSample]
  exact ProbabilityTheory.map_uniformOn_univ_of_bijective Measurable.of_discrete hf

/-- Precomposing the postcondition of a uniform sample with an equivalence gives the same
expectation as the uniform sample of the codomain. This is the equivalence case of
`wp_uniformSample_comp_of_bijective`. -/
theorem wp_uniformSample_equiv [SampleableType α] [SampleableType β] (e : α ≃ β)
    (post : β → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp ($ᵗ α) (fun x => post (e x)) epost = Std.WP.wp ($ᵗ β) post epost :=
  wp_uniformSample_comp_of_bijective e.bijective post epost

end answerMeasure

end OracleComp.ProgramLogic
