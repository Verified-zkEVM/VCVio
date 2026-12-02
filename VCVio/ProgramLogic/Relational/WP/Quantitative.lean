/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import ToMathlib.Control.Monad.RelWP
public import VCVio.ProgramLogic.Relational.Quantitative
public import VCVio.ProgramLogic.Unary.WP.Lower

/-!
# Quantitative relational weakest preconditions

This file interprets pairs of oracle computations in the generic relational weakest
precondition interface `VCVio.ProgramLogic.RelWP`, with values in `ℝ≥0∞`. The relational weakest
precondition of `oa` and `ob` for `post` is `eRelWP oa ob post`: the supremum, over couplings of
the output distributions, of the expected value of `post`. The generic triple
`VCVio.ProgramLogic.RelTriple` with precondition `pre` and both exception postconditions
`Lean.Order.bot` then says `pre ≤ eRelWP oa ob post`. This file also
restates the eRHL rules of `VCVio.ProgramLogic.Relational.Quantitative` for that triple.

`VCVio.ProgramLogic.RelWP` reuses core's assertion lattices and exception postcondition types.
The coupling semantics and the bind rule, which is an inequality in one direction only, are
VCVio's own.

The instance is scoped: `open scoped OracleComp.Rel.Quantitative` selects it. The qualitative
instance (`OracleComp.Rel.Qualitative`) and the instance with values in `Prob`
(`OracleComp.Rel.Probabilistic`) have their own scopes.

## Main definitions

* `OracleComp.Rel.Quantitative.instRelWP`: the `ℝ≥0∞`-valued relational weakest precondition
  given by `eRelWP`.

## Main statements

* `OracleComp.Rel.Quantitative.rwp_eq_eRelWP`: `VCVio.ProgramLogic.rwp` is `eRelWP` by
  definition.
* `OracleComp.Rel.Quantitative.relTriple_iff_eRelWP_le`: the triple is the bound
  `pre ≤ eRelWP oa ob post`.
* `OracleComp.Rel.Quantitative.relTriple_bind`: the sequential composition rule for the triple.
-/

@[expose] public section

open VCVio.ProgramLogic
open ENNReal Std.WP OracleComp.Lower

universe u

namespace OracleComp.Rel.Quantitative

variable {ι₁ ι₂ : Type u}
variable {spec₁ : OracleSpec.{u, 0} ι₁} {spec₂ : OracleSpec.{u, 0} ι₂}
variable [∀ t, Finite (spec₁.Range t)] [∀ t, Finite (spec₂.Range t)]
variable {α β γ δ : Type}

section measureSpec

variable [OracleSpec.AnswerMeasure spec₁] [OracleSpec.AnswerMeasure spec₂]

/-- The `ℝ≥0∞`-valued relational weakest precondition of two oracle computations: `eRelWP`, the
supremum over couplings of the output distributions of the expected value of the postcondition.
The two exception postconditions are ignored, since `OracleComp` has no exceptions. The three
`RelWP` axioms follow from `eRelWP_pure_le`, `eRelWP_bind_le` and `eRelWP_mono`. -/
noncomputable scoped instance instRelWP :
    VCVio.ProgramLogic.RelWP (OracleComp spec₁) (OracleComp spec₂) ℝ≥0∞
      EStack⟨⟩ EStack⟨⟩ where
  trans oa ob post _epost₁ _epost₂ :=
    OracleComp.ProgramLogic.Relational.eRelWP oa ob post
  trans_pure a b := by
    intro post _epost₁ _epost₂
    exact OracleComp.ProgramLogic.Relational.eRelWP_pure_le
      (spec₁ := spec₁) (spec₂ := spec₂) a b post
  trans_bind_le {α β γ δ} oa ob f g := by
    intro post _epost₁ _epost₂
    exact OracleComp.ProgramLogic.Relational.eRelWP_bind_le
      (spec₁ := spec₁) (spec₂ := spec₂) oa ob f g post
  trans_monotone {α β} oa ob post post' _epost₁ _epost₁' _epost₂ _epost₂' := by
    intro _h₁ _h₂ hpost
    exact OracleComp.ProgramLogic.Relational.eRelWP_mono
      (spec₁ := spec₁) (spec₂ := spec₂) hpost

/-! ## Definitional alignment with `eRelWP`

`VCVio.ProgramLogic.rwp` is `eRelWP` by definition. Rewriting
`VCVio.ProgramLogic.rwp _ _ _ _ _` to `eRelWP _ _ _` makes every eRHL theorem in
`VCVio/ProgramLogic/Relational/Quantitative.lean` apply. -/

/-- Under the quantitative instance, the relational weakest precondition of `oa` and `ob` for
`post`, with both exception postconditions `Lean.Order.bot`, is `eRelWP oa ob post`. The proof
is `rfl`. -/
theorem rwp_eq_eRelWP (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β)
    (post : α → β → ℝ≥0∞) :
    VCVio.ProgramLogic.rwp oa ob post Lean.Order.bot Lean.Order.bot =
      OracleComp.ProgramLogic.Relational.eRelWP oa ob post := rfl

/-- Under the quantitative instance, `VCVio.ProgramLogic.RelTriple pre oa ob post` with both
exception postconditions `Lean.Order.bot` is the lower bound `pre ≤ eRelWP oa ob post`. -/
theorem relTriple_iff_eRelWP_le
    (pre : ℝ≥0∞) (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β)
    (post : α → β → ℝ≥0∞) :
    VCVio.ProgramLogic.RelTriple pre oa ob post Lean.Order.bot Lean.Order.bot ↔
      pre ≤ OracleComp.ProgramLogic.Relational.eRelWP oa ob post :=
  Iff.rfl

/-! ## Quantitative `RelTriple` rules -/

/-- Pure rule for the quantitative `VCVio.ProgramLogic.RelTriple` carrier. -/
theorem relTriple_pure (a : α) (b : β) (post : α → β → ℝ≥0∞) :
    VCVio.ProgramLogic.RelTriple (post a b)
      (pure a : OracleComp spec₁ α) (pure b : OracleComp spec₂ β) post
      Lean.Order.bot Lean.Order.bot :=
  OracleComp.ProgramLogic.Relational.eRelWP_pure_le a b post

/-- Consequence rule for the quantitative `VCVio.ProgramLogic.RelTriple` carrier. -/
theorem relTriple_conseq {pre pre' : ℝ≥0∞}
    {oa : OracleComp spec₁ α} {ob : OracleComp spec₂ β}
    {post post' : α → β → ℝ≥0∞}
    (hpre : pre' ≤ pre) (hpost : ∀ a b, post a b ≤ post' a b)
    (h : VCVio.ProgramLogic.RelTriple pre oa ob post Lean.Order.bot Lean.Order.bot) :
    VCVio.ProgramLogic.RelTriple pre' oa ob post' Lean.Order.bot Lean.Order.bot :=
  OracleComp.ProgramLogic.Relational.eRelWP_conseq hpre hpost h

/-- Bind rule for the quantitative `VCVio.ProgramLogic.RelTriple` carrier. -/
theorem relTriple_bind
    {pre : ℝ≥0∞}
    {oa : OracleComp spec₁ α} {ob : OracleComp spec₂ β}
    {fa : α → OracleComp spec₁ γ} {fb : β → OracleComp spec₂ δ}
    {cut : α → β → ℝ≥0∞} {post : γ → δ → ℝ≥0∞}
    (hxy : VCVio.ProgramLogic.RelTriple pre oa ob cut Lean.Order.bot Lean.Order.bot)
    (hfg : ∀ a b, VCVio.ProgramLogic.RelTriple (cut a b) (fa a) (fb b) post
      Lean.Order.bot Lean.Order.bot) :
    VCVio.ProgramLogic.RelTriple pre (oa >>= fa) (ob >>= fb) post
      Lean.Order.bot Lean.Order.bot :=
  OracleComp.ProgramLogic.Relational.eRelWP_bind_rule hxy hfg

/-- Uniform sampling under a bijection for the quantitative
`VCVio.ProgramLogic.RelTriple` carrier. -/
theorem relTriple_uniformSample_bij [SampleableType α]
    {f : α → α} (hf : Function.Bijective f) (post : α → α → ℝ≥0∞)
    {pre : ℝ≥0∞}
    (hpre : pre ≤ OracleComp.ProgramLogic.wp ($ᵗ α : ProbComp α) (fun a => post a (f a))) :
    VCVio.ProgramLogic.RelTriple pre ($ᵗ α : ProbComp α) ($ᵗ α : ProbComp α) post
      Lean.Order.bot Lean.Order.bot :=
  OracleComp.ProgramLogic.Relational.eRelWP_uniformSample_bij hf post hpre

/-- Identity coupling for uniform sampling under the quantitative
`VCVio.ProgramLogic.RelTriple` carrier. -/
theorem relTriple_uniformSample_refl [SampleableType α]
    (post : α → α → ℝ≥0∞) :
    VCVio.ProgramLogic.RelTriple
      (OracleComp.ProgramLogic.wp ($ᵗ α : ProbComp α) (fun a => post a a))
      ($ᵗ α : ProbComp α) ($ᵗ α : ProbComp α) post
      Lean.Order.bot Lean.Order.bot :=
  relTriple_uniformSample_bij Function.bijective_id post le_rfl

end measureSpec

section oracleQuery

variable [OracleSpec.UniformAnswerMeasure spec₁]

/-- Oracle query under a bijection for the quantitative
`VCVio.ProgramLogic.RelTriple` carrier. -/
theorem relTriple_query_bij (t : spec₁.Domain)
    {f : spec₁.Range t → spec₁.Range t}
    (hf : Function.Bijective f)
    (post : spec₁.Range t → spec₁.Range t → ℝ≥0∞)
    {pre : ℝ≥0∞}
    (hpre : pre ≤ OracleComp.ProgramLogic.wp
        (liftM (HasQuery.query (spec := spec₁) (m := OracleComp spec₁) t) :
          OracleComp spec₁ (spec₁.Range t)) (fun a => post a (f a))) :
    VCVio.ProgramLogic.RelTriple pre
      (liftM (HasQuery.query (spec := spec₁) (m := OracleComp spec₁) t) :
        OracleComp spec₁ (spec₁.Range t))
      (liftM (HasQuery.query (spec := spec₁) (m := OracleComp spec₁) t) :
        OracleComp spec₁ (spec₁.Range t)) post
      Lean.Order.bot Lean.Order.bot :=
  OracleComp.ProgramLogic.Relational.eRelWP_query_bij t hf post hpre

/-- Identity coupling for oracle queries under the quantitative
`VCVio.ProgramLogic.RelTriple` carrier. -/
theorem relTriple_query_refl (t : spec₁.Domain)
    (post : spec₁.Range t → spec₁.Range t → ℝ≥0∞) :
    VCVio.ProgramLogic.RelTriple
      (OracleComp.ProgramLogic.wp
        (liftM (HasQuery.query (spec := spec₁) (m := OracleComp spec₁) t) :
          OracleComp spec₁ (spec₁.Range t)) (fun a => post a a))
      (liftM (HasQuery.query (spec := spec₁) (m := OracleComp spec₁) t) :
        OracleComp spec₁ (spec₁.Range t))
      (liftM (HasQuery.query (spec := spec₁) (m := OracleComp spec₁) t) :
        OracleComp spec₁ (spec₁.Range t)) post
      Lean.Order.bot Lean.Order.bot :=
  relTriple_query_bij t Function.bijective_id post le_rfl

end oracleQuery

end OracleComp.Rel.Quantitative
