/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import ToMathlib.Control.Monad.RelWP
public import VCVio.ProgramLogic.Unary.WP.Probabilistic
public import VCVio.ProgramLogic.Relational.Quantitative

/-!
# Probability-bounded relational weakest preconditions

This file interprets pairs of oracle computations in the generic relational weakest
precondition interface `VCVio.ProgramLogic.RelWP`, with values in `Prob`, the interval
`Set.Iic (1 : ℝ≥0∞)` of values between `0` and `1`. The relational weakest precondition is
`eRelWP`, the supremum over couplings of the output distributions of the expected value of the
postcondition. When the postcondition takes values in `Prob`, this supremum is at most one and
is therefore again a value in `Prob`.

The instance is scoped: `open scoped OracleComp.Rel.Probabilistic` selects it.

## Main definitions

* `OracleComp.Rel.Probabilistic.rwpVal`: `eRelWP` applied to the `ℝ≥0∞` values of a
  `Prob`-valued postcondition.
* `OracleComp.Rel.Probabilistic.instRelWP_prob`: the `Prob`-valued relational weakest
  precondition given by `rwpVal`.

## Main statements

* `OracleComp.Rel.Probabilistic.rwp_val_eq_eRelWP`: the value of `VCVio.ProgramLogic.rwp` is
  `eRelWP` of the values of the postcondition, by definition.
-/

@[expose] public section

universe u

open VCVio.ProgramLogic
open ENNReal Std.WP OracleComp.Lower

namespace OracleComp.Rel.Probabilistic

variable {ι₁ ι₂ : Type u}
variable {spec₁ : OracleSpec.{u, 0} ι₁} {spec₂ : OracleSpec.{u, 0} ι₂}
variable [OracleSpec.AnswerMeasure spec₁] [OracleSpec.AnswerMeasure spec₂]
variable {α β γ δ : Type}

/-! ## Bound: `eRelWP` on a `Prob`-valued postcondition is at most `1`

The relational expectation of a `Prob`-valued postcondition is at most `1`: every coupling has
total mass at most `1`, and the postcondition is at most `1` at every point. -/

private lemma eRelWP_le_one_of_post_le_one
    (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β)
    (post : α → β → ℝ≥0∞) (hpost : ∀ a b, post a b ≤ 1) :
    OracleComp.ProgramLogic.Relational.eRelWP oa ob post ≤ 1 :=
  OracleComp.ProgramLogic.Relational.eRelWP_le oa ob post 1 hpost

/-- `rwpVal oa ob post` is `eRelWP oa ob` applied to the `ℝ≥0∞` values of the `Prob`-valued
postcondition `post`. It is at most one, and `instRelWP_prob` uses it as the value of its
relational weakest precondition. -/
noncomputable def rwpVal
    (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β)
    (post : α → β → Prob) : ℝ≥0∞ :=
  OracleComp.ProgramLogic.Relational.eRelWP oa ob (fun a b => (post a b).val)

private theorem rwpVal_le_one (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β)
    (post : α → β → Prob) : rwpVal oa ob post ≤ 1 :=
  eRelWP_le_one_of_post_le_one oa ob _ (fun a b => (post a b).val_le_one)

variable [∀ t, Finite (spec₁.Range t)] [∀ t, Finite (spec₂.Range t)]

/-- The `Prob`-valued relational weakest precondition of two oracle computations: `rwpVal`, the
supremum over couplings of the output distributions of the expected value of the postcondition.
The two exception postconditions are ignored. It assumes finite answer types, which the bind
rule `eRelWP_bind_le` needs. Enable with `open scoped OracleComp.Rel.Probabilistic`. -/
noncomputable scoped instance instRelWP_prob :
    VCVio.ProgramLogic.RelWP (OracleComp spec₁) (OracleComp spec₂) Prob
      EStack⟨⟩ EStack⟨⟩ where
  trans oa ob post _epost₁ _epost₂ :=
    ⟨rwpVal oa ob post, by exact rwpVal_le_one oa ob post⟩
  trans_pure a b := by
    intro post _epost₁ _epost₂
    change (post a b).val ≤ rwpVal (pure a : OracleComp spec₁ _) (pure b : OracleComp spec₂ _) post
    rw [rwpVal, OracleComp.ProgramLogic.Relational.eRelWP_pure]
  trans_bind_le {α β γ δ} oa ob f g := by
    intro post _epost₁ _epost₂
    change OracleComp.ProgramLogic.Relational.eRelWP oa ob (fun a b =>
      OracleComp.ProgramLogic.Relational.eRelWP (f a) (g b) (fun x y => (post x y).val)) ≤
        OracleComp.ProgramLogic.Relational.eRelWP (oa >>= f) (ob >>= g)
          (fun x y => (post x y).val)
    exact OracleComp.ProgramLogic.Relational.eRelWP_bind_le
      (spec₁ := spec₁) (spec₂ := spec₂) oa ob f g (fun x y => (post x y).val)
  trans_monotone {α β} oa ob post post' _epost₁ _epost₁' _epost₂ _epost₂' := by
    intro _h₁ _h₂ hpost
    change rwpVal oa ob post ≤ rwpVal oa ob post'
    exact OracleComp.ProgramLogic.Relational.eRelWP_mono
      (spec₁ := spec₁) (spec₂ := spec₂)
      (fun a b => (show (post a b).val ≤ (post' a b).val from hpost a b))

/-! ## Definitional alignment with `eRelWP` (Prob)

The `ℝ≥0∞` value of `VCVio.ProgramLogic.rwp` is `eRelWP` by definition. The quantitative
theorems therefore apply after taking `.val`. -/

/-- Under the `Prob`-valued instance, the `ℝ≥0∞` value of the relational weakest precondition of
`oa` and `ob` for `post`, with both exception postconditions `Lean.Order.bot`, is `eRelWP` of the
values of `post`. The proof is `rfl`. -/
theorem rwp_val_eq_eRelWP
    (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β) (post : α → β → Prob) :
    (VCVio.ProgramLogic.rwp oa ob post Lean.Order.bot Lean.Order.bot).val =
      OracleComp.ProgramLogic.Relational.eRelWP oa ob (fun a b => (post a b).val) := rfl

end OracleComp.Rel.Probabilistic
