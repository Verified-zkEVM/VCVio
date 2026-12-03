/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import ToMathlib.Control.Monad.RelWP
public import VCVio.ProgramLogic.Relational.Basic

/-!
# Qualitative relational weakest preconditions

This file interprets pairs of oracle computations in the generic relational weakest
precondition interface `VCVio.ProgramLogic.RelWP`, with values in `Prop`. The relational weakest
precondition of `oa` and `ob` for a relation `post` is `CouplingPost oa ob post`: some coupling
of the output distributions gives probability 1 to `post`. This is a statement about output
distributions, not only about the sets of possible outputs. With this instance, the generic
triple `VCVio.ProgramLogic.RelTriple` with precondition `True` and both exception postconditions
`Lean.Order.bot` is the relational triple `OracleComp.ProgramLogic.Relational.RelTriple` of
`VCVio.ProgramLogic.Relational.Basic`.

The instance is scoped: `open scoped OracleComp.Rel.Qualitative` selects it.

## Main definitions

* `OracleComp.Rel.Qualitative.instRelWP`: the `Prop`-valued relational weakest precondition
  given by `CouplingPost`.

## Main statements

* `OracleComp.Rel.Qualitative.rwp_eq_couplingPost`: `VCVio.ProgramLogic.rwp` is `CouplingPost`
  by definition.
* `OracleComp.Rel.Qualitative.relTriple_iff_relTriple_basic`: the generic triple with
  precondition `True` is `OracleComp.ProgramLogic.Relational.RelTriple`.
-/

@[expose] public section

universe u

open Std.WP

namespace OracleComp.Rel.Qualitative

variable {ι₁ ι₂ : Type u}
variable {spec₁ : OracleSpec.{u, 0} ι₁} {spec₂ : OracleSpec.{u, 0} ι₂}
variable [OracleSpec.AnswerMeasure spec₁] [OracleSpec.AnswerMeasure spec₂]
  [∀ t, Countable (spec₁.Range t)] [∀ t, Countable (spec₂.Range t)]
variable {α β : Type}

/-- The `Prop`-valued relational weakest precondition of two oracle computations: some coupling of
their output distributions gives probability 1 to the postcondition (`CouplingPost`). The two
exception postconditions are ignored, since `OracleComp` has no exceptions. Enable with
`open scoped OracleComp.Rel.Qualitative`. -/
noncomputable scoped instance instRelWP :
    VCVio.ProgramLogic.RelWP (OracleComp spec₁) (OracleComp spec₂) Prop
      EStack⟨⟩ EStack⟨⟩ where
  trans oa ob post _epost₁ _epost₂ :=
    OracleComp.ProgramLogic.Relational.CouplingPost oa ob post
  trans_pure a b post _epost₁ _epost₂ :=
    (MAlgRelOrdered.rwp_pure (m₁ := OracleComp spec₁) (m₂ := OracleComp spec₂) (l := Prop)
      a b post).symm.le
  trans_bind_le oa ob f g post _epost₁ _epost₂ :=
    MAlgRelOrdered.rwp_bind_le (m₁ := OracleComp spec₁) (m₂ := OracleComp spec₂) (l := Prop)
      oa ob f g post
  trans_monotone _oa _ob _post _post' _epost₁ _epost₁' _epost₂ _epost₂'
      _h₁ _h₂ hpost :=
    MAlgRelOrdered.rwp_mono (m₁ := OracleComp spec₁) (m₂ := OracleComp spec₂)
      (l := Prop) hpost

/-! ## Definitional alignment with `CouplingPost`

`VCVio.ProgramLogic.rwp` is `CouplingPost` by definition. Rewriting
`VCVio.ProgramLogic.rwp _ _ _ _ _` to `CouplingPost _ _ _` makes every pRHL theorem in
`VCVio/ProgramLogic/Relational/Basic.lean` apply. -/

/-- Under the qualitative instance, the relational weakest precondition of `oa` and `ob` for
`post`, with both exception postconditions `Lean.Order.bot`, is `CouplingPost oa ob post`. The
proof is `rfl`. -/
theorem rwp_eq_couplingPost (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β)
    (post : α → β → Prop) :
    VCVio.ProgramLogic.rwp oa ob post Lean.Order.bot Lean.Order.bot =
      OracleComp.ProgramLogic.Relational.CouplingPost oa ob post := rfl

/-- The generic triple `VCVio.ProgramLogic.RelTriple` with precondition `True` and both exception
postconditions `Lean.Order.bot` is the relational triple
`OracleComp.ProgramLogic.Relational.RelTriple`. The proof is `Iff.rfl`. -/
theorem relTriple_iff_relTriple_basic
    (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β)
    (R : OracleComp.ProgramLogic.Relational.RelPost α β) :
    VCVio.ProgramLogic.RelTriple True oa ob R Lean.Order.bot Lean.Order.bot ↔
      OracleComp.ProgramLogic.Relational.RelTriple oa ob R :=
  Iff.rfl

end OracleComp.Rel.Qualitative
