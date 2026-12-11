/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.ProgramLogic.Relational.Basic
public import VCVio.ProgramLogic.Unary.WP.Necessary

/-!
# Relational triples from unary triples

This file turns two unary facts into a relational one. Under the necessary reading of
`OracleComp` (`open scoped OracleComp.Necessary`), a core `Std.WP` triple `⦃ True ⦄ oa ⦃ P ⦄`
says that every possible output of `oa` satisfies `P`. If `oa` satisfies `P` and `ob` satisfies
`Q` in this sense, the product coupling of their output distributions gives the relational
triple `RelTriple oa ob (fun a b => P a ∧ Q b)`. The product coupling exists because the output
measure of every `OracleComp` is a probability measure.

The lemmas specialize `relTriple_prod`, which takes its hypotheses as statements about
`support`. Facts proved with core `vcgen` under the necessary reading can then be used in
relational proofs, such as game hops, without proving them again.
`VCVio.ProgramLogic.Relational.HandlerFromUnary` does the same for stateful handlers.

## Main statements

* `OracleComp.ProgramLogic.Relational.relTriple_prod_of_wp`: two necessary weakest
  preconditions give a relational triple on the conjunction of the two postconditions.
* `OracleComp.ProgramLogic.Relational.relTriple_prod_of_triple`: the same from two core triples
  with precondition `True`.
* `OracleComp.ProgramLogic.Relational.relTriple_of_triple_of_implies`: the same with the
  conjunction weakened to any relation it implies.
-/

@[expose] public section

open ENNReal OracleSpec OracleComp
open scoped Std.WP OracleComp.Necessary

universe u

namespace OracleComp.ProgramLogic.Relational

variable {ι₁ : Type u} {ι₂ : Type u}
variable {spec₁ : OracleSpec.{u, 0} ι₁} {spec₂ : OracleSpec.{u, 0} ι₂}
variable [OracleSpec.AnswerMeasure spec₁] [OracleSpec.AnswerMeasure spec₂]
  [∀ t, Countable (spec₁.Range t)] [∀ t, Countable (spec₂.Range t)]
variable {α β : Type}

/-- If every possible output of `oa` satisfies `P` and every possible output of `ob` satisfies
`Q`, stated as necessary weakest preconditions, then the product coupling relates `oa` and `ob`
by `fun a b => P a ∧ Q b`. -/
theorem relTriple_prod_of_wp {oa : OracleComp spec₁ α} {ob : OracleComp spec₂ β}
    {P : α → Prop} {Q : β → Prop} (hP : Std.WP.wp oa P Lean.Order.bot)
    (hQ : Std.WP.wp ob Q Lean.Order.bot) :
    RelTriple oa ob (fun a b => P a ∧ Q b) :=
  relTriple_prod ((OracleComp.Necessary.wp_iff_forall_support oa P).1 hP)
    ((OracleComp.Necessary.wp_iff_forall_support ob Q).1 hQ)

/-- Core-triple version of the product lift. Two independent necessary triples with
precondition `True` combine into a `RelTriple` over the product postcondition. -/
theorem relTriple_prod_of_triple {oa : OracleComp spec₁ α} {ob : OracleComp spec₂ β}
    {P : α → Prop} {Q : β → Prop} (hP : ⦃ True ⦄ oa ⦃ P ⦄) (hQ : ⦃ True ⦄ ob ⦃ Q ⦄) :
    RelTriple oa ob (fun a b => P a ∧ Q b) :=
  relTriple_prod_of_wp (hP.le_wp trivial) (hQ.le_wp trivial)

/-- Relational triples are monotone in the postcondition, so a product coupling can be
weakened to any relation implied by the conjunction of independent postconditions. -/
theorem relTriple_of_triple_of_implies {oa : OracleComp spec₁ α} {ob : OracleComp spec₂ β}
    {P : α → Prop} {Q : β → Prop} {R : RelPost α β}
    (hP : ⦃ True ⦄ oa ⦃ P ⦄) (hQ : ⦃ True ⦄ ob ⦃ Q ⦄)
    (hImp : ∀ a b, P a → Q b → R a b) :
    RelTriple oa ob R :=
  relTriple_post_mono (relTriple_prod_of_triple hP hQ) (fun _ _ ⟨hp, hq⟩ => hImp _ _ hp hq)

/-! ## Smoke tests -/

/-- Smoke test: two independent pure computations compose into a product relational
triple, without touching any coupling machinery by hand. -/
private example (x : α) (y : β) :
    RelTriple (pure x : OracleComp spec₁ α) (pure y : OracleComp spec₂ β)
      (fun a b => a = x ∧ b = y) :=
  relTriple_prod_of_wp (P := fun a => a = x) (Q := fun b => b = y)
    ((OracleComp.Necessary.wp_iff_forall_support _ _).2 (by simp))
    ((OracleComp.Necessary.wp_iff_forall_support _ _).2 (by simp))

/-- Smoke test: using `relTriple_of_triple_of_implies` to project a product coupling onto
any logically weaker relation. -/
private example (x : α) :
    RelTriple (pure x : OracleComp spec₁ α) (pure x : OracleComp spec₁ α) (EqRel α) :=
  relTriple_of_triple_of_implies (P := fun a => a = x) (Q := fun a => a = x)
    ⟨fun _ => (OracleComp.Necessary.wp_iff_forall_support _ _).2 (by simp)⟩
    ⟨fun _ => (OracleComp.Necessary.wp_iff_forall_support _ _).2 (by simp)⟩
    (fun _ _ hP hQ => by dsimp [EqRel]; rw [hP, hQ])

end OracleComp.ProgramLogic.Relational
