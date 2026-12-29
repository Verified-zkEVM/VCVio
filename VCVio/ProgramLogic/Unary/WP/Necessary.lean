/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Control.Monad.Support.WP
public import Std.WP
public import VCVio.ProgramLogic.Unary.HoarePropTriple

/-!
# Necessary weakest preconditions for oracle computations

This file defines the necessary reading of `OracleComp spec`, which is `Prop`-valued: `wp oa post`
holds when `post` holds at every possible output of `oa`
(`OracleComp.Necessary.wp_iff_forall_support`). The possible outputs `support oa` are those
reached when each query may return any answer of its type. The reading therefore does not depend
on a probability distribution on the answers. A core triple `⦃ P ⦄ oa ⦃ post ⦄` states that, when
`P` holds, every possible output of `oa` satisfies `post`. Enable the reading with
`open scoped OracleComp.Necessary`.

The reading is PolyFun's demonic support interpretation `MonadAttach.toWPMonadDemonic`.
`VCVio.ProgramLogic.Unary.HoarePropTriple` states the same characterization without opening the
scope. Under `[OracleSpec.UniformAnswerMeasure spec]`, `wp oa post` holds exactly when `post` holds
with probability one (`OracleComp.WP.Coherence.wp_qual_iff_wp_prob_indicator_eq_one`).

## Main definitions

* `OracleComp.Necessary.instWP`: the necessary reading, as a scoped `Std.WP.WPMonad` instance.

## Main statements

* `OracleComp.Necessary.wp_iff_forall_support`: `wp oa post` holds exactly when `post` holds at
  every possible output of `oa`.
* `OracleComp.Necessary.Spec.query`, `OracleComp.Necessary.Spec.monadLift_query`: rules for core
  `vcgen`. A query may return any answer, and its precondition is `∀ u, post u`.
-/

@[expose] public section

universe u

open Std.WP

namespace OracleComp.Necessary

variable {ι : Type u} {spec : OracleSpec ι}
variable {α β : Type}

/-- The necessary reading of `OracleComp spec`: `wp oa post` holds when `post` holds at every
possible output of `oa`. There is no exception postcondition (`EStack⟨⟩`). Opening the scope
selects it over the expectation reading. -/
noncomputable scoped instance (priority := 1100) instWP :
    Std.WP.WPMonad (OracleComp spec) Prop EStack⟨⟩ :=
  MonadAttach.toWPMonadDemonic

/-- In the necessary reading, `wp oa post` holds exactly when `post` holds at every possible
output of `oa`. -/
theorem wp_iff_forall_support (oa : OracleComp spec α) (post : α → Prop) :
    Std.WP.wp oa post Lean.Order.bot ↔ ∀ a ∈ support oa, post a :=
  iff_of_eq (MonadAttach.toWPMonadDemonic_wp oa post _)

/-- A lifted primitive query may return any answer. This is the form `vcgen` reaches from
`liftM (OracleSpec.query t)` once it unfolds the `MonadLiftT` chain. -/
@[spec]
theorem Spec.monadLift_query (t : spec.Domain) (post : spec.Range t → Prop)
    {epost : EStack⟨⟩} :
    Triple (MonadLift.monadLift (liftM (OracleSpec.query t) : OracleQuery spec (spec.Range t)) :
      OracleComp spec (spec.Range t)) (∀ u, post u) post epost :=
  (MonadAttach.toWPMonadDemonic_triple_iff _ _ post epost).mpr fun h u _ => h u

/-- A query issued through `HasQuery` may return any answer. -/
@[spec]
theorem Spec.query (t : spec.Domain) (post : spec.Range t → Prop) {epost : EStack⟨⟩} :
    Triple (HasQuery.query t : OracleComp spec (spec.Range t)) (∀ u, post u) post epost :=
  (MonadAttach.toWPMonadDemonic_triple_iff _ _ post epost).mpr fun h u _ => h u

end OracleComp.Necessary
