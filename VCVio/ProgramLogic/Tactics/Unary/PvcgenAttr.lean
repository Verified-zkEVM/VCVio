/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Tactic.Attr.Register

/-!
# The simp sets of `pvcgen`

Each step of `pvcgen` that rewrites with a fixed list of lemmas takes the list as a simp set
declared here. A simp set is indexed once, when its lemmas are registered, whereas a list of lemmas
in a tactic is elaborated again by every call; and a set names its lemmas once, independently of
the namespaces open where `pvcgen` runs. The lemmas are registered in
`VCVio.ProgramLogic.Tactics.Unary.Pvcgen`, beside the steps that use them.

While `pvcgen` runs, the lemmas of `pvcgen_simp` are in the default simp set, as if each call had
registered them with `attribute [local simp]`: in its finishing step, in the comparison of
postconditions and in the `programs` route. An equation that should not be a global `@[simp]`
lemma, because it changes a normal form that other proofs rely on, can be registered there.

`pvcgen_events` holds the laws of events that `pvcgen` applies to the goal and the hypotheses
before routing, such as the complement of an event. `pvcgen_optionT` reads the event of an
`OptionT` program as an expectation and steps it through the transformer. Its laws match every
event, and every expectation of a bind or a `pure`, in any monad until unification rejects the
monad, so `pvcgen` applies them only when the goal or a hypothesis mentions `OptionT`.

`wp_to_prEvent` reads expectations and triples of indicators as events: `wp oa 𝟙⟦p ·⟧` as
`Pr{let x ← oa}[p x]`, and `⦃r⦄ oa ⦃𝟙⟦p ·⟧⦄` as `r ≤ Pr{let x ← oa}[p x]`. It reverses the
lowerings that `pvcgen` applies, so `pvcgen` uses it only on the goals it leaves. It reverses some
lemmas of the default simp set, and is meant for `simp only [wp_to_prEvent]`.

The sets are declared here, apart from their lemmas, because `register_simp_attr` does not take
effect in the file that declares it.
-/

public section

/-- Program equations that `pvcgen` adds to the default simp set in its finishing steps. -/
register_simp_attr pvcgen_simp

/-- Laws of events that `pvcgen` applies to the goal and the hypotheses before routing. -/
register_simp_attr pvcgen_events

/-- Laws that read the event of an `OptionT` program as an expectation and step it through the
transformer, which `pvcgen` applies after the laws of events when the goal or a hypothesis mentions
`OptionT`. -/
register_simp_attr pvcgen_optionT

/-- Triples and `⊑` bounds as `≤` bounds on an expectation, the first step of `pvcgen`'s
evaluation. -/
register_simp_attr pvcgen_triple

/-- Triples as `⊑` bounds on a `wp`, with a map folded into its postcondition, before `pvcgen`
hands the run of a state or reader transformer back to the transformer. -/
register_simp_attr pvcgen_bridge

/-- Events as expectations and the structural `wp` equations, which `pvcgen` applies before the
equations of uniform draws. -/
register_simp_attr pvcgen_structure

/-- The finite averages of uniform draws, which `pvcgen` applies before the integral forms. -/
register_simp_attr pvcgen_uniform

/-- The exact `wp` equations with which `pvcgen` evaluates a goal: structure, conditionals, loops,
oracle primitives, simulations and the arithmetic of expectations. -/
register_simp_attr pvcgen_wp

/-- Whole runs of standard handlers rewritten into the programs they run. -/
register_simp_attr pvcgen_runs

/-- Queries and simulations in the normal form of the default simp set. -/
register_simp_attr pvcgen_programs

/-- The lemmas and simprocs that `pvcgen`'s finishing `simp` and `simp_all` add to the default simp
set: indicators, sums over finite types, filters of explicit finite sets, and reindexing along a
bijection. -/
register_simp_attr pvcgen_finish

/-- Laws that read expectations and triples of indicators as events, for the goals that `pvcgen`
leaves. -/
register_simp_attr wp_to_prEvent
