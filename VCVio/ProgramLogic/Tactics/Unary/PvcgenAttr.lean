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

The sets are declared here, apart from their lemmas, because `register_simp_attr` does not take
effect in the file that declares it.
-/

public section

/-- Laws of events that `pvcgen` applies to the goal and the hypotheses before routing. -/
register_simp_attr pvcgen_events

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
