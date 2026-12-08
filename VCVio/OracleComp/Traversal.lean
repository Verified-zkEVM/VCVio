/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.OracleComp.ReachableWhen
public import PolyFun.PFunctor.Free.Cursor

/-!
# Traversing Possible Paths of a Computation

This file defines predicates that say whether all paths, or some path, of an `OracleComp`
satisfy a predicate on the queries made and a predicate on the final output, when each oracle
answer is restricted to a given set of possible outputs.

The predicates are phrased in terms of `PFunctor.FreeM.Cursor`: a cursor is a typed path prefix
into the underlying free-monad tree, so quantifying over cursors whose recorded directions stay
within the possible outputs simultaneously reaches every demanded query node (via non-terminal
cursors) and every reachable final output (via terminal cursors). The generic PolyFun predicates
`PFunctor.TraceList.DirectionsWithin` and `PFunctor.FreeM.RootSatisfies` express the trace filter
and the demand made by the selected residual root.

It also relates the output-only predicates to the set `OracleComp.reachableWhen`. Proofs use
these equivalences to move between the path view and the reachable-output view.

## Main definitions

* `OracleComp.allPathsSatisfy queryPred outputPred possibleOutputs oa`: on every path, every
  query input satisfies `queryPred` and the output satisfies `outputPred`.
* `OracleComp.somePathSatisfies`: some path reaches a query input satisfying `queryPred` or an
  output satisfying `outputPred`.
* `OracleComp.allOutputsSatisfyWhen`, `OracleComp.someOutputSatisfiesWhen`: the same predicates
  on outputs only.

## Main statements

* `OracleComp.allPathsSatisfy_bind_iff`, `OracleComp.somePathSatisfies_bind_iff`: the
  predicates on `oa >>= ob` in terms of `oa` and `ob`.
* `OracleComp.allOutputsSatisfyWhen_iff_reachableWhen`,
  `OracleComp.someOutputSatisfiesWhen_iff_reachableWhen`: the output-only predicates in terms of
  `OracleComp.reachableWhen`.
-/

@[expose] public section

open OracleSpec

/- Lean 4.33 checks the `Idx`/dependent-pair conversion at implicit transparency when
rewriting trace cons cells. -/
attribute [local implicit_reducible] PFunctor.Idx

universe u v

open scoped OracleSpec.PrimitiveQuery

namespace OracleComp

open PFunctor

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α β γ : Type v}

/-- Given that oracle outputs are bounded by `possibleOutputs`, every reachable query input in the
computation satisfies `queryPred`, and every reachable pure output satisfies `outputPred`.

Phrased as: every cursor into the computation whose recorded directions stay within
`possibleOutputs` satisfies its root demand (`PFunctor.FreeM.RootSatisfies`). Non-terminal cursors
reach every demanded query node, including nodes with no possible continuation below them,
while terminal cursors reach every possible final output. -/
def allPathsSatisfy (queryPred : spec.Domain → Prop) (outputPred : α → Prop)
    (possibleOutputs : (x : spec.Domain) → Set (spec.Range x))
    (oa : OracleComp spec α) : Prop :=
  ∀ c : PFunctor.FreeM.Cursor oa,
    TraceList.DirectionsWithin possibleOutputs c.trace →
      FreeM.RootSatisfies queryPred outputPred c.residual

/-- Given that oracle outputs are bounded by `possibleOutputs`, some reachable query input in the
computation satisfies `queryPred`, or some reachable pure output satisfies `outputPred`.

Phrased as: some cursor into the computation whose recorded directions stay within
`possibleOutputs` satisfies its root demand (`PFunctor.FreeM.RootSatisfies`). -/
def somePathSatisfies (queryPred : spec.Domain → Prop) (outputPred : α → Prop)
    (possibleOutputs : (x : spec.Domain) → Set (spec.Range x))
    (oa : OracleComp spec α) : Prop :=
  ∃ c : PFunctor.FreeM.Cursor oa,
    TraceList.DirectionsWithin possibleOutputs c.trace ∧
      FreeM.RootSatisfies queryPred outputPred c.residual

/-- Output-only view of [`OracleComp.allPathsSatisfy`]: every output reachable under
`possibleOutputs` satisfies `outputPred`. -/
def allOutputsSatisfyWhen (outputPred : α → Prop)
    (possibleOutputs : (x : spec.Domain) → Set (spec.Range x))
    (oa : OracleComp spec α) : Prop :=
  allPathsSatisfy (fun _ => True) outputPred possibleOutputs oa

/-- Output-only view of [`OracleComp.somePathSatisfies`]: some output reachable under
`possibleOutputs` satisfies `outputPred`. -/
def someOutputSatisfiesWhen (outputPred : α → Prop)
    (possibleOutputs : (x : spec.Domain) → Set (spec.Range x))
    (oa : OracleComp spec α) : Prop :=
  somePathSatisfies (fun _ => False) outputPred possibleOutputs oa

variable {queryPred : spec.Domain → Prop} {outputPred : α → Prop}
  {possibleOutputs : (x : spec.Domain) → Set (spec.Range x)}

@[simp]
lemma allPathsSatisfy_pure (x : α) :
    allPathsSatisfy queryPred outputPred possibleOutputs (pure x : OracleComp spec α) =
      outputPred x := by
  refine propext ⟨fun h => h (PFunctor.FreeM.Cursor.root _) (by simp), fun h c hw => ?_⟩
  obtain ⟨res, sp⟩ := c
  cases sp
  exact h

@[simp]
lemma somePathSatisfies_pure (x : α) :
    somePathSatisfies queryPred outputPred possibleOutputs (pure x : OracleComp spec α) =
      outputPred x := by
  refine propext ⟨fun ⟨c, _, hc⟩ => ?_, fun h => ⟨PFunctor.FreeM.Cursor.root _, by simp, h⟩⟩
  obtain ⟨res, sp⟩ := c
  cases sp
  exact hc

lemma allPathsSatisfy_query_bind (q : spec.Domain)
    (oa : spec.Range q → OracleComp spec α) :
    allPathsSatisfy queryPred outputPred possibleOutputs
        ((query q : OracleComp spec _) >>= oa) ↔
      queryPred q ∧
        ∀ x ∈ possibleOutputs q,
          allPathsSatisfy queryPred outputPred possibleOutputs (oa x) := by
  change allPathsSatisfy queryPred outputPred possibleOutputs
      (PFunctor.FreeM.liftBind q oa) ↔ _
  constructor
  · intro h
    refine ⟨h (PFunctor.FreeM.Cursor.root _) (by simp), fun u hu c hc => ?_⟩
    exact h (PFunctor.FreeM.Cursor.down u c)
      (by
        simp only [PFunctor.FreeM.Cursor.trace_down, TraceList.directionsWithin_cons]
        exact ⟨hu, hc⟩)
  · rintro ⟨hq, h⟩ ⟨res, sp⟩ hw
    cases sp with
    | root => exact hq
    | down answer tail =>
        simp only [show (⟨res, PFunctor.FreeM.Cursor.Spine.down answer tail⟩ :
          PFunctor.FreeM.Cursor _) = PFunctor.FreeM.Cursor.down answer ⟨res, tail⟩ from rfl,
          PFunctor.FreeM.Cursor.trace_down, TraceList.directionsWithin_cons] at hw ⊢
        exact h answer hw.1 ⟨res, tail⟩ hw.2

lemma somePathSatisfies_query_bind (q : spec.Domain)
    (oa : spec.Range q → OracleComp spec α) :
    somePathSatisfies queryPred outputPred possibleOutputs
        ((query q : OracleComp spec _) >>= oa) ↔
      queryPred q ∨
        ∃ x ∈ possibleOutputs q,
          somePathSatisfies queryPred outputPred possibleOutputs (oa x) := by
  change somePathSatisfies queryPred outputPred possibleOutputs
      (PFunctor.FreeM.liftBind q oa) ↔ _
  constructor
  · rintro ⟨⟨res, sp⟩, hw, hc⟩
    cases sp with
    | root => exact Or.inl hc
    | down answer tail =>
        simp only [show (⟨res, PFunctor.FreeM.Cursor.Spine.down answer tail⟩ :
          PFunctor.FreeM.Cursor _) = PFunctor.FreeM.Cursor.down answer ⟨res, tail⟩ from rfl,
          PFunctor.FreeM.Cursor.trace_down, TraceList.directionsWithin_cons] at hw hc
        exact Or.inr ⟨answer, hw.1, ⟨res, tail⟩, hw.2, hc⟩
  · rintro (hq | ⟨u, hu, c, hw, hc⟩)
    · exact ⟨PFunctor.FreeM.Cursor.root _, by simp, hq⟩
    · refine ⟨PFunctor.FreeM.Cursor.down u c, ?_, hc⟩
      simp only [PFunctor.FreeM.Cursor.trace_down, TraceList.directionsWithin_cons]
      exact ⟨hu, hw⟩

/-- Every output of `oa` reachable under `possibleOutputs` satisfies `outputPred` exactly when
`outputPred` holds throughout `oa.reachableWhen ⟨possibleOutputs⟩`. -/
lemma allOutputsSatisfyWhen_iff_reachableWhen (outputPred : α → Prop)
    (possibleOutputs : (x : spec.Domain) → Set (spec.Range x)) (oa : OracleComp spec α) :
    allOutputsSatisfyWhen outputPred possibleOutputs oa ↔
      ∀ x ∈ oa.reachableWhen ⟨possibleOutputs⟩, outputPred x := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [OracleComp.allOutputsSatisfyWhen]
  | query_bind q oa ih =>
      simp only [OracleComp.allOutputsSatisfyWhen, OracleComp.allPathsSatisfy_query_bind,
        true_and, OracleComp.reachableWhen_query_bind, Set.mem_iUnion, exists_prop] at ih ⊢
      grind

/-- Some output of `oa` reachable under `possibleOutputs` satisfies `outputPred` exactly when
`outputPred` holds at some point of `oa.reachableWhen ⟨possibleOutputs⟩`. -/
lemma someOutputSatisfiesWhen_iff_reachableWhen (outputPred : α → Prop)
    (possibleOutputs : (x : spec.Domain) → Set (spec.Range x)) (oa : OracleComp spec α) :
    someOutputSatisfiesWhen outputPred possibleOutputs oa ↔
      ∃ x ∈ oa.reachableWhen ⟨possibleOutputs⟩, outputPred x := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [OracleComp.someOutputSatisfiesWhen]
  | query_bind q oa ih =>
      simp only [OracleComp.someOutputSatisfiesWhen, OracleComp.somePathSatisfies_query_bind,
        false_or, OracleComp.reachableWhen_query_bind, Set.mem_iUnion, exists_prop] at ih ⊢
      grind

/-- A bind satisfies a universal path property exactly when every path of the first computation
leads to a continuation that also satisfies that path property. -/
@[simp]
lemma allPathsSatisfy_bind_iff
    (queryPred : spec.Domain → Prop) (outputPred : β → Prop)
    (possibleOutputs : (x : spec.Domain) → Set (spec.Range x))
    (oa : OracleComp spec α) (ob : α → OracleComp spec β) :
    allPathsSatisfy queryPred outputPred possibleOutputs (oa >>= ob) ↔
      allPathsSatisfy queryPred
        (fun x => allPathsSatisfy queryPred outputPred possibleOutputs (ob x))
        possibleOutputs oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [pure_bind]
  | query_bind q oa ih => simp [monad_norm, OracleComp.allPathsSatisfy_query_bind, ih]

/-- A universal path property is monotone in the query and output predicates, and antitone in the
sets of possible outputs. -/
lemma allPathsSatisfy_mono {queryPred' : spec.Domain → Prop} {outputPred' : α → Prop}
    {possibleOutputs' : (x : spec.Domain) → Set (spec.Range x)}
    (hq : ∀ q, queryPred q → queryPred' q) (ho : ∀ x, outputPred x → outputPred' x)
    (hp : ∀ q, possibleOutputs' q ⊆ possibleOutputs q) {oa : OracleComp spec α}
    (h : allPathsSatisfy queryPred outputPred possibleOutputs oa) :
    allPathsSatisfy queryPred' outputPred' possibleOutputs' oa := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    rw [allPathsSatisfy_pure] at h ⊢
    exact ho x h
  | query_bind q oa ih =>
    obtain ⟨hq', hrest⟩ := (allPathsSatisfy_query_bind q oa).1 h
    exact (allPathsSatisfy_query_bind q oa).2
      ⟨hq q hq', fun x hx => ih x (hrest x (hp q hx))⟩

/-- Two universal path properties under the same possible outputs hold together exactly when
their conjunction does. -/
lemma allPathsSatisfy_and {queryPred' : spec.Domain → Prop} {outputPred' : α → Prop}
    {oa : OracleComp spec α} :
    allPathsSatisfy (fun q => queryPred q ∧ queryPred' q) (fun x => outputPred x ∧ outputPred' x)
        possibleOutputs oa ↔
      allPathsSatisfy queryPred outputPred possibleOutputs oa ∧
        allPathsSatisfy queryPred' outputPred' possibleOutputs oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp only [allPathsSatisfy_pure]
  | query_bind q oa ih =>
    simp only [allPathsSatisfy_query_bind, ih, imp_and, forall_and, and_and_and_comm]

/-- A bind satisfies an existential path property exactly when either the first computation
already satisfies it on some path, or one reachable continuation does. -/
@[simp]
lemma somePathSatisfies_bind_iff
    (queryPred : spec.Domain → Prop) (outputPred : β → Prop)
    (possibleOutputs : (x : spec.Domain) → Set (spec.Range x))
    (oa : OracleComp spec α) (ob : α → OracleComp spec β) :
    somePathSatisfies queryPred outputPred possibleOutputs (oa >>= ob) ↔
      somePathSatisfies queryPred
        (fun x => somePathSatisfies queryPred outputPred possibleOutputs (ob x))
        possibleOutputs oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [pure_bind]
  | query_bind q oa ih => simp [monad_norm, OracleComp.somePathSatisfies_query_bind, ih]

/-- Output-only specialization of [`OracleComp.allPathsSatisfy_bind_iff`]. -/
@[simp]
lemma allOutputsSatisfyWhen_bind_iff (outputPred : β → Prop)
    (possibleOutputs : (x : spec.Domain) → Set (spec.Range x))
    (oa : OracleComp spec α) (ob : α → OracleComp spec β) :
    (oa >>= ob).allOutputsSatisfyWhen outputPred possibleOutputs ↔
      oa.allOutputsSatisfyWhen
        (fun x => (ob x).allOutputsSatisfyWhen outputPred possibleOutputs)
        possibleOutputs := by
  simp only [allOutputsSatisfyWhen, allPathsSatisfy_bind_iff]

/-- Output-only specialization of [`OracleComp.somePathSatisfies_bind_iff`]. -/
@[simp]
lemma someOutputSatisfiesWhen_bind_iff (outputPred : β → Prop)
    (possibleOutputs : (x : spec.Domain) → Set (spec.Range x))
    (oa : OracleComp spec α) (ob : α → OracleComp spec β) :
    (oa >>= ob).someOutputSatisfiesWhen outputPred possibleOutputs ↔
      oa.someOutputSatisfiesWhen
        (fun x => (ob x).someOutputSatisfiesWhen outputPred possibleOutputs)
        possibleOutputs := by
  simp only [someOutputSatisfiesWhen, somePathSatisfies_bind_iff]

/-- Output-only bind rule phrased directly in terms of reachable intermediate outputs. -/
lemma allOutputsSatisfyWhen_bind_iff_reachableWhen (outputPred : β → Prop)
    (possibleOutputs : (x : spec.Domain) → Set (spec.Range x))
    (oa : OracleComp spec α) (ob : α → OracleComp spec β) :
    (oa >>= ob).allOutputsSatisfyWhen outputPred possibleOutputs ↔
      ∀ x ∈ oa.reachableWhen ⟨possibleOutputs⟩,
        (ob x).allOutputsSatisfyWhen outputPred possibleOutputs := by
  rw [OracleComp.allOutputsSatisfyWhen_bind_iff]
  simp [OracleComp.allOutputsSatisfyWhen_iff_reachableWhen]

/-- Existential output bind rule phrased directly in terms of reachable intermediate outputs. -/
lemma someOutputSatisfiesWhen_bind_iff_reachableWhen (outputPred : β → Prop)
    (possibleOutputs : (x : spec.Domain) → Set (spec.Range x))
    (oa : OracleComp spec α) (ob : α → OracleComp spec β) :
    (oa >>= ob).someOutputSatisfiesWhen outputPred possibleOutputs ↔
      ∃ x ∈ oa.reachableWhen ⟨possibleOutputs⟩,
        (ob x).someOutputSatisfiesWhen outputPred possibleOutputs := by
  rw [OracleComp.someOutputSatisfiesWhen_bind_iff]
  simp [OracleComp.someOutputSatisfiesWhen_iff_reachableWhen]

end OracleComp
