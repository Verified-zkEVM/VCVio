/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Oleksandr Vovkotrub
-/

module

public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.SimSemantics.StateT.Basic

/-!
# Projecting the state of a `StateT` simulation

This file lets a proof replace a stateful handler by a simpler one when a projection of the state
agrees. Suppose `impl₁` and `impl₂` are handlers in `StateT σ₁ m` and `StateT σ₂ m`, and
`proj : σ₁ → σ₂` forgets part of the state, such as a log or a counter. If one query of `impl₁`
followed by `proj` on the final state equals the same query of `impl₂` started from the projected
state, then the same holds for the run of every oracle computation. The equality holds in any
lawful monad `m`. Variants allow the query condition to hold only on states satisfying an
invariant that `impl₁` preserves, or only in distribution for handlers in `StateT σ ProbComp`.

The file also builds two handlers whose runs project to a base run: `QueryImpl.extendState` adds
bookkeeping state that the base handler never reads, and `QueryImpl.fixSndStateT` moves a
read-only component out of the threaded state.

## Main definitions

* `QueryImpl.StateOrnament decorated base`: an invariant and a projection under which every query
  of `decorated` projects to the same query of `base`.
* `QueryImpl.fixSndStateT impl q₀`: the handler on `σ` that runs `impl` on `σ × Q` with second
  component `q₀` and discards the second component of the final state.
* `QueryImpl.extendState so aux`: the handler on `σ × Q` that answers like `so` on `σ` and updates
  the auxiliary component `Q` with `aux`.
* `QueryImpl.extendStateLeft so aux`: the same with the auxiliary component on the left.

## Main statements

* `OracleComp.map_run_simulateQ_eq_of_query_map_eq`: if every query of `impl₁` followed by `proj`
  equals the query of `impl₂` from the projected state, the same holds for whole runs.
* `OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'`: the same when the query condition holds
  only on states satisfying an invariant that every query of `impl₁` preserves.
* `OracleComp.evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq`: the same for handlers
  in `StateT σ ProbComp` whose queries agree only in distribution (`=ᵈ`).
* `OracleComp.run'_simulateQ_eq_of_query_map_eq` and the other `run'` corollaries: the outputs
  of the two runs are equal.
* `QueryImpl.StateOrnament.run_eq`: a state ornament projects whole runs of `decorated` onto runs
  of `base`.
* `OracleComp.simulateQ_run_eq_of_snd_invariant`: if no query changes the second component `q₀`,
  the run of `impl` from `(s, q₀)` is the run of `QueryImpl.fixSndStateT impl q₀` from `s`, with
  `q₀` put back into the final state.
* `OracleComp.extendState_run_proj_eq`: dropping the auxiliary state from a run of
  `QueryImpl.extendState so aux` gives the run of `so`.

## Implementation notes

This file imports no `ProgramLogic` file. The relational forms of these statements are in
`VCVio/ProgramLogic/Relational/SimulateQ.lean`.
-/

@[expose] public section

universe u v

open OracleSpec

namespace OracleComp

variable {α : Type u}

/-! ## State-projection: all states -/

/-- If each query of `impl₁` from a state `s`, with `proj` applied to its final state, equals the
same query of `impl₂` from `proj s`, then the run of any oracle computation under `impl₁`, with
`proj` applied to its final state, equals its run under `impl₂` from the projected state. Use it
to replace a handler by one that keeps less state. -/
theorem map_run_simulateQ_eq_of_query_map_eq
    {ι : Type u} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {σ₁ σ₂ : Type _}
    (impl₁ : QueryImpl spec (StateT σ₁ m))
    (impl₂ : QueryImpl spec (StateT σ₂ m))
    (proj : σ₁ → σ₂)
    (hproj : ∀ t s,
      Prod.map id proj <$> (impl₁ t).run s = (impl₂ t).run (proj s))
    (oa : OracleComp spec α) (s : σ₁) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s =
      (simulateQ impl₂ oa).run (proj s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x =>
      simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
      rw [← hproj t s, bind_map_left]
      exact bind_congr fun x => by simpa using ih x.1 x.2

/-- `run'` projection corollary of `map_run_simulateQ_eq_of_query_map_eq`. -/
theorem run'_simulateQ_eq_of_query_map_eq
    {ι : Type u} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {σ₁ σ₂ : Type _}
    (impl₁ : QueryImpl spec (StateT σ₁ m))
    (impl₂ : QueryImpl spec (StateT σ₂ m))
    (proj : σ₁ → σ₂)
    (hproj : ∀ t s,
      Prod.map id proj <$> (impl₁ t).run s = (impl₂ t).run (proj s))
    (oa : OracleComp spec α) (s : σ₁) :
    (simulateQ impl₁ oa).run' s = (simulateQ impl₂ oa).run' (proj s) := by
  have hmap := congrArg (fun p => Prod.fst <$> p)
    (map_run_simulateQ_eq_of_query_map_eq impl₁ impl₂ proj hproj oa s)
  simpa [StateT.run'_eq, Functor.map_map, Function.comp_def] using hmap

/-- **State projection in distribution.** If every query of
`impl₁ : QueryImpl spec (StateT σ₁ ProbComp)`, with `proj : σ₁ → σ₂` applied to its final state,
has the same distribution as the query of `impl₂` from the projected state, then the same holds
for the run of every oracle computation. This is the distributional form of
`OracleComp.map_run_simulateQ_eq_of_query_map_eq`. It applies when `impl₁` makes an extra random
draw that never fails and does not affect the answer, such as a trapdoor sample that is only
written to the state: the draw breaks equality of computations but not equality of
distributions. -/
theorem evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    {ι : Type} {spec : OracleSpec ι}
    {σ₁ σ₂ : Type} {α : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (proj : σ₁ → σ₂)
    (hproj : ∀ t s,
      (Prod.map id proj <$> (impl₁ t).run s) =ᵈ ((impl₂ t).run (proj s)))
    (oa : OracleComp spec α) (s : σ₁) :
    (Prod.map id proj <$> (simulateQ impl₁ oa).run s) =ᵈ ((simulateQ impl₂ oa).run (proj s)) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
      refine (EvalDistEq.bind_right ((impl₁ t).run s) (fun x => ih x.1 x.2)).trans ?_
      rw [show ((impl₁ t).run s >>= fun x => (simulateQ impl₂ (oa x.1)).run (proj x.2))
            = ((Prod.map id proj <$> (impl₁ t).run s) >>= fun x =>
                (simulateQ impl₂ (oa x.1)).run x.2) from by
        rw [bind_map_left]; rfl]
      exact (hproj t s).bind_left _

/-! ## State-projection: invariant-gated -/

/-- State projection under an invariant: if every query of `impl₁` preserves `inv`, and the query
condition of `map_run_simulateQ_eq_of_query_map_eq` holds on states satisfying `inv`, then the
projected run of every oracle computation from a state satisfying `inv` equals its run under
`impl₂` from the projected state. Use it when the projection agrees only on the reachable
states. -/
theorem map_run_simulateQ_eq_of_query_map_eq_inv'
    {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {σ₁ σ₂ : Type _}
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec')))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec')))
    (inv : σ₁ → Prop) (proj : σ₁ → σ₂)
    (hinv : ∀ t s, inv s →
      ∀ y ∈ support (m := OracleComp spec') ((impl₁ t).run s), inv y.2)
    (hproj : ∀ t s, inv s →
      Prod.map id proj <$> (impl₁ t).run s = (impl₂ t).run (proj s))
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s =
      (simulateQ impl₂ oa).run (proj s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
      rw [← hproj t s hs, bind_map_left]
      exact bind_congr_of_forall_mem_support _ fun x hx => by
        simpa using ih x.1 x.2 (hinv t s hs x hx)

/-- If every query of `impl` preserves `inv`, the run of every oracle computation from a state
satisfying `inv` ends only in states satisfying `inv`. This is the invariant part of
`map_run_simulateQ_eq_of_query_map_eq_inv'`, stated on its own for a run followed by a
continuation. -/
theorem simulateQ_run_preserves_inv_of_query
    {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {σ : Type _}
    (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (inv : σ → Prop)
    (hinv : ∀ t s, inv s →
      ∀ y ∈ support (m := OracleComp spec') ((impl t).run s), inv y.2)
    (oa : OracleComp spec α) (s : σ) (hs : inv s) :
    ∀ y ∈ support (m := OracleComp spec') ((simulateQ impl oa).run s), inv y.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simpa using hs
  | query_bind t oa ih =>
      intro y hy
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      exact ih x.1 x.2 (hinv t s hs x hx) y hyx

/-- State projection under an invariant for a simulated computation followed by stateful
continuations `k₁` and `k₂` that also satisfy the projection condition on states satisfying
`inv`. -/
theorem map_run_simulateQ_bind_eq_of_query_map_eq_inv'
    {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {σ₁ σ₂ : Type _} {β : Type u}
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec')))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec')))
    (inv : σ₁ → Prop) (proj : σ₁ → σ₂)
    (hinv : ∀ t s, inv s →
      ∀ y ∈ support (m := OracleComp spec') ((impl₁ t).run s), inv y.2)
    (hproj : ∀ t s, inv s →
      Prod.map id proj <$> (impl₁ t).run s = (impl₂ t).run (proj s))
    (oa : OracleComp spec α)
    (k₁ : α → StateT σ₁ (OracleComp spec') β)
    (k₂ : α → StateT σ₂ (OracleComp spec') β)
    (hk : ∀ x s, inv s →
      Prod.map id proj <$> (k₁ x).run s = (k₂ x).run (proj s))
    (s : σ₁) (hs : inv s) :
    Prod.map id proj <$> ((simulateQ impl₁ oa >>= k₁).run s) =
      ((simulateQ impl₂ oa >>= k₂).run (proj s)) := by
  simp only [StateT.run_bind, map_bind]
  have hpres := simulateQ_run_preserves_inv_of_query impl₁ inv hinv oa s hs
  rw [← map_run_simulateQ_eq_of_query_map_eq_inv' impl₁ impl₂ inv proj hinv hproj oa s hs,
    bind_map_left]
  exact bind_congr_of_forall_mem_support _ fun x hx => hk x.1 x.2 (hpres x hx)

/-- `run'` projection corollary of `map_run_simulateQ_eq_of_query_map_eq_inv'`. -/
theorem run'_simulateQ_eq_of_query_map_eq_inv'
    {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {σ₁ σ₂ : Type _}
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec')))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec')))
    (inv : σ₁ → Prop) (proj : σ₁ → σ₂)
    (hinv : ∀ t s, inv s →
      ∀ y ∈ support (m := OracleComp spec') ((impl₁ t).run s), inv y.2)
    (hproj : ∀ t s, inv s →
      Prod.map id proj <$> (impl₁ t).run s = (impl₂ t).run (proj s))
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s) :
    (simulateQ impl₁ oa).run' s = (simulateQ impl₂ oa).run' (proj s) := by
  have hmap := congrArg (fun p => Prod.fst <$> p)
    (map_run_simulateQ_eq_of_query_map_eq_inv' impl₁ impl₂ inv proj hinv hproj oa s hs)
  simpa [StateT.run'_eq, Functor.map_map, Function.comp_def] using hmap

end OracleComp

namespace QueryImpl

/-- A state ornament of `base` by `decorated` is an invariant `inv` and a projection
`proj : σ → τ` such that every query of `decorated` preserves `inv`, and on states satisfying
`inv` each query of `decorated` followed by `proj` equals the same query of `base` from the
projected state. The decorated handler typically carries extra bookkeeping state. By
`QueryImpl.StateOrnament.run_eq`, whole runs of `decorated` then project onto runs of `base`. -/
structure StateOrnament
    {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {σ τ : Type _}
    (decorated : QueryImpl spec (StateT σ (OracleComp spec')))
    (base : QueryImpl spec (StateT τ (OracleComp spec'))) where
  /-- The invariant on decorated states under which the projection commutes with queries. -/
  inv : σ → Prop
  /-- The map forgetting the bookkeeping in a decorated state, leaving the base state. -/
  proj : σ → τ
  /-- Every query of `decorated` from a state satisfying `inv` ends only in states satisfying
  `inv`. -/
  preserves_inv :
    ∀ t s, inv s →
      ∀ y ∈ support (m := OracleComp spec') ((decorated t).run s), inv y.2
  /-- On states satisfying `inv`, a query of `decorated` followed by `proj` equals the query of
  `base` from the projected state. -/
  project_step :
    ∀ t s, inv s →
      Prod.map id proj <$> (decorated t).run s = (base t).run (proj s)

namespace StateOrnament

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
variable {σ τ : Type _}
variable {decorated : QueryImpl spec (StateT σ (OracleComp spec'))}
variable {base : QueryImpl spec (StateT τ (OracleComp spec'))}

/-- A state ornament projects whole runs of the decorated handler from a state satisfying `inv`
onto runs of the base handler from the projected state. -/
theorem run_eq {α : Type}
    (orn : StateOrnament decorated base)
    (oa : OracleComp spec α) (s : σ) (hs : orn.inv s) :
    Prod.map id orn.proj <$> (simulateQ decorated oa).run s =
      (simulateQ base oa).run (orn.proj s) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
    decorated base orn.inv orn.proj orn.preserves_inv orn.project_step oa s hs

/-- Output-only corollary of `QueryImpl.StateOrnament.run_eq`. -/
theorem run'_eq {α : Type}
    (orn : StateOrnament decorated base)
    (oa : OracleComp spec α) (s : σ) (hs : orn.inv s) :
    (simulateQ decorated oa).run' s =
      (simulateQ base oa).run' (orn.proj s) := by
  have hmap := congrArg (fun p => Prod.fst <$> p) (orn.run_eq oa s hs)
  simpa [StateT.run'_eq, Functor.map_map, Function.comp_def] using hmap

end StateOrnament

end QueryImpl

/-! ## Fixing one component of a product state -/

namespace QueryImpl

/-- Run each query from `(s, q₀)`, keep its answer and next `σ` state, and discard its next
`Q` state. The following query receives `q₀` again. This lets a read-only parameter move
out of the threaded state. -/
@[simps] def fixSndStateT {ι : Type} {spec : OracleSpec ι} {σ Q : Type}
    (impl : QueryImpl spec (StateT (σ × Q) ProbComp)) (q₀ : Q) :
    QueryImpl spec (StateT σ ProbComp) where
  toFun t := StateT.mk fun s => Prod.map id Prod.fst <$> (impl t).run (s, q₀)

end QueryImpl

namespace OracleComp

variable {α : Type}

/-- Suppose that for every query and every `s`, each outcome in the support of the step from
`(s, q₀)` still has second component `q₀`. Running `fixSndStateT impl q₀` from `s` and
restoring `q₀` to the final state then gives the original computation from `(s, q₀)`. The
handler may use `q₀` to choose its answers. -/
theorem simulateQ_run_eq_of_snd_invariant
    {ι : Type} {spec : OracleSpec ι} {σ Q : Type}
    (impl : QueryImpl spec (StateT (σ × Q) ProbComp))
    (q₀ : Q)
    (h_inv : ∀ (t : spec.Domain) (s : σ) (x : _ × (σ × Q)),
      x ∈ support ((impl t).run (s, q₀)) → x.2.2 = q₀)
    (oa : OracleComp spec α) (s : σ) :
    (simulateQ impl oa).run (s, q₀) =
    (fun p => (p.1, (p.2, q₀))) <$> (simulateQ (QueryImpl.fixSndStateT impl q₀) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp [StateT.run_pure]
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    rw [map_bind]
    simp only [QueryImpl.fixSndStateT_apply, StateT.run, StateT.mk, bind_map_left]
    refine OracleComp.bind_congr_of_forall_mem_support _ (fun ⟨u, s', q'⟩ hx => ?_)
    obtain rfl := h_inv t s ⟨u, s', q'⟩ hx
    simpa [StateT.run, Functor.map_map, Function.comp_def] using ih u s'

/-- `run'` projection corollary of `simulateQ_run_eq_of_snd_invariant`. -/
theorem simulateQ_run'_eq_of_snd_invariant
    {ι : Type} {spec : OracleSpec ι} {σ Q : Type}
    (impl : QueryImpl spec (StateT (σ × Q) ProbComp))
    (q₀ : Q)
    (h_inv : ∀ (t : spec.Domain) (s : σ) (x : _ × (σ × Q)),
      x ∈ support ((impl t).run (s, q₀)) → x.2.2 = q₀)
    (oa : OracleComp spec α) (s : σ) :
    (simulateQ impl oa).run' (s, q₀) =
    (simulateQ (QueryImpl.fixSndStateT impl q₀) oa).run' s := by
  simpa [StateT.run'_eq, Functor.map_map, Function.comp_def] using
    congrArg (fun p => Prod.fst <$> p)
    (simulateQ_run_eq_of_snd_invariant impl q₀ h_inv oa s)

end OracleComp

/-! ## Extending state with an auxiliary component -/

namespace QueryImpl

/-- Add bookkeeping such as a counter or a log to a stateful query implementation. The base
handler sees only the `σ` state. After it answers, `aux` computes the new `Q` from the query,
the initial `σ`, the answer, the final `σ`, and the previous `Q`. -/
def extendState
    {ι : Type u} {spec : OracleSpec ι} {σ Q : Type u} {m : Type u → Type v} [Monad m]
    (so : QueryImpl spec (StateT σ m))
    (aux : (t : spec.Domain) → σ → spec.Range t → σ → Q → Q) :
    QueryImpl spec (StateT (σ × Q) m) where
  toFun t := StateT.mk fun s => do
    let (u, s') ← (so t).run s.1
    pure (u, (s', aux t s.1 u s' s.2))

@[simp] lemma extendState_apply
    {ι : Type u} {spec : OracleSpec ι} {σ Q : Type u} {m : Type u → Type v} [Monad m]
    (so : QueryImpl spec (StateT σ m))
    (aux : (t : spec.Domain) → σ → spec.Range t → σ → Q → Q)
    (t : spec.Domain) (s : σ × Q) :
    (extendState so aux t).run s =
      ((so t).run s.1 >>= fun p => pure (p.1, (p.2, aux t s.1 p.1 p.2 s.2))) := rfl

/-- The outcomes of one step of `extendState so aux` are the outcomes of the step of `so`, each
beside the auxiliary value `aux` computes from the states before and after the step and its
answer. -/
lemma mem_support_extendState_run_iff
    {ι : Type u} {spec : OracleSpec ι} {σ Q : Type u} {m : Type u → Type v} [Monad m]
    [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    (so : QueryImpl spec (StateT σ m))
    (aux : (t : spec.Domain) → σ → spec.Range t → σ → Q → Q)
    (t : spec.Domain) (s : σ × Q) (y : spec.Range t × σ × Q) :
    y ∈ support ((extendState so aux t).run s) ↔
      (y.1, y.2.1) ∈ support ((so t).run s.1) ∧ y.2.2 = aux t s.1 y.1 y.2.1 s.2 := by
  rw [extendState_apply, mem_support_bind_iff]
  constructor
  · rintro ⟨v, hv, hy⟩
    rw [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨hv, rfl⟩
  · rintro ⟨hv, hy⟩
    exact ⟨_, hv, by rw [support_pure, Set.mem_singleton_iff, ← hy]⟩

/-- Extend a stateful query implementation with an auxiliary component on the
left of the product state. This is the same construction as `extendState`, but
it matches handlers whose state is ordered as `(auxiliary, baseState)`. -/
def extendStateLeft
    {ι : Type u} {spec : OracleSpec ι} {σ Q : Type u} {m : Type u → Type v} [Monad m]
    (so : QueryImpl spec (StateT σ m))
    (aux : (t : spec.Domain) → σ → spec.Range t → σ → Q → Q) :
    QueryImpl spec (StateT (Q × σ) m) where
  toFun t := StateT.mk fun s => do
    let (u, s') ← (so t).run s.2
    pure (u, (aux t s.2 u s' s.1, s'))

@[simp] lemma extendStateLeft_apply
    {ι : Type u} {spec : OracleSpec ι} {σ Q : Type u} {m : Type u → Type v} [Monad m]
    (so : QueryImpl spec (StateT σ m))
    (aux : (t : spec.Domain) → σ → spec.Range t → σ → Q → Q)
    (t : spec.Domain) (s : Q × σ) :
    (extendStateLeft so aux t).run s =
      ((so t).run s.2 >>= fun p => pure (p.1, (aux t s.2 p.1 p.2 s.1, p.2))) := rfl

end QueryImpl

namespace OracleComp

variable {α : Type u}

/-- Projecting away the final `Q` from a run of `extendState so aux` gives the base computation
of the result and final `σ`. This holds for every update `aux` and initial `q` because only
`aux` reads the bookkeeping. -/
theorem extendState_run_proj_eq
    {ι : Type u} {spec : OracleSpec ι} {σ Q : Type u}
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (so : QueryImpl spec (StateT σ m))
    (aux : (t : spec.Domain) → σ → spec.Range t → σ → Q → Q)
    (oa : OracleComp spec α) (s : σ) (q : Q) :
    Prod.map id Prod.fst <$> (simulateQ (QueryImpl.extendState so aux) oa).run (s, q) =
      (simulateQ so oa).run s := by
  refine map_run_simulateQ_eq_of_query_map_eq
    (impl₁ := QueryImpl.extendState so aux) (impl₂ := so)
    (proj := Prod.fst) ?_ oa (s, q)
  intro t ⟨s', q'⟩
  simp

/-- Discarding both components of the final state gives the same output computation as
running the base handler with `run'`. This follows from `extendState_run_proj_eq`. -/
theorem extendState_run'_eq
    {ι : Type u} {spec : OracleSpec ι} {σ Q : Type u}
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (so : QueryImpl spec (StateT σ m))
    (aux : (t : spec.Domain) → σ → spec.Range t → σ → Q → Q)
    (oa : OracleComp spec α) (s : σ) (q : Q) :
    (simulateQ (QueryImpl.extendState so aux) oa).run' (s, q) =
      (simulateQ so oa).run' s := by
  have hmap := congrArg (fun p => Prod.fst <$> p) (extendState_run_proj_eq so aux oa s q)
  simpa [StateT.run'_eq, Functor.map_map, Function.comp_def] using hmap

/-- Forgetting the left auxiliary `Q` component commutes with the full
simulation. This is the left-product analogue of `extendState_run_proj_eq`. -/
theorem extendStateLeft_run_proj_eq
    {ι : Type u} {spec : OracleSpec ι} {σ Q : Type u}
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (so : QueryImpl spec (StateT σ m))
    (aux : (t : spec.Domain) → σ → spec.Range t → σ → Q → Q)
    (oa : OracleComp spec α) (s : σ) (q : Q) :
    Prod.map id Prod.snd <$> (simulateQ (QueryImpl.extendStateLeft so aux) oa).run (q, s) =
      (simulateQ so oa).run s := by
  refine map_run_simulateQ_eq_of_query_map_eq
    (impl₁ := QueryImpl.extendStateLeft so aux) (impl₂ := so)
    (proj := Prod.snd) ?_ oa (q, s)
  intro t ⟨q', s'⟩
  simp

/-- `run'` projection corollary of `extendStateLeft_run_proj_eq`. -/
theorem extendStateLeft_run'_eq
    {ι : Type u} {spec : OracleSpec ι} {σ Q : Type u}
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (so : QueryImpl spec (StateT σ m))
    (aux : (t : spec.Domain) → σ → spec.Range t → σ → Q → Q)
    (oa : OracleComp spec α) (s : σ) (q : Q) :
    (simulateQ (QueryImpl.extendStateLeft so aux) oa).run' (q, s) =
      (simulateQ so oa).run' s := by
  have hmap := congrArg (fun p => Prod.fst <$> p) (extendStateLeft_run_proj_eq so aux oa s q)
  simpa [StateT.run'_eq, Functor.map_map, Function.comp_def] using hmap

end OracleComp
