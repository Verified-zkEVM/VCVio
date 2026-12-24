/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import PolyFun.Control.Monad.Hom.Writer

/-!
# Writer costs and a cost counter in the handler state

This file relates two ways to record the cost of the queries of a program under a stateful
handler `impl : QueryImpl spec (StateT σ m)`, and bounds a quantity of the handler state by the
recorded cost.

* Charge the queries in a cost writer with `(QueryImpl.id' spec).withAddCost weight`, which writes
  `weight t` to the writer log before it makes the query `t`, and run the result under `impl`. The
  writer sits outside the state: the run from `initial` returns `((x, c), s)`, with the written
  cost `c` beside the output `x` and not in the final state `s`. If `m` fails, as `Option` can,
  the run returns no result, and the cost written before the failure is lost with the state.
* Keep a counter beside the handler state with `QueryImpl.extendState`. It starts at `start`, and
  each query `t` adds `weight t` to it.

`OracleComp.run_withAddCost_eq_extendState` says the two agree: they give the same output and the
same final handler state, and the counter ends at `start + c`. The start is added on the left, and
the cost type `C` needs only `AddMonoid`, not commutative addition.

## Main statements

* `OracleComp.run_withAddCost_eq_extendState`: the writer cost and the counter in the state agree.
* `QueryImpl.resource_le_runAdd`: if each query `t` raises a quantity `resource` of the handler
  state by at most `cost t`, a run under `impl.withAddCost cost` raises it by at most the total
  cost written.
-/

public section

open OracleSpec

universe v

namespace OracleComp

/-- Charging the queries of `body` by `weight` in a cost writer and running the result under
`impl` from `initial` gives the same output and final handler state as running `body` under
`impl.extendState` from `(initial, start)`, with a counter that starts at `start` and adds
`weight t` at each query `t`. The counter ends at `start` plus the cost the writer recorded.

The result type `α` is arbitrary: the statement covers programs that report failure in their
result, such as `Option.none` or an error value. A failure of the base monad `m` is the same
failure on both sides.
-/
theorem run_withAddCost_eq_extendState
    {ι α σ C : Type} {spec : OracleSpec.{0, 0} ι}
    {m : Type → Type v} [Monad m] [LawfulMonad m] [AddMonoid C]
    (weight : spec.Domain → C) (body : OracleComp spec α)
    (impl : QueryImpl spec (StateT σ m)) (initial : σ) (start : C) :
    (fun z : (α × C) × σ => (z.1.1, (z.2, start + z.1.2))) <$>
      (simulateQ impl
        (simulateQ ((QueryImpl.id' spec).withAddCost weight) body).runAdd).run initial =
      (simulateQ
        (impl.extendState (fun input _before _reply _after counter => counter + weight input))
        body).run (initial, start) := by
  -- Put the initial cost before the computed writer cost, keeping the full endpoint.
  let appendCost : WriterT (Multiplicative C) (StateT σ m) →ᵐ StateT (σ × C) m := {
    toFun {_β} action := StateT.mk fun initial =>
      (fun output => (output.1.1,
        (output.2, initial.2 + Multiplicative.toAdd output.1.2))) <$>
          action.run.run initial.1
    toFun_pure' value := by
      apply StateT.ext
      rintro ⟨state, counter⟩
      simp [WriterT.run_pure, StateT.run_pure]
    toFun_bind' action next := by
      apply StateT.ext
      rintro ⟨state, counter⟩
      change
        (fun output : (_ × Multiplicative C) × σ =>
          (output.1.1, (output.2, counter + Multiplicative.toAdd output.1.2))) <$>
            (action >>= next).run.run state = (do
          let first ← (fun output : (_ × Multiplicative C) × σ =>
            (output.1.1, (output.2, counter + Multiplicative.toAdd output.1.2))) <$>
              action.run.run state
          (fun output : (_ × Multiplicative C) × σ =>
            (output.1.1, (output.2, first.2.2 + Multiplicative.toAdd output.1.2))) <$>
              (next first.1).run.run first.2.1)
      simp only [WriterT.run_bind, StateT.run_bind, StateT.run_map,
        map_bind, bind_map_left, Functor.map_map]
      apply bind_congr
      rintro ⟨⟨value, cost⟩, nextState⟩
      congr 1
      funext output
      simp [add_assoc] }
  let accumulated : AddWriterT C (OracleComp spec) →ᵐ StateT (σ × C) m :=
    appendCost ∘ᵐ WriterT.mapHom (ω := Multiplicative C) (simulateQ' impl)
  -- Naturality of the free-monad fold lifts the per-query equation, with no new induction.
  have natural := PFunctor.FreeM.liftM_natural
    ((QueryImpl.id' spec).withAddCost weight) accumulated body
  change accumulated (simulateQ ((QueryImpl.id' spec).withAddCost weight) body) =
    simulateQ ⟨fun input => accumulated
      (((QueryImpl.id' spec).withAddCost weight) input)⟩ body at natural
  have querywise :
      (fun input => accumulated (((QueryImpl.id' spec).withAddCost weight) input)) =
        impl.extendState (fun input _before _reply _after counter => counter + weight input) := by
    funext input
    apply StateT.ext
    rintro ⟨state, counter⟩
    change (fun output : (spec.Range input × Multiplicative C) × σ =>
      (output.1.1, (output.2, counter + Multiplicative.toAdd output.1.2))) <$>
        (simulateQ impl (((QueryImpl.id' spec).withAddCost weight input).run)).run state = _
    simp [QueryImpl.withAddCost_apply, AddWriterT.addTell, WriterT.run_bind,
      QueryImpl.id', QueryImpl.extendState_apply, Functor.map_map]
  rw [querywise] at natural
  have atState := congrArg (fun action : StateT (σ × C) m α => action.run (initial, start)) natural
  change (fun output : (α × Multiplicative C) × σ =>
    (output.1.1, (output.2, start + Multiplicative.toAdd output.1.2))) <$>
      (simulateQ impl (simulateQ ((QueryImpl.id' spec).withAddCost weight) body).run).run
        initial = _ at atState
  simpa only [AddWriterT.runAdd, simulateQ_map, StateT.run_map, Functor.map_map,
    Prod.map, id_eq] using atState

end OracleComp

open OracleComp

namespace QueryImpl

/-- If each query `t` of `impl` raises `resource` of the handler state by at most `cost t`, then
on every reachable result of the run of `oa` under `impl.withAddCost cost` from `s`, `resource`
has risen by at most the total cost the writer recorded. -/
theorem resource_le_runAdd {ι ι' σ α : Type} {spec : OracleSpec ι} {target : OracleSpec ι'}
    (impl : QueryImpl spec (StateT σ (OracleComp target))) (resource : σ → ℕ∞) (cost : ι → Nat)
    (step : ∀ t s z, z ∈ support ((impl t).run s) → resource z.2 ≤ resource s + cost t)
    (oa : OracleComp spec α) (s : σ) (z : (α × Nat) × σ)
    (hz : z ∈ support (((simulateQ (impl.withAddCost cost) oa).runAdd).run s)) :
    resource z.2 ≤ resource s + z.1.2 := by
  induction oa using OracleComp.inductionOn generalizing s z with
  | pure a =>
    simp only [simulateQ_pure, AddWriterT.runAdd_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    simp
  | query_bind t next ih =>
    have charge : ((impl.withAddCost cost) t).runAdd = (fun u => (u, cost t)) <$> impl t := by
      simp [withAddCost, withCost_apply, AddWriterT.runAdd, WriterT.run_bind, Functor.map_map]
    rw [simulateQ_bind, simulateQ_spec_query, AddWriterT.runAdd_bind, charge,
      bind_map_left, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨u, hu, rest⟩ := hz
    rw [StateT.run_map, support_map] at rest
    obtain ⟨v, hv, rfl⟩ := rest
    apply (ih u.1 u.2 v hv).trans
    have h := add_le_add_left (step t s u hu) (v.1.2 : ℕ∞)
    simpa [Nat.cast_add, add_comm, add_left_comm, add_assoc] using h

end QueryImpl
