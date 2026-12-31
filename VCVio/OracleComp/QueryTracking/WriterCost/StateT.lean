/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

import VCVio.OracleComp.QueryTracking.WriterCost.Fusion
import PolyFun.PFunctor.Handler.Meter
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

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
  rw [QueryImpl.simulateQ_withAddCost_runAdd_fusion, QueryImpl.withAddCost_eq_withChargeW,
    AddWriterT.runAdd, StateT.run_map, Functor.map_map]
  exact (PFunctor.Handler.Stateful.run_extend_eq_withChargeW
    impl.toHandler weight body initial start).symm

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
  let tally := impl.extendState (fun t _ _ _ total => total + cost t)
  have meter := run_withAddCost_eq_extendState cost oa impl s 0
  rw [simulateQ_withAddCost_runAdd_fusion] at meter
  have result : (z.1.1, z.2, z.1.2) ∈ support ((simulateQ tally oa).run (s, 0)) := by
    unfold tally
    rw [← meter, support_map]
    exact ⟨z, hz, by simp⟩
  refine simulateQ_run_preserves_inv_of_query tally (fun y => resource y.1 ≤ resource s + y.2)
    ?_ oa (s, 0) (by simp) _ result
  intro t y within u hu
  obtain ⟨reply, count⟩ := (mem_support_extendState_run_iff _ _ _ _ _).mp hu
  rw [count, Nat.cast_add, ← add_assoc]
  exact (step t _ _ reply).trans (add_le_add_left within _)

end QueryImpl
