/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.OracleComp.QueryTracking.WeightedCap
public import VCVio.OracleComp.SimSemantics.OptionT.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# A query handler for a weighted cap

`OracleComp.WeightedCap.guard weight impl` enforces the cap of
`OracleComp.WeightedCap.capCompOpt` as a handler into `OptionT (StateT ℕ m)`. Its state is the
remaining budget. Before a query `t` it compares `weight t` with the remaining budget. If the
weight fits, `impl t` answers the query and the weight is subtracted from the budget. If not, the
handler answers `none` in the `OptionT` layer, which stops the run, and leaves the budget
unchanged. The effects of `impl` on earlier queries are kept. Each query is charged its weight
before `impl` runs, a repeated query included.

## Main definitions

* `OracleComp.WeightedCap.guard weight impl`: the handler that answers with `impl` while the
  weights fit the remaining budget, and stops otherwise.

## Main statements

* `OracleComp.WeightedCap.run_guard`: forgetting the final budget of the guarded run gives the
  run of `capCompOpt weight remaining oa` with `impl`, in any lawful monad `m`.
* `OracleComp.WeightedCap.run_guard_free`: a computation whose queries all have weight `0` runs
  as with `impl` and keeps its whole budget, even a budget of `0`.
-/

public section
namespace OracleComp.WeightedCap

open OracleSpec

variable {ι α : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The handler `guard weight impl` keeps the remaining budget as its state. On a query `t` whose
weight fits the budget, it answers with `impl t` and subtracts `weight t`. Otherwise it returns
`none` before calling `impl`, which stops the run, and keeps the budget and all earlier effects.
Run it as `((simulateQ (guard weight impl) oa).run).run budget`; `run_guard` relates it to
`capCompOpt`. -/
@[expose, simps -isSimp] def guard (weight : ι → Nat) (impl : QueryImpl spec m) :
    QueryImpl spec (OptionT (StateT Nat m)) where
  toFun t := OptionT.mk (StateT.mk fun remaining =>
  if weight t ≤ remaining then (fun a => (some a, remaining - weight t)) <$> impl t
  else pure (none, remaining))

/-- Forgetting the remaining budget of the guarded run gives the run of the capped computation
`capCompOpt weight remaining oa` with `impl`. -/
theorem run_guard (weight : ι → Nat) (impl : QueryImpl spec m) (oa : OracleComp spec α)
    (remaining : Nat) :
    Prod.fst <$> ((simulateQ (guard weight impl) oa).run).run remaining =
      simulateQ impl (capCompOpt weight remaining oa) := by
  induction oa using OracleComp.inductionOn generalizing remaining with
  | pure a => simp [capCompOpt_pure]
  | query_bind t k ih =>
    rw [capCompOpt_query_bind]
    by_cases fits : weight t ≤ remaining
    · simp only [ite_eq_left fits, simulateQ_bind, simulateQ_spec_query, OptionT.run_bind,
        Option.elimM,
        StateT.run_bind, guard, OptionT.run_mk, StateT.run_mk, map_bind, bind_map_left]
      exact bind_congr (fun a => ih a _)
    · simp [fits, guard, OptionT.run_bind, Option.elimM]

/-- A caller restricted to zero-cost queries keeps its entire budget, including at zero. -/
theorem run_guard_free (weight : ι → Nat) (impl : QueryImpl spec m) (oa : OracleComp spec α)
    (remaining : Nat) (free : oa.AllQueriesSatisfy (fun t => weight t = 0)) :
    ((simulateQ (guard weight impl) oa).run).run remaining =
      (fun a => (some a, remaining)) <$> simulateQ impl oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t next ih =>
    obtain ⟨head, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp free
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM,
      StateT.run_bind, guard, OptionT.run_mk, StateT.run_mk, head, Nat.zero_le,
      ite_true, Nat.sub_zero, bind_map_left, Option.elim_some, map_bind]
    exact bind_congr (fun a => ih a (tail a))

end OracleComp.WeightedCap
