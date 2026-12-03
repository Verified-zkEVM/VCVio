/-
Copyright (c) 2026 Tom Wambsgans, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Alexander Hicks
-/

module
public import VCVio.OracleComp.QueryTracking.QueryBound.Exact
public import VCVio.OracleComp.QueryTracking.WriterCost.LawfulAttach

/-!
# Exact query counts give exact unit costs

This file connects the exact query count `OracleComp.QueryBound.ExactQueryCount`, defined in
`VCVio/OracleComp/QueryTracking/QueryBound/Exact.lean`, to the cost of a run. The handler
`impl.withUnitCost` writes a cost of `1` for each query in an `AddWriterT ℕ m` writer and then
answers the query with `impl`. If `oa` makes exactly `n` queries on every path, every reachable
result of `simulateQ impl.withUnitCost oa` carries cost `n` (`AddWriterT.QueryCostExactly`).

The handler monad `m` needs only `LawfulMonadAttach`, which traces every reachable result of a bind
back to reachable results of its two parts. The statement goes one way. It does not show that any
result is reachable, and it does not derive an exact query count from an exact cost. The index
type of `spec` and the universe of `m` are arbitrary.

## Main statements

* `OracleComp.QueryBound.ExactQueryCount.queryCostExactly`: a program that makes exactly `n`
  queries on every path costs exactly `n` on every reachable result under `impl.withUnitCost`.
-/

public section
open OracleComp OracleSpec

namespace OracleComp.QueryBound.ExactQueryCount

/-- If `computation` makes exactly `count` queries on every path, then every reachable result of
its run under the unit-cost handler `impl.withUnitCost` carries cost `count`. -/
theorem queryCostExactly.{i, z} :
  ∀ {ι : Type i} {spec : OracleSpec.{i, 0} ι} {m : Type → Type z}
    [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]
    {α : Type} (impl : QueryImpl spec m) {computation : OracleComp spec α} {count : Nat},
    ExactQueryCount computation count →
      AddWriterT.QueryCostExactly (simulateQ impl.withUnitCost computation) count := by
  intro ι spec m _ _ _ _ α impl computation count hexact
  induction hexact with
  | pure value =>
      simpa only [simulateQ_pure] using AddWriterT.LawfulAttach.queryCostExactly_pure (m := m) value
  | query input next nextCount hnext ih =>
      change AddWriterT.QueryCostExactly
        (simulateQ impl.withUnitCost (liftM (spec.query input) >>= next))
        (nextCount + 1)
      rw [simulateQ_bind, simulateQ_spec_query]
      have hquery : AddWriterT.QueryCostExactly (impl.withUnitCost input) 1 := by
        rw [QueryImpl.withUnitCost_apply]
        simpa only [Nat.add_zero] using AddWriterT.LawfulAttach.queryCostExactly_bind
          (AddWriterT.LawfulAttach.queryCostExactly_addTell (m := m) 1)
          (fun _ => AddWriterT.LawfulAttach.queryCostExactly_monadLift (impl input))
      simpa only [Nat.add_comm] using AddWriterT.LawfulAttach.queryCostExactly_bind hquery ih

end OracleComp.QueryBound.ExactQueryCount
