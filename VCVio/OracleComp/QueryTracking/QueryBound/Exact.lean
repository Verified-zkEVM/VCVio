/-
Copyright (c) 2026 Tom Wambsgans, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Alexander Hicks
-/

module
public import VCVio.OracleComp.OracleComp

/-!
# Exact query counts

`OracleComp.QueryBound.ExactQueryCount oa n` says that `oa` makes exactly `n` queries on every
path: whatever the answers, `oa` makes `n` queries before it returns. It counts queries to every
oracle of `spec`. The query bounds of `VCVio/OracleComp/QueryTracking/QueryBound/Basic.lean`, such
as `OracleComp.IsTotalQueryBound oa n`, are upper bounds instead: a path may make fewer than `n`
queries.

The predicate depends only on the shape of `oa`. It assumes no distribution on the answers and no
handler. `OracleComp.QueryBound.ExactQueryCount.queryCostExactly`, in
`VCVio/OracleComp/QueryTracking/QueryBound/Exact/Cost.lean`, turns it into the exact cost of every
run under a handler that charges `1` per query.

## Main definitions

* `OracleComp.QueryBound.ExactQueryCount oa n`: `oa` makes exactly `n` queries on every path.

## Main statements

* `OracleComp.QueryBound.ExactQueryCount.bind`: if `oa` makes exactly `n₁` queries and every
  continuation makes exactly `n₂`, the bind makes exactly `n₁ + n₂`.
* `OracleComp.QueryBound.ExactQueryCount.map`: mapping the result keeps the count.

## Implementation notes

Answer types may be empty, and then the count is not unique. A query with no possible answer
satisfies the predicate with every positive count, because no path continues past it.

The index type, the answer types and the result type may live in independent universes.
-/

public section
open OracleComp OracleSpec

namespace OracleComp.QueryBound
section
universe i a r

/-- `ExactQueryCount oa n` says that `oa` makes exactly `n` queries on every path, counting
queries to every oracle. It is defined by induction on `oa`: `pure x` makes no query, and
`query t >>= next` makes `n + 1` queries when `next u` makes exactly `n` for every answer `u`. -/
inductive ExactQueryCount {ι : Type i} {spec : OracleSpec.{i, a} ι} {α : Type r} :
    OracleComp spec α → Nat → Prop where
  /-- `pure value` makes no query. -/
  | pure (value : α) : ExactQueryCount (pure value) 0
  /-- `query input >>= next` makes `count + 1` queries when `next output` makes exactly `count`
  queries for every answer `output`. -/
  | query (input : spec.Domain) (next : spec.Range input → OracleComp spec α)
      (count : Nat) (hnext : ∀ output, ExactQueryCount (next output) count) :
      ExactQueryCount
        (OracleComp.ofFreeM (PFunctor.FreeM.liftBind (P := spec.toPFunctor) input
          (fun output => OracleComp.toFreeM (next output)))) (count + 1)


end

namespace ExactQueryCount

/-- Exact counts add across bind: if `computation` makes exactly `count` queries and `next value`
makes exactly `nextCount` for every `value`, the bind makes exactly `count + nextCount`. The two
result types may differ. -/
theorem bind.{i, a, r, s} :
  ∀ {ι : Type i} {spec : OracleSpec.{i, a} ι} {α : Type r} {β : Type s}
    {computation : OracleComp spec α} {count : Nat},
    ExactQueryCount computation count →
    ∀ (next : α → OracleComp spec β) (nextCount : Nat),
      (∀ value, ExactQueryCount (next value) nextCount) →
      ExactQueryCount
        (OracleComp.ofFreeM (PFunctor.FreeM.bind (P := spec.toPFunctor)
          (OracleComp.toFreeM computation) (fun value => OracleComp.toFreeM (next value))))
        (count + nextCount) := by
  intro ι spec α β computation count hcomputation next nextCount hnext
  induction hcomputation with
  | pure value =>
      simpa only [OracleComp.toFreeM, PFunctor.FreeM.pure_bind,
        OracleComp.ofFreeM, Nat.zero_add] using hnext value
  | query input rest restCount hrest ih =>
      change OracleComp.QueryBound.ExactQueryCount
        (OracleComp.ofFreeM
          (PFunctor.FreeM.liftBind (P := spec.toPFunctor) input
            (fun output => PFunctor.FreeM.bind (P := spec.toPFunctor)
              (OracleComp.toFreeM (rest output))
              (fun value => OracleComp.toFreeM (next value)))))
        ((restCount + 1) + nextCount)
      have step := OracleComp.QueryBound.ExactQueryCount.query (spec := spec) input
        (fun output => OracleComp.ofFreeM
          (PFunctor.FreeM.bind (P := spec.toPFunctor)
            (OracleComp.toFreeM (rest output))
            (fun value => OracleComp.toFreeM (next value))))
        (restCount + nextCount) ih
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step

/-- Mapping the result of a computation by `f` keeps its exact query count. -/
theorem map.{i, a, r, s} :
  ∀ {ι : Type i} {spec : OracleSpec.{i, a} ι} {α : Type r} {β : Type s}
    {computation : OracleComp spec α} {count : Nat},
    ExactQueryCount computation count → ∀ f : α → β,
      ExactQueryCount
        (OracleComp.ofFreeM (PFunctor.FreeM.map (P := spec.toPFunctor) f
          (OracleComp.toFreeM computation))) count := by
  intro ι spec α β computation count hcomputation f
  induction hcomputation with
  | pure value =>
      exact OracleComp.QueryBound.ExactQueryCount.pure (f value)
  | query input rest restCount hrest ih =>
      exact OracleComp.QueryBound.ExactQueryCount.query (spec := spec) input
        (fun output => OracleComp.ofFreeM
          (PFunctor.FreeM.map (P := spec.toPFunctor) f
            (OracleComp.toFreeM (rest output)))) restCount ih

end ExactQueryCount
end OracleComp.QueryBound
