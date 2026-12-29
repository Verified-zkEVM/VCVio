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
  | pure value => rw [Nat.zero_add]; exact hnext value
  | query input rest restCount _ ih =>
      rw [Nat.add_right_comm]
      exact .query input _ (restCount + nextCount) ih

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
  | pure value => exact .pure (f value)
  | query input rest restCount _ ih => exact .query input _ restCount ih

end ExactQueryCount
end OracleComp.QueryBound
