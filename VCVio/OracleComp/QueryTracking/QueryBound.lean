/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Alexander Hicks
-/

module

public import PolyFun.PFunctor.Free.Query
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# Bounding Queries Made by a Computation

This file gathers the query-bound API. It imports `QueryBound/Basic.lean`, which defines the
bound predicates `OracleComp.IsQueryBound`, `OracleComp.IsQueryBoundP`,
`OracleComp.IsPerIndexQueryBound`, `OracleComp.IsTotalQueryBound` and
`OracleComp.AllQueriesSatisfy`, and `QueryBound/Simulation.lean`, which carries these bounds
through `simulateQ`. It adds one theorem that connects the total query bound to the query
complexity of CSLib.

## Main statements

* `OracleComp.queryUpperBound_of_isTotalQueryBound`: if each `family x` makes at most
  `bound (size x)` queries on every path and `bound` is monotone, then
  `Cslib.Query.UpperBound` holds for the family with the same `size` and `bound`.
-/

public section

universe u v

namespace OracleComp

/-- A total query bound gives a CSLib query-complexity upper bound. Suppose `bound` is monotone
and each `family x` makes at most `bound (size x)` queries on every path, counting every query,
repeated ones included. Then for every oracle that answers each query by a fixed function, and
every input `x` with `size x ≤ n`, the CSLib program `(family x).toQueryProgram` makes at most
`bound n` queries. -/
theorem queryUpperBound_of_isTotalQueryBound {ι α : Type u} {X : Type v}
    {spec : OracleSpec.{u, u} ι} (family : X → OracleComp spec α) {size : X → ℕ}
    {bound : ℕ → ℕ} (hmono : Monotone bound)
    (h : ∀ x, IsTotalQueryBound (family x) (bound (size x))) :
    Cslib.Query.UpperBound (fun x => (family x).toQueryProgram) size bound :=
  PFunctor.FreeM.queryUpperBound_of_isTotalRollBound (P := spec.toPFunctor) family hmono
    (fun x => (isTotalQueryBound_iff_isRollBound _ _).mp (h x))

end OracleComp
