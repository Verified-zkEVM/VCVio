/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.OracleComp.QueryTracking.WriterCost.Map

/-!
# Charging queries with two costs at once

This lemma file is about the cost writer `(QueryImpl.id' spec).withAddCost w`, defined through
`QueryImpl.withAddCost` in `VCVio/OracleComp/QueryTracking/CountingOracle/Core.lean`. For each
query `t` it writes the cost `w t` to an `AddWriterT` log and then makes the same query `t` in
`OracleComp spec`. The log of a run holds the sum of the costs of its queries, in the order the
queries are made.

`OracleComp.simulateQ_withAddCost_runAdd` says that charging the queries of a program by
`leftCost`, and then charging the queries of that run by `rightCost`, is the same as charging
each query once by the pair of the two costs. Each cost is summed in the order of the queries,
and neither cost type needs commutative addition. The file therefore uses
`(QueryImpl.id' spec).withAddCost w` and not `addCostOracle w`, which assumes `AddCommMonoid`.
-/

public section

open OracleSpec

namespace OracleComp

/-- Charging the queries of `body` by `leftCost`, and then charging the queries of that run by
`rightCost`, gives the same output and the same two costs as charging each query `t` once by the
pair `(leftCost t, rightCost t)`. -/
theorem simulateQ_withAddCost_runAdd {ι : Type} (spec : OracleSpec ι)
    {α C D : Type} [AddMonoid C] [AddMonoid D]
    (leftCost : spec.Domain → C) (rightCost : spec.Domain → D) (body : OracleComp spec α) :
    (simulateQ ((QueryImpl.id' spec).withAddCost rightCost)
      ((simulateQ ((QueryImpl.id' spec).withAddCost leftCost) body).runAdd)).runAdd =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ ((QueryImpl.id' spec).withAddCost
          (fun input => (leftCost input, rightCost input))) body).runAdd := by
  induction body using OracleComp.inductionOn with
  | pure value => simp
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, AddWriterT.runAdd_bind]
      simp [QueryImpl.withAddCost_apply, AddWriterT.runAdd_bind, ih, Functor.map_map]

end OracleComp
