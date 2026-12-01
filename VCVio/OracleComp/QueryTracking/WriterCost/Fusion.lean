/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Devon Tuma
-/

module
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose
public import PolyFun.Control.Monad.Hom.Writer

/-!
# Interpreting a program whose queries are charged

A program whose queries are charged by `(QueryImpl.id' spec).withAddCost w` can be interpreted by a
handler `impl` in two ways: interpret the charged program under the cost writer, or charge the
handler. `mapHom_simulateQ_id'_withAddCost` says the two agree, and
`simulateQ_withAddCost_runAdd_fusion` is its statement on the pair of result and accumulated cost.

When `impl` realizes each query as a program over a second interface with its own charges, and
the realization of each query costs what the query was charged
(`(QueryImpl.id' T).withAddCost d ∘ₛ impl = impl.withAddCost c`),
`mapHom_simulateQ_withAddCost_of_compose` moves the interpretation inside the charging: the
charged source program, interpreted, is the interpreted program charged at the target. The
condition asks the target charges along every run of a query's realization, summed in order, to
equal the charge `c` of that query. The number of target queries may still depend on answers: a
realization that first makes a query of charge 1, then one query of charge 2 or two of charge 1,
accumulates 3 on every run.
-/

public section

open OracleSpec OracleComp

universe idx idx' v

namespace QueryImpl

variable {ι : Type idx} {spec : OracleSpec.{idx, 0} ι} {C α : Type} [AddMonoid C]

section handler

variable {m : Type → Type v} [Monad m] [LawfulMonad m]

/-- Interpreting a charged program under the cost writer is interpreting the program with the
charged handler. Each charge is recorded before the handler is called. -/
theorem mapHom_simulateQ_id'_withAddCost (impl : QueryImpl spec m) (w : spec.Domain → C)
    (body : OracleComp spec α) :
    WriterT.mapHom (ω := Multiplicative C) (simulateQ' impl)
        (simulateQ ((QueryImpl.id' spec).withAddCost w) body) =
      simulateQ (impl.withAddCost w) body := by
  have point : QueryImpl.mk (fun t => WriterT.mapHom (ω := Multiplicative C) (simulateQ' impl)
      (((QueryImpl.id' spec).withAddCost w) t)) = impl.withAddCost w := by
    ext t : 1
    apply WriterT.ext
    simp [withAddCost, withCost_apply, WriterT.run_bind, simulateQ_map]
  rw [← point]
  exact PFunctor.FreeM.liftM_natural _ _ body

/-- Interpreting a free program with its query charges agrees with charging the handler: the
results and the accumulated costs are the same. -/
theorem simulateQ_withAddCost_runAdd_fusion (impl : QueryImpl spec m) (w : spec.Domain → C)
    (body : OracleComp spec α) :
    simulateQ impl (simulateQ ((QueryImpl.id' spec).withAddCost w) body).runAdd =
      (simulateQ (impl.withAddCost w) body).runAdd := by
  have h := congrArg AddWriterT.runAdd (mapHom_simulateQ_id'_withAddCost impl w body)
  simpa only [AddWriterT.runAdd, WriterT.run_mapHom, simulateQ'_apply, simulateQ_map] using h

end handler

/-- If the realization of each query costs, at the target charges `d`, what the query is charged
by `c`, then interpreting a `c`-charged program is `d`-charging the interpreted program. -/
theorem mapHom_simulateQ_withAddCost_of_compose {κ : Type idx'} {T : OracleSpec.{idx', 0} κ}
    (impl : QueryImpl spec (OracleComp T)) (c : spec.Domain → C) (d : T.Domain → C)
    (h : (QueryImpl.id' T).withAddCost d ∘ₛ impl = impl.withAddCost c)
    (body : OracleComp spec α) :
    WriterT.mapHom (ω := Multiplicative C) (simulateQ' impl)
        (simulateQ ((QueryImpl.id' spec).withAddCost c) body) =
      simulateQ ((QueryImpl.id' T).withAddCost d) (simulateQ impl body) := by
  rw [mapHom_simulateQ_id'_withAddCost, ← h, QueryImpl.simulateQ_compose]

end QueryImpl
