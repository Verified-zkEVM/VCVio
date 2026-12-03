/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import ToMathlib.Control.WriterT.Map
public import VCVio.OracleComp.QueryTracking.WriterCost

/-!
# Mapping the costs of a charged handler

Lemmas about `AddWriterT.mapCostHom f`, which applies an additive monoid homomorphism `f : C →+ D`
to the cost that a computation writes and leaves its result unchanged. For a handler charged with
`QueryImpl.withAddCost`, mapping the costs gives the same handler charged with the mapped costs.
The same handler `impl` answers every query on both sides, and on both sides the cost of a query
is written before `impl` answers it. Only the cost written for each query changes.

## Main statements

* `QueryImpl.mapCostHom_withAddCost`: the statement for a single query.
* `QueryImpl.mapCostHom_simulateQ_withAddCost`: the statement for the run of a whole program.
-/

public section

open OracleSpec OracleComp

universe v

namespace QueryImpl

variable {ι : Type} {spec : OracleSpec ι} {m : Type → Type v} [Monad m] [LawfulMonad m]
variable {C D α : Type} [AddMonoid C] [AddMonoid D]

/-- On one query, mapping the cost written by `impl.withAddCost cost` by `f` gives
`impl.withAddCost (fun query => f (cost query))`: the handler and the answer are unchanged. -/
theorem mapCostHom_withAddCost (f : C →+ D) (impl : QueryImpl spec m)
    (cost : spec.Domain → C) (input : spec.Domain) :
    AddWriterT.mapCostHom f (impl.withAddCost cost input) =
      impl.withAddCost (fun query => f (cost query)) input := by
  apply WriterT.ext
  simp [withAddCost_apply, AddWriterT.mapCostHom, WriterT.mapOutputHom,
    AddWriterT.addTell, Functor.map_map]

/-- Mapping the cost of a whole run of `body` under `impl.withAddCost cost` by `f` gives the run
of `body` under `impl.withAddCost (fun query => f (cost query))`. -/
theorem mapCostHom_simulateQ_withAddCost (f : C →+ D) (impl : QueryImpl spec m)
    (cost : spec.Domain → C) (body : OracleComp spec α) :
    AddWriterT.mapCostHom f (simulateQ (impl.withAddCost cost) body) =
      simulateQ (impl.withAddCost (fun query => f (cost query))) body := by
  have natural := PFunctor.FreeM.liftM_natural (impl.withAddCost cost)
    (AddWriterT.mapCostHom f) body
  change AddWriterT.mapCostHom f (simulateQ (impl.withAddCost cost) body) =
    simulateQ ⟨fun input => AddWriterT.mapCostHom f (impl.withAddCost cost input)⟩ body at natural
  simpa only [mapCostHom_withAddCost] using natural

end QueryImpl
