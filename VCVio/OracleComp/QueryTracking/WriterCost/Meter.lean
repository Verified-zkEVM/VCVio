/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Devon Tuma
-/

module
public import VCVio.OracleComp.QueryTracking.WriterCost.StateT

/-!
# Programs whose written cost is the weight of their queries

A program `x : AddWriterT C (OracleComp spec) α` both makes queries and writes costs to its
writer log. `OracleComp.IsMetered weight x` says the two agree: the cost `x` writes is the sum, in
order, of `weight` over the queries it makes. The predicate does not mention a handler. It is
closed under `pure`, `bind` and `map`, holds for a program whose queries are charged by
`(QueryImpl.id' spec).withAddCost weight`, and passes through any `simulateQ` whose handler is
metered at each query (`OracleComp.IsMetered.simulateQ`).

`OracleComp.IsMetered.run_extendState` is what the predicate is for. Run the program under a
stateful handler `impl`, extended by `QueryImpl.extendState` with a counter that `impl` does not
read and that advances by `weight t` at each query `t`. Then the counter ends at its start
followed by the cost the program wrote.

## Main definitions

* `OracleComp.IsMetered weight x`: the cost `x` writes is the `weight` of the queries it makes.
* `OracleComp.copyCost`: return the written cost a second time, in an outer cost writer.

## Main statements

* `OracleComp.isMetered_iff`: `x` is metered when charging the queries of `x.run` by `weight`
  writes the cost that `x.run` returns.
* `OracleComp.IsMetered.simulateQ`: a `simulateQ` whose handler is metered at each query is
  metered.
* `OracleComp.IsMetered.withAddCost`: a program whose queries are charged by `weight` is metered.
* `OracleComp.IsMetered.run_extendState`: under any stateful handler, a counter advanced by
  `weight` at each query of a metered program ends at its start plus the cost the program wrote.
-/

public section

open OracleSpec

universe v

namespace OracleComp

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {C α β : Type} [AddMonoid C]

/-- Return the written cost a second time, in an outer cost writer. -/
def copyCost : AddWriterT C (OracleComp spec) →ᵐ
    WriterT (Multiplicative C) (AddWriterT C (OracleComp spec)) where
  toFun _ x := WriterT.mk (WriterT.mk ((fun z => ((z.1, z.2), z.2)) <$> x.run))
  toFun_pure' a := by
    apply WriterT.ext; apply WriterT.ext; simp [WriterT.run_pure]
  toFun_bind' x y := by
    apply WriterT.ext; apply WriterT.ext
    simp [WriterT.run_bind, map_bind, bind_map_left, Functor.map_map]

/-- The cost a program writes is the weight of the queries it makes: charging its queries by
`weight` in an outer cost writer gives a copy of the cost it writes itself. -/
def IsMetered (weight : spec.Domain → C) (x : AddWriterT C (OracleComp spec) α) : Prop :=
  WriterT.mapHom (ω := Multiplicative C)
      (simulateQ' ((QueryImpl.id' spec).withAddCost weight)) x = copyCost x

variable {weight : spec.Domain → C}

/-- A program is metered when charging the queries of its underlying program by `weight` writes
the cost that program returns. -/
theorem isMetered_iff {x : AddWriterT C (OracleComp spec) α} :
    IsMetered weight x ↔
      WriterT.run (simulateQ ((QueryImpl.id' spec).withAddCost weight) x.run) =
        (fun z => (z, z.2)) <$> x.run := by
  constructor
  · intro h
    have hrun := congrArg (fun y => WriterT.run (WriterT.run y)) h
    simp only [copyCost, WriterT.run_mapHom] at hrun
    exact hrun
  · intro h
    apply WriterT.ext
    apply WriterT.ext
    simp only [copyCost, WriterT.run_mapHom]
    exact h

namespace IsMetered

/-- A pure program makes no query and writes no cost, so it is metered. -/
protected theorem pure (a : α) : IsMetered weight (pure a : AddWriterT C (OracleComp spec) α) := by
  simp [IsMetered]

/-- A metered program followed by a metered continuation is metered. -/
protected theorem bind {x : AddWriterT C (OracleComp spec) α}
    {f : α → AddWriterT C (OracleComp spec) β} (hx : IsMetered weight x)
    (hf : ∀ a, IsMetered weight (f a)) : IsMetered weight (x >>= f) := by
  unfold IsMetered at *
  rw [MonadHom.mmap_bind, MonadHom.mmap_bind, hx]
  exact bind_congr hf

/-- Mapping the result of a metered program keeps it metered. -/
protected theorem map {x : AddWriterT C (OracleComp spec) α} (f : α → β)
    (hx : IsMetered weight x) : IsMetered weight (f <$> x) := by
  rw [map_eq_bind_pure_comp]
  exact hx.bind fun a => IsMetered.pure _

/-- A fold whose handler is metered at each query is metered. -/
protected theorem simulateQ {κ : Type} {source : OracleSpec.{0, 0} κ}
    (h : QueryImpl source (AddWriterT C (OracleComp spec))) (hh : ∀ t, IsMetered weight (h t))
    (body : OracleComp source α) : IsMetered weight (simulateQ h body) := by
  unfold IsMetered at *
  rw [simulateQ_natural, simulateQ_natural]
  congr 2
  funext t
  exact hh t

/-- A program whose queries are charged by `weight` is metered by `weight`. -/
theorem withAddCost (body : OracleComp spec α) :
    IsMetered weight (simulateQ ((QueryImpl.id' spec).withAddCost weight) body) := by
  refine IsMetered.simulateQ _ (fun t => ?_) body
  apply WriterT.ext; apply WriterT.ext
  simp [QueryImpl.withAddCost_apply, AddWriterT.addTell, WriterT.run_bind, copyCost,
    QueryImpl.id', Functor.map_map]

/-- Writing no cost is metered. -/
theorem addTell_zero :
    IsMetered weight (AddWriterT.addTell (0 : C) : AddWriterT C (OracleComp spec) PUnit) := by
  apply WriterT.ext; apply WriterT.ext
  simp [AddWriterT.addTell, copyCost]

/-- Under any stateful handler, a counter kept in extra state and advanced by `weight` at each
query of a metered program ends at its start followed by the cost the program wrote. The
results, the written cost and the handler's own state are unchanged. -/
theorem run_extendState {σ : Type} {m : Type → Type v} [Monad m] [LawfulMonad m]
    {x : AddWriterT C (OracleComp spec) α} (hx : IsMetered weight x)
    (impl : QueryImpl spec (StateT σ m)) (s : σ) (t : C) :
    (simulateQ (impl.extendState (fun i _ _ _ n => n + weight i)) x.runAdd).run (s, t) =
      (fun z : (α × C) × σ => (z.1, (z.2, t + z.1.2))) <$> (simulateQ impl x.runAdd).run s := by
  have h := congrArg (fun y => (WriterT.run (WriterT.run y))) hx
  simp only [copyCost, WriterT.run_mapHom] at h
  rw [← OracleComp.run_withAddCost_eq_extendState]
  simp [AddWriterT.runAdd, simulateQ_map, Functor.map_map, h]

end IsMetered

end OracleComp
