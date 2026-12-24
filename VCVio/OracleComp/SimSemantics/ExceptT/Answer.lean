/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.OracleComp.SimSemantics.SimulateQ
public import PolyFun.PFunctor.Free.Except

/-!
# Exceptional answers and stopped callers

`spec.withExcept ε` has the queries of `spec`, and each answer is either an error in `ε` or an
answer of `spec`. `OracleComp.withExcept` turns a program over `spec` into a program over
`spec.withExcept ε` that stops at the first error answer and returns it. Both are PolyFun's
`PFunctor.withExcept` and `PFunctor.FreeM.withExcept` at oracle interfaces.

A handler into `ExceptT ε m` answers the queries of `spec.withExcept ε` in `m`
(`QueryImpl.exceptAnswers`), and `OracleComp.simulateQ_withExcept` says that interpreting the
stopped program with it is the `ExceptT` run of the original program. The effects the handler
has in `m` before an error, such as charged cost or changed state, are those of that run.

## Main definitions

* `OracleSpec.withExcept spec ε`: the queries of `spec`, each answered by an error in `ε` or by an
  answer of `spec`.
* `QueryImpl.exceptAnswers impl`: a handler `impl` into `ExceptT ε m` as a handler of
  `spec.withExcept ε` into `m`; its answer to the query `t` is `(impl t).run`.
* `OracleComp.withExcept ε client`: the program over `spec.withExcept ε` that asks the queries of
  `client`, stops at the first error answer and returns it.

## Main statements

* `OracleComp.simulateQ_withExcept`: running `withExcept ε client` with `impl.exceptAnswers` is
  `(simulateQ impl client).run`.
* `OracleComp.withExcept_bind`: in the stopped program of a bind, the tail runs only when the
  prefix returns `.ok`.
-/

public section

universe w u uε uα v

open OracleSpec

namespace OracleSpec

/-- The same queries, with each answer either an error or an answer of `spec`. -/
@[reducible, expose]
def withExcept {ι : Type w} (spec : OracleSpec.{w, u} ι) (ε : Type uε) : OracleSpec ι :=
  ofFn fun t => Except ε (spec.Range t)

/-- The interface of `spec.withExcept ε` is PolyFun's `withExcept` of the interface of `spec`. -/
theorem toPFunctor_withExcept {ι : Type w} (spec : OracleSpec.{w, u} ι) (ε : Type uε) :
    (spec.withExcept ε).toPFunctor = spec.toPFunctor.withExcept ε := rfl

end OracleSpec

namespace QueryImpl

variable {ι : Type w} {spec : OracleSpec.{w, u} ι} {ε : Type u} {m : Type u → Type v}

/-- A handler into `ExceptT ε m`, as a handler into `m` for the interface with exceptional
answers: the answer to a query is the handler's result or its error. -/
@[expose]
def exceptAnswers (impl : QueryImpl spec (ExceptT ε m)) : QueryImpl (spec.withExcept ε) m :=
  ofHandler impl.toHandler.exceptAnswers

@[simp]
theorem exceptAnswers_apply (impl : QueryImpl spec (ExceptT ε m)) (t : spec.Domain) :
    impl.exceptAnswers t = (impl t).run := rfl

end QueryImpl

namespace OracleComp

section withExcept

variable {ι : Type w} {spec : OracleSpec.{w, u} ι} {ε : Type uε}

/-- The program that asks the queries of `client` with exceptional answers, stops at the first
error answer and returns it. -/
@[expose]
def withExcept {α : Type uα} (ε : Type uε) (client : OracleComp spec α) :
    OracleComp (spec.withExcept ε) (Except ε α) :=
  PFunctor.FreeM.withExcept (ε := ε) client

/-- A pure client returns its value without asking a query. -/
@[simp]
theorem withExcept_pure {α : Type uα} (a : α) :
    withExcept ε (pure a : OracleComp spec α) = pure (.ok a) :=
  PFunctor.FreeM.withExcept_pure a

/-- The stopped bind runs its tail only after a successful prefix. -/
theorem withExcept_bind {α β : Type uα} (client : OracleComp spec α)
    (tail : α → OracleComp spec β) :
    withExcept ε (client >>= tail) = (do
      let reply ← withExcept ε client
      match reply with
      | .error error => pure (.error error)
      | .ok a => withExcept ε (tail a)) := by
  refine (PFunctor.FreeM.withExcept_bind (ε := ε) client tail).trans ?_
  exact congrArg _ (funext fun reply => by cases reply <;> rfl)

/-- A single query becomes the same query with an exceptional answer. -/
@[simp]
theorem withExcept_query (t : spec.Domain) :
    withExcept ε (liftM (spec.query t) : OracleComp spec (spec.Range t)) =
      liftM ((spec.withExcept ε).query t) := by
  refine (PFunctor.FreeM.withExcept_liftBind (P := spec.toPFunctor) (ε := ε) t
    PFunctor.FreeM.pure).trans ?_
  change PFunctor.FreeM.liftBind (P := (spec.withExcept ε).toPFunctor) t _ = _
  exact congrArg _ (funext fun reply => by cases reply <;> rfl)

/-- An error answer stops the program before any later query. -/
theorem withExcept_query_bind {α : Type u} (t : spec.Domain)
    (tail : spec.Range t → OracleComp spec α) :
    withExcept ε (liftM (spec.query t) >>= tail) = (do
      let reply ← liftM ((spec.withExcept ε).query t)
      match reply with
      | .error error => pure (.error error)
      | .ok a => withExcept ε (tail a)) := by
  rw [withExcept_bind, withExcept_query]
  exact bind_congr fun reply => by cases reply <;> rfl

end withExcept

section simulateQ

variable {ι : Type w} {spec : OracleSpec.{w, u} ι}

/-- Interpreting the stopped program with exceptional answers is the `ExceptT` run of the original
program. Every effect in `m` is kept, including those of the failing query. -/
@[simp]
theorem simulateQ_withExcept {ε α : Type u} {m : Type u → Type v} [Monad m]
    (impl : QueryImpl spec (ExceptT ε m)) (client : OracleComp spec α) :
    simulateQ impl.exceptAnswers (withExcept ε client) = (simulateQ impl client).run :=
  PFunctor.FreeM.liftM_withExcept impl.toHandler client

/-- Under any handler of the exceptional interface, a query followed by a tail runs the query,
and continues with the tail only on an ordinary answer. -/
theorem simulateQ_withExcept_query_bind {ε : Type uε} {α : Type u}
    {m : Type (max uε u) → Type v} [Monad m]
    (backend : QueryImpl (spec.withExcept ε) m) (t : spec.Domain)
    (tail : spec.Range t → OracleComp spec α) :
    simulateQ backend (withExcept ε (liftM (spec.query t) >>= tail)) = (do
      let reply ← backend t
      match reply with
      | .error error => pure (.error error)
      | .ok a => simulateQ backend (withExcept ε (tail a))) := by
  simp only [simulateQ]
  rw [withExcept_query_bind, OracleComp.liftM_def, ← PFunctor.FreeM.bind_eq_bind,
    PFunctor.FreeM.liftObj_bind, PFunctor.FreeM.liftM]
  exact bind_congr fun reply => by cases reply <;> rfl

end simulateQ

end OracleComp
