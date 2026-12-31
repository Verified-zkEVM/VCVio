/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# Allowed-query predicates and adaptive response paths

A handler that returns false avoids the forbidden second query. The structural predicate must
nevertheless reject the program, since a true response reaches that query. The zero-budget bridge
must count forbidden indices, rather than the allowed first query.
-/

public section

namespace VCVioTest.QueryBounds

open OracleComp OracleSpec
open scoped OracleSpec.PrimitiveQuery

abbrev flagSpec : OracleSpec Bool := fun _ => Bool

/-- Query the forbidden index only when the first answer is true. -/
def adaptive : OracleComp flagSpec Bool := do
  let answer ← liftM (flagSpec.query true)
  if answer then liftM (flagSpec.query false) else pure false

/-- All response paths are checked, including the path not taken by the handler below. -/
example : ¬ AllQueriesSatisfy adaptive (· = true) := by
  simp [adaptive, allQueriesSatisfy_query_bind_iff]

/-- Two predicates every query satisfies hold jointly: every query of `adaptive` is to an index
that is `true` or `false`, and to an index equal to itself. -/
example : AllQueriesSatisfy adaptive fun t => (t = true ∨ t = false) ∧ t = t :=
  (allQueriesSatisfy_of_forall (fun t => by cases t <;> simp) adaptive).and
    (allQueriesSatisfy_of_forall (fun _ => rfl) adaptive)

/-- With only the allowed query, the budget for its complement is zero. -/
example : IsQueryBoundP (liftM (flagSpec.query true) : OracleComp flagSpec Bool)
    (fun t => ¬ t = true) 0 := by
  rw [isQueryBoundP_zero_iff]
  simp

/-- Each index is queried at most once, on every response path. -/
theorem adaptive_isQueryBoundP_eq (b : Bool) : IsQueryBoundP adaptive (· = b) 1 := by
  cases b <;> simp [adaptive]

/-- The adaptive choice uses at most two queries under any fixed oracle. The other input returns
immediately and exhausts its zero budget. -/
example : Cslib.Query.UpperBound
    (fun b : Bool => (if b then adaptive else pure false).toQueryProgram)
    (fun b => if b then 2 else 0) id := by
  apply queryUpperBound_of_isTotalQueryBound (spec := flagSpec)
    (fun b : Bool => if b then adaptive else pure false) monotone_id
  intro b
  cases b <;> simp [adaptive]

/-- Budgets on the two indices add up to a budget on their disjunction: every query of
`adaptive`, and there are two on the path through a true answer. -/
example : IsQueryBoundP adaptive (fun t => t = true ∨ t = false) 2 :=
  (adaptive_isQueryBoundP_eq true).or (adaptive_isQueryBoundP_eq false)

/-- The sum is not sharp when the predicates overlap: a single query, counted under both. -/
example : IsQueryBoundP (liftM (flagSpec.query true) : OracleComp flagSpec Bool)
    (fun t => t = true ∨ t = true) 2 :=
  IsQueryBoundP.or (p := (· = true)) (q := (· = true)) (n := 1) (m := 1) (by simp) (by simp)

/-- This deterministic run avoids the forbidden branch and records the answer it received. -/
example :
    (simulateQ (QueryImpl.withLogging (m := Id)
      (⟨fun _ => false⟩ : QueryImpl flagSpec Id)) adaptive).run.run =
    (false, ([⟨true, false⟩] : QueryLog flagSpec)) := by
  simp [adaptive, show Id.run false = false from rfl]

/-- The second call repeats the same input, so its coordinate needs two units. -/
example :
    let p := (liftM (flagSpec.query true) : OracleComp flagSpec Bool) >>= fun _ =>
      (liftM (flagSpec.query true) : OracleComp flagSpec Bool)
    p.IsPerIndexQueryBound (fun b => if b then 2 else 0) ∧
      ¬ p.IsPerIndexQueryBound (fun _ => 1) ∧ p.IsTotalQueryBound 2 := by
  simp

/-! ### Queries on paths that return no result

A bound counts a query when it is made. `unanswered` has no completed path, so its case fails for a
bound that looks only at completed paths. `queryThenFail` completes with `none`, so its case fails
for a bound that looks only at runs returning a value. -/

/-- One oracle whose query has no answer. -/
abbrev emptySpec : OracleSpec Unit := fun _ => Empty

/-- The query is made, and no path continues after it. -/
def unanswered : OracleComp emptySpec Empty := liftM (emptySpec.query ())

example : ¬ IsPerIndexQueryBound unanswered 0 ∧ IsPerIndexQueryBound unanswered 1 := by
  simp [unanswered]

/-- Query once, then abort: every run returns `none`. -/
def queryThenFail : OptionT (OracleComp flagSpec) Bool := do
  let _ ← (OptionT.lift (liftM (flagSpec.query true)) : OptionT (OracleComp flagSpec) Bool)
  failure

example : ¬ IsTotalQueryBound queryThenFail.run 0 ∧ IsTotalQueryBound queryThenFail.run 1 := by
  simp [queryThenFail]

/-! ### Automation

One `grind` call uses the step lemmas of both bounds, here with the queries and the answers in
different universes. Each of the eight lemmas is needed by one case, which fails if the lemma loses
its attribute. -/

section Automation

universe u i

variable {ι : Type i} {spec : OracleSpec.{i, u} ι} {α β : Type u}

example (t : ι) (x : α) (n : ℕ) :
    IsTotalQueryBound (liftM (spec.query t) >>= fun _ => (pure x : OracleComp spec α)) (n + 1) := by
  grind

example (t : ι) (f : spec.Range t → β) :
    IsTotalQueryBound (f <$> (liftM (spec.query t) : OracleComp spec _)) 1 := by grind

variable [DecidableEq ι]

example (t : ι) (x : α) (qb : ι → ℕ) (h : 0 < qb t) :
    IsPerIndexQueryBound (liftM (spec.query t) >>= fun _ => (pure x : OracleComp spec α)) qb := by
  grind

example (t : ι) (f : spec.Range t → β) (qb : ι → ℕ) (h : 0 < qb t) :
    IsPerIndexQueryBound (f <$> (liftM (spec.query t) : OracleComp spec _)) qb := by grind

end Automation

end VCVioTest.QueryBounds
