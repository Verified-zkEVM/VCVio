/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.OracleComp.SimSemantics.ExceptT.Answer
public import ToMathlib.Control.WriterT
public import VCVio.OracleComp.QueryTracking.Structures
public import VCVio.OracleComp.ProbComp.Basic
import Mathlib.Tactic.NormNum

/-!
# Total exceptional answers retain prefix effects

The first request charges three and the second charges five before returning an error.
Both requests change a cache and a decimal trace, including the error-producing request.
The stopped tail would charge 101 and write a third cache entry.
A separate optional answer returns `ok none`, which allows the next request to run.
-/

public section

open OracleComp OracleSpec

namespace VCVioTest.ExceptAnswer

/-- The three request inputs have unit successful answers. -/
abbrev spec : OracleSpec (Fin 3) := Fin 3 →ₒ Unit

/-- A concrete cache records which requests the backend has processed. -/
abbrev Cache := QueryCache spec

/-- Charges distinguish the two-request prefix from its stopped tail. -/
@[expose] def charge (q : Fin 3) : ℕ :=
  match q.val with
  | 0 => 3
  | 1 => 5
  | _ => 101

/-- Both successful and exceptional calls append their input to the trace and cache. -/
@[expose] def nextState (q : Fin 3) (s : ℕ × Cache) : ℕ × Cache :=
  (10 * s.1 + q.val + 1, s.2.cacheQuery q ())

/-- The second request errors after recording its own cost and state changes. -/
@[expose, simps] def request :
    QueryImpl spec (ExceptT Unit (AddWriterT ℕ (StateT (ℕ × Cache) ProbComp))) where
  toFun q := ExceptT.mk <| WriterT.mk <| StateT.mk fun s =>
    pure ((if q = 1 then .error () else .ok (), Multiplicative.ofAdd (charge q)), nextState q s)

/-- The source client contains a third request after the error-producing second request. -/
@[expose] def client : OracleComp spec Unit := do
  let _ ← liftM (spec.query 0)
  let _ ← liftM (spec.query 1)
  let _ ← liftM (spec.query 2)
  pure ()

/-- Prefix cost is `3 + 5`, the trace is `7 -> 71 -> 712`, and both cache entries remain. -/
theorem prefix_joint :
    (simulateQ request.exceptAnswers (withExcept Unit client)).runAdd.run (7, ∅) =
      pure ((Except.error (), 8), (712, ((∅ : Cache).cacheQuery 0 ()).cacheQuery 1 ())) := by
  rw [simulateQ_withExcept]
  norm_num [client, simulateQ_bind, simulateQ_spec_query, ExceptT.run_bind,
    request, AddWriterT.runAdd, WriterT.run_bind, StateT.run_bind, StateT.run_map,
    bind_map_left, map_bind, bind_assoc, Prod.map, nextState, charge, OracleQuery.input_query]
  rfl

/-- A normal optional answer can be absent without being an outer exception. -/
@[expose, simps] def optionalRequest :
    QueryImpl (Bool →ₒ Option Bool) (ExceptT Unit (StateT ℕ ProbComp)) where
  toFun q := ExceptT.mk <| StateT.mk fun used =>
    pure (.ok (if q then some false else none), used + 1)

/-- An absent first answer causes the client to ask its second request. -/
@[expose] def optionalClient : OracleComp (Bool →ₒ Option Bool) (Option Bool) := do
  let first ← liftM ((Bool →ₒ Option Bool).query false)
  if first.isNone then liftM ((Bool →ₒ Option Bool).query true) else pure first

/-- `ok none` continues to a second normal answer and increments the state twice. -/
theorem ok_none_continues :
    (simulateQ optionalRequest.exceptAnswers (withExcept Unit optionalClient)).run 0 =
      pure (Except.ok (some false), 2) := by
  rw [simulateQ_withExcept]
  simp [optionalClient, simulateQ_bind, ExceptT.run_bind,
    optionalRequest, StateT.run_bind]

/-! ## The stopped program itself, with two errors and answers that depend on the query -/

/-- Query `n` is answered in `Fin (n + 1)`. -/
abbrev sized : OracleSpec ℕ := OracleSpec.ofFn fun n => Fin (n + 1)

/-- Ask at `2`, then ask at the answer. -/
def sizedClient : OracleComp sized ℕ := do
  let first ← liftM (sized.query 2)
  let second ← liftM (sized.query first.val)
  pure (first.val + second.val)

/-- The stopped program asks the same two queries, the second at the first ordinary answer, and
returns the first error unchanged. -/
example : withExcept Bool sizedClient = (do
    let first ← liftM ((sized.withExcept Bool).query 2)
    match first with
    | .error error => pure (.error error)
    | .ok first => do
      let second ← liftM ((sized.withExcept Bool).query first.val)
      match second with
      | .error error => pure (.error error)
      | .ok second => pure (.ok (first.val + second.val))) := by
  simp only [sizedClient, withExcept_query_bind, withExcept_pure]
  refine bind_congr fun first => ?_
  cases first with
  | error error => rfl
  | ok first =>
    exact bind_congr fun second => by cases second <;> rfl

/-- A handler that answers the largest value, and fails with `true` at query `1` and `false`
at query `5`. -/
def sizedHandler : QueryImpl sized (ExceptT Bool Id) where
  toFun n := if n = 1 then throw true else if n = 5 then throw false else pure (Fin.last n)

/-- All answers ordinary: the result is returned. -/
example : simulateQ sizedHandler.exceptAnswers (withExcept Bool sizedClient) =
    (pure (.ok 4) : Id (Except Bool ℕ)) := by
  rw [simulateQ_withExcept]
  rfl

/-- An error at the first query is returned with its own value, not the other error. -/
example : simulateQ sizedHandler.exceptAnswers
    (withExcept Bool (liftM (sized.query 1) >>= fun _ => liftM (sized.query 5))) =
    (pure (.error true) : Id (Except Bool (Fin 6))) := by
  rw [simulateQ_withExcept]
  rfl

end VCVioTest.ExceptAnswer
