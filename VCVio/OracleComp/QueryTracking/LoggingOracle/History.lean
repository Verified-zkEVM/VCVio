/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.SimSemantics.StateT.Basic

/-!
# Histories of logged service calls

This file splits each execution path of a logged run into the execution paths of its handler
calls. A proof can then reason about each logged service call together with the state in which
the service answered it.

A program `body : OracleComp (spec + sig) α` queries two sets of oracles. The handler
`ambient : QueryImpl spec (StateT σ (OracleComp targetSpec))` answers the queries to `spec`, and
the handler `service : QueryImpl sig (StateT σ (OracleComp targetSpec))` answers the queries to
`sig`. Both handlers share one state of type `σ` and make queries to `targetSpec`. The logged run
of `body` from the state `s` is
`((simulateQ (ambient.liftTarget _ + service.withLogging) body).run).run s`. It returns the output
of `body`, the log of the `sig` queries and their answers in execution order, and the final state.
Only the service queries are logged.

An execution path (`PFunctor.FreeM.Path`) of a computation chooses an answer at each of its
queries, and determines the result (`PFunctor.FreeM.output`). A history
(`QueryImpl.LoggedHistory`) follows `body` query by query. At each query it holds an execution
path of the handler call that answers it, and the rest of the history starts from the answer and
the state at the end of that path. `QueryImpl.LoggedHistory.fullPath` joins these paths into one
execution path of the logged run, and every execution path arises this way.

The checkpoints of a history are its service calls in execution order, each with its request,
the state before the call and the path of the call. Their log entries are the log at the end of
the full path. A service call that makes no target queries still has a checkpoint. The position of
a checkpoint counts service calls, not target queries. The results are about possible executions:
they put no probability on histories. All input, answer, output and state types are in `Type`.

## Main definitions

* `QueryImpl.LoggedRunPath ambient service body s`: the execution paths of the logged run.
* `QueryImpl.LoggedHistory ambient service body s`: for each query of `body`, an execution path of
  the handler call that answers it, each starting where the previous one ended.
* `QueryImpl.LoggedHistory.fullPath`: the execution path of the logged run made of these paths.
* `QueryImpl.LoggedHistory.Checkpoint service`: one service call, with its request, the state
  before it and its execution path.
* `QueryImpl.LoggedHistory.checkpoints`: the service calls of a history in execution order.
* `QueryImpl.LoggedHistory.Checkpoint.entry`: the log entry of a service call, its request with
  the answer at the end of its path.

## Main statements

* `QueryImpl.LoggedHistory.fullPath_surjective`: every execution path of the logged run is the
  full path of some history.
* `QueryImpl.LoggedHistory.checkpoints_log`: the entries of the checkpoints of a history are the
  service log at the end of its full path.
* `QueryImpl.exists_loggedHistory_of_mem_support`: every possible output, log and final state of
  the logged run comes from some history whose checkpoint entries are that log.
-/

public section

namespace QueryImpl

open PFunctor.FreeM

private def bindEquiv {P : PFunctor.{0, 0}} {α β : Type}
    (body : PFunctor.FreeM P α) (next : α → PFunctor.FreeM P β) :
    Path (body >>= next) ≃ ((head : Path body) × Path (next (output body head))) := by
  let suffix := fun head : Path body => next (output body head)
  let appendEquiv : Path (PFunctor.FreeM.append body suffix) ≃
      ((head : Path body) × Path (suffix head)) := {
    toFun := Path.split body suffix
    invFun := fun h => Path.append body suffix h.1 h.2
    left_inv := Path.append_split body suffix
    right_inv := by intro h; exact Path.split_append body suffix h.1 h.2 }
  exact (Equiv.cast (congrArg (fun p : PFunctor.FreeM P β => Path p)
    (PFunctor.FreeM.append_output_eq_bind body next).symm)).trans appendEquiv

private def pushMap {P : PFunctor.{0, 0}} {α β : Type} (f : α → β) :
    (body : PFunctor.FreeM P α) → Path body → Path (f <$> body)
  | .pure _, _ => ⟨⟩
  | .liftBind _ next, ⟨answer, tail⟩ => ⟨answer, pushMap f (next answer) tail⟩

private theorem pushMap_pullMap {P : PFunctor.{0, 0}} {α β : Type} (f : α → β) :
    (body : PFunctor.FreeM P α) → (path : Path (f <$> body)) →
      pushMap f body (Path.pullMap f body path) = path
  | .pure _, _ => rfl
  | .liftBind _ next, ⟨answer, tail⟩ => by
    change (⟨answer, pushMap f (next answer) (Path.pullMap f (next answer) tail)⟩ :
      Path (f <$> PFunctor.FreeM.liftBind _ next)) = ⟨answer, tail⟩
    rw [pushMap_pullMap]

open OracleComp OracleSpec
variable {ι κ τ : Type} {spec : OracleSpec.{0, 0} ι} {sig : OracleSpec.{0, 0} κ}
  {targetSpec : OracleSpec.{0, 0} τ} {σ α : Type}

private abbrev loggedRun (ambient : QueryImpl spec (StateT σ (OracleComp targetSpec)))
    (service : QueryImpl sig (StateT σ (OracleComp targetSpec)))
    (body : OracleComp (spec + sig) α) (s : σ) :=
  ((simulateQ
    (ambient.liftTarget (WriterT (QueryLog sig) (StateT σ (OracleComp targetSpec))) +
      service.withLogging) body).run).run s

/-- The execution paths of the logged run
`((simulateQ (ambient.liftTarget _ + service.withLogging) body).run).run s`, in which `ambient`
answers the queries to `spec`, `service` answers and logs the queries to `sig`, and both share a
state of type `σ`. A path determines the output, the service log and the final state. All input,
answer, output and state types are in `Type`. -/
abbrev LoggedRunPath (ambient : QueryImpl spec (StateT σ (OracleComp targetSpec)))
    (service : QueryImpl sig (StateT σ (OracleComp targetSpec)))
    (body : OracleComp (spec + sig) α) (s : σ) : Type :=
  Path (((simulateQ
    (ambient.liftTarget (WriterT (QueryLog sig) (StateT σ (OracleComp targetSpec))) +
      service.withLogging) body).run).run s)

/-- A history of `body` from the state `s`: for each query of `body`, in execution order, an
execution path of the handler call that answers it. At a query `request` to `spec` it holds a path
`head` of `(ambient request).run s` and a history of the rest of `body` from the answer and the
state at the end of `head`. A query to `sig` is the same with `service`. The ambient calls are
kept although they add no log entry.

Use it, through `exists_loggedHistory_of_mem_support`, to reason about each logged service call
together with the state in which it ran. -/
inductive LoggedHistory
    (ambient : QueryImpl spec (StateT σ (OracleComp targetSpec)))
    (service : QueryImpl sig (StateT σ (OracleComp targetSpec))) :
    OracleComp (spec + sig) α → σ → Type
  | done (value : α) (s : σ) : LoggedHistory ambient service (pure value) s
  | ambient (request : spec.Domain)
      (next : spec.Range request → OracleComp (spec + sig) α) (s : σ)
      (head : Path ((ambient request).run s))
      (tail : LoggedHistory ambient service
        (next (output ((ambient request).run s) head).1)
        (output ((ambient request).run s) head).2) :
      LoggedHistory ambient service (OracleComp.queryBind (.inl request) next) s
  | service (request : sig.Domain)
      (next : sig.Range request → OracleComp (spec + sig) α) (s : σ)
      (head : Path ((service request).run s))
      (tail : LoggedHistory ambient service
        (next (output ((service request).run s) head).1)
        (output ((service request).run s) head).2) :
      LoggedHistory ambient service (OracleComp.queryBind (.inr request) next) s

private theorem ambient_step
    (ambient : QueryImpl spec (StateT σ (OracleComp targetSpec)))
    (service : QueryImpl sig (StateT σ (OracleComp targetSpec))) (request : spec.Domain)
    (next : spec.Range request → OracleComp (spec + sig) α) (s : σ) :
    loggedRun ambient service (liftM ((spec + sig).query (.inl request)) >>= next) s =
      (ambient request).run s >>= fun z => loggedRun ambient service (next z.1) z.2 := by
  unfold loggedRun
  rw [QueryImpl.simulateQ_add_query_bind_left]
  simp only [QueryImpl.liftTarget_apply, WriterT.run_bind', WriterT.run_monadLift',
    StateT.run_bind, StateT.run_map, bind_map_left, List.empty_eq, List.nil_append]
  apply bind_congr
  intro z
  change id <$> _ = _
  exact PFunctor.FreeM.id_map _

private theorem service_step
    (ambient : QueryImpl spec (StateT σ (OracleComp targetSpec)))
    (service : QueryImpl sig (StateT σ (OracleComp targetSpec))) (request : sig.Domain)
    (next : sig.Range request → OracleComp (spec + sig) α) (s : σ) :
    loggedRun ambient service (liftM ((spec + sig).query (.inr request)) >>= next) s =
      (service request).run s >>= fun z =>
        (fun result : (α × QueryLog sig) × σ =>
          ((result.1.1, [⟨request, z.1⟩] ++ result.1.2), result.2)) <$>
            loggedRun ambient service (next z.1) z.2 := by
  unfold loggedRun
  rw [QueryImpl.simulateQ_add_query_bind_right]
  simp only [WriterT.run_bind', QueryImpl.run_withLogging_apply, StateT.run_bind,
    StateT.run_pure, StateT.run_map, bind_assoc]
  apply bind_congr
  intro z
  rfl

/-- Join the paths of a history into one execution path of the logged run of `body` from `s`. -/
def LoggedHistory.fullPath
    {ambient : QueryImpl spec (StateT σ (OracleComp targetSpec))}
    {service : QueryImpl sig (StateT σ (OracleComp targetSpec))}
    {body : OracleComp (spec + sig) α} {s : σ} :
    LoggedHistory ambient service body s → LoggedRunPath ambient service body s
  | .done value initial => by
    change Path (pure ((value, []), initial) : OracleComp targetSpec _)
    exact ⟨⟩
  | .ambient request next initial head tail => by
    change Path (loggedRun ambient service
      (liftM ((spec + sig).query (.inl request)) >>= next) initial)
    let transport := Equiv.cast (congrArg
      (fun p : OracleComp targetSpec ((α × QueryLog sig) × σ) => Path p)
      (ambient_step ambient service request next initial))
    exact transport.symm ((bindEquiv ((ambient request).run initial)
      (fun z => loggedRun ambient service (next z.1) z.2)).symm ⟨head, tail.fullPath⟩)
  | .service request next initial head tail => by
    change Path (loggedRun ambient service
      (liftM ((spec + sig).query (.inr request)) >>= next) initial)
    let transport := Equiv.cast (congrArg
      (fun p : OracleComp targetSpec ((α × QueryLog sig) × σ) => Path p)
      (service_step ambient service request next initial))
    exact transport.symm ((bindEquiv ((service request).run initial)
      (fun z => (fun result : (α × QueryLog sig) × σ =>
        ((result.1.1, [⟨request, z.1⟩] ++ result.1.2), result.2)) <$>
          loggedRun ambient service (next z.1) z.2)).symm
      ⟨head, pushMap _ _ tail.fullPath⟩)

/-- Every execution path of the logged run is the full path of some history. The statement is an
equality of paths, not only of their results. -/
theorem LoggedHistory.fullPath_surjective
    (ambient : QueryImpl spec (StateT σ (OracleComp targetSpec)))
    (service : QueryImpl sig (StateT σ (OracleComp targetSpec)))
    (body : OracleComp (spec + sig) α) :
    ∀ s (path : LoggedRunPath ambient service body s),
      ∃ h : LoggedHistory ambient service body s, h.fullPath = path := by
  induction body using OracleComp.inductionOn with
  | pure value =>
    intro s path
    cases path
    exact ⟨.done value s, rfl⟩
  | query_bind input next ih =>
    intro s path
    cases input with
    | inl request =>
      let headProgram := (ambient request).run s
      let suffix := fun z : spec.Range request × σ => loggedRun ambient service (next z.1) z.2
      let equation := ambient_step ambient service request next s
      let castPath := Equiv.cast (congrArg
        (fun p : OracleComp targetSpec ((α × QueryLog sig) × σ) => Path p) equation)
      let path' := castPath path
      let pieces := bindEquiv headProgram suffix path'
      obtain ⟨tail, htail⟩ :=
        ih (output headProgram pieces.1).1 (output headProgram pieces.1).2 pieces.2
      refine ⟨.ambient request next s pieces.1 tail, ?_⟩
      apply castPath.injective
      change castPath (castPath.symm
        ((bindEquiv headProgram suffix).symm ⟨pieces.1, tail.fullPath⟩)) = path'
      rw [Equiv.apply_symm_apply]
      rw [htail]
      exact (bindEquiv headProgram suffix).symm_apply_apply path'
    | inr request =>
      let headProgram := (service request).run s
      let suffix := fun z : sig.Range request × σ => (fun result : (α × QueryLog sig) × σ =>
        ((result.1.1, [⟨request, z.1⟩] ++ result.1.2), result.2)) <$>
          loggedRun ambient service (next z.1) z.2
      let equation := service_step ambient service request next s
      let castPath := Equiv.cast (congrArg
        (fun p : OracleComp targetSpec ((α × QueryLog sig) × σ) => Path p) equation)
      let path' := castPath path
      let pieces := bindEquiv headProgram suffix path'
      let returned := output headProgram pieces.1
      let erase := fun result : (α × QueryLog sig) × σ =>
        ((result.1.1, [⟨request, returned.1⟩] ++ result.1.2), result.2)
      let remainder := loggedRun ambient service (next returned.1) returned.2
      let tailPath := Path.pullMap erase remainder pieces.2
      obtain ⟨tail, htail⟩ := ih returned.1 returned.2 tailPath
      refine ⟨.service request next s pieces.1 tail, ?_⟩
      apply castPath.injective
      change castPath (castPath.symm ((bindEquiv headProgram suffix).symm
        ⟨pieces.1, pushMap erase remainder tail.fullPath⟩)) = path'
      rw [Equiv.apply_symm_apply]
      rw [htail, pushMap_pullMap]
      exact (bindEquiv headProgram suffix).symm_apply_apply path'

/-- One service call: its request, the state before the call, and an execution path of the call. -/
structure LoggedHistory.Checkpoint
    (service : QueryImpl sig (StateT σ (OracleComp targetSpec))) where
  /-- The service request. -/
  request : sig.Domain
  /-- The state before the call. -/
  before : σ
  /-- An execution path of the call. It determines the answer and the state after the call. -/
  path : Path ((service request).run before)

/-- The service calls of a history, in execution order. A service call that makes no target
queries still gives a checkpoint. Ambient calls between two service calls can change the state. -/
@[expose] def LoggedHistory.checkpoints
    {ambient : QueryImpl spec (StateT σ (OracleComp targetSpec))}
    {service : QueryImpl sig (StateT σ (OracleComp targetSpec))}
    {body : OracleComp (spec + sig) α} {s : σ} :
    LoggedHistory ambient service body s → List (LoggedHistory.Checkpoint service)
  | .done _ _ => []
  | .ambient _ _ _ _ tail => tail.checkpoints
  | .service request _ initial head tail => ⟨request, initial, head⟩ :: tail.checkpoints

private theorem output_cast_symm {P : PFunctor.{0, 0}} {a : Type}
    {left right : PFunctor.FreeM P a} (eqn : left = right) (path : Path right) :
    output left ((Equiv.cast (congrArg (fun p : PFunctor.FreeM P a => Path p) eqn)).symm path) =
      output right path := by
  cases eqn
  rfl

private theorem output_append {P : PFunctor.{0, 0}} {a b : Type} :
    (body : PFunctor.FreeM P a) → (next : Path body → PFunctor.FreeM P b) →
    (head : Path body) → (tail : Path (next head)) →
      output (PFunctor.FreeM.append body next) (Path.append body next head tail) =
        output (next head) tail
  | .pure _, _, _, _ => rfl
  | .liftBind _ next, suffix, ⟨answer, head⟩, tail =>
    output_append (next answer) (fun p => suffix ⟨answer, p⟩) head tail

private theorem output_bindEquiv {P : PFunctor.{0, 0}} {a b : Type}
    (body : PFunctor.FreeM P a) (next : a → PFunctor.FreeM P b)
    (head : Path body) (tail : Path (next (output body head))) :
    output (body >>= next) ((bindEquiv body next).symm ⟨head, tail⟩) =
      output (next (output body head)) tail := by
  change output (body >>= next)
    ((Equiv.cast (congrArg (fun p : PFunctor.FreeM P b => Path p)
      (PFunctor.FreeM.append_output_eq_bind body next).symm)).symm
      (Path.append body (fun p => next (output body p)) head tail)) = _
  rw [output_cast_symm]
  · exact output_append body (fun p => next (output body p)) head tail
  · exact (PFunctor.FreeM.append_output_eq_bind body next).symm

private theorem output_pushMap {P : PFunctor.{0, 0}} {a b : Type} (f : a → b) :
    (body : PFunctor.FreeM P a) → (path : Path body) →
      output (f <$> body) (pushMap f body path) = f (output body path)
  | .pure _, _ => rfl
  | .liftBind _ next, ⟨answer, tail⟩ => output_pushMap f (next answer) tail

/-- The log entry of a service call: its request paired with the answer at the end of its own
path. -/
@[expose] def LoggedHistory.Checkpoint.entry
    {service : QueryImpl sig (StateT σ (OracleComp targetSpec))}
    (c : LoggedHistory.Checkpoint service) :
    (request : sig.Domain) × sig.Range request :=
  ⟨c.request, (output ((service c.request).run c.before) c.path).1⟩

/-- The entries of the checkpoints of a history, in order, are the service log at the end of its
full path. -/
theorem LoggedHistory.checkpoints_log
    {ambient : QueryImpl spec (StateT σ (OracleComp targetSpec))}
    {service : QueryImpl sig (StateT σ (OracleComp targetSpec))} :
    {body : OracleComp (spec + sig) α} → {s : σ} → (h : LoggedHistory ambient service body s) →
      h.checkpoints.map LoggedHistory.Checkpoint.entry =
        (output _ h.fullPath).1.2
  | _, _, .done _ _ => rfl
  | _, _, .ambient request next initial head tail => by
    change tail.checkpoints.map LoggedHistory.Checkpoint.entry =
      (output _ ((Equiv.cast (congrArg
        (fun p : OracleComp targetSpec ((α × QueryLog sig) × σ) => Path p)
        (ambient_step ambient service request next initial))).symm _)).1.2
    rw [output_cast_symm, output_bindEquiv]
    · exact tail.checkpoints_log
    · exact ambient_step ambient service request next initial
  | _, _, .service request next initial head tail => by
    change LoggedHistory.Checkpoint.entry
      (⟨request, initial, head⟩ : LoggedHistory.Checkpoint service) ::
      tail.checkpoints.map LoggedHistory.Checkpoint.entry =
      (output _ ((Equiv.cast (congrArg
        (fun p : OracleComp targetSpec ((α × QueryLog sig) × σ) => Path p)
        (service_step ambient service request next initial))).symm _)).1.2
    rw [output_cast_symm, output_bindEquiv, output_pushMap]
    · change _ :: _ = _ :: _
      rw [tail.checkpoints_log]
      rfl
    · exact service_step ambient service request next initial

/-- Every possible result `z` of the logged run, made of the output, the service log `z.1.2` and
the final state, is the result of the full path of some history whose checkpoint entries are
`z.1.2`. The statement is about possible executions, not a distribution on histories. -/
theorem exists_loggedHistory_of_mem_support
    (ambient : QueryImpl spec (StateT σ (OracleComp targetSpec)))
    (service : QueryImpl sig (StateT σ (OracleComp targetSpec)))
    (body : OracleComp (spec + sig) α) (s : σ)
    (z : (α × QueryLog sig) × σ)
    (hz : z ∈ support (((simulateQ
      (ambient.liftTarget (WriterT (QueryLog sig) (StateT σ (OracleComp targetSpec))) +
        service.withLogging) body).run).run s)) :
    ∃ h : LoggedHistory ambient service body s,
      output _ h.fullPath = z ∧
      h.checkpoints.map LoggedHistory.Checkpoint.entry = z.1.2 := by
  rw [PFunctor.FreeM.support_eq_range_output] at hz
  obtain ⟨path, hpath⟩ := hz
  obtain ⟨h, samePath⟩ := LoggedHistory.fullPath_surjective ambient service body s path
  have same : output _ h.fullPath = z := by rw [samePath]; exact hpath
  exact ⟨h, same, h.checkpoints_log.trans (congrArg (fun p => p.1.2) same)⟩

end QueryImpl
