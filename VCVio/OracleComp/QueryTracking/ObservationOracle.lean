/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import ToMathlib.Control.WriterT
public import VCVio.OracleComp.Coercions.Add.Basic
public import VCVio.OracleComp.HasQuery.Basic
public import VCVio.OracleComp.QueryTracking.CountingOracle.Core

/-!
# Recording side-channel observations

An observation is a query to the oracle `ObsSpec Ev`: its input is an event `e : Ev` and its answer
is `PUnit`. A program emits events by making such queries. A handler then either records the
events in a trace or discards them, and the same program runs either way.

Use `observe e` to emit `e` in a monad that lifts `OracleQuery (ObsSpec Ev)`. Code written for any
monad with `HasQuery (ObsSpec Ev) m` emits `e` with `HasQuery.query e`. For such code, use
`HasQuery.obsDiscard` locally to ignore every event, or `HasQuery.obsAccumulate encode` to write
`encode e` to a `WriterT` trace. They do not affect `observe`, which lifts the primitive query and
does not go through `HasQuery`.

For a program `oa` over `spec + ObsSpec Ev`, both `eraseObs base oa` and `runObs base encode oa`
answer the queries to `spec` with the handler `base : QueryImpl spec m`, in any monad `m`.
`eraseObs` discards events. `runObs` returns the output paired with the product of the encoded
events, multiplied in execution order (earlier events on the left). In a lawful base monad,
discarding the trace of `runObs` gives `eraseObs` (`fst_map_runObs`). Two programs can return the
same value and emit different events. For oracle computations, `OracleComp.Leakage.ProbLeakFree`
compares the distributions of their encoded traces.

## Main definitions

* `ObsSpec Ev`: the observation oracle, with events `Ev` as inputs and `PUnit` answers.
* `observe e`: emit the event `e`.
* `HasQuery.obsDiscard`, `HasQuery.obsAccumulate encode`: `HasQuery` implementations that discard
  each event or write its encoding to a `WriterT` trace.
* `eraseObsImpl base`: turns a handler `base` for `spec` into a handler for `spec + ObsSpec Ev`
  that answers `spec` queries with `base` and discards events.
* `eraseObs base oa`: run `oa` with `eraseObsImpl base`.
* `runObs base encode oa`: run `oa` with `base` and return the output with the product of the
  encoded events.

## Main statements

* `fst_map_runObs`: discarding the trace of `runObs base encode oa` gives `eraseObs base oa`.
* `support_fst_runObs`: the same for the possible outputs.
* `runObs_bind`, `runObs_observe`, `runObs_liftComp`: `runObs` multiplies the traces of a bind,
  `observe e` has trace `encode e`, and a computation over `spec` lifted to `spec + ObsSpec Ev`
  has trace `1`.
-/

@[expose] public section

open OracleSpec OracleComp

universe u

variable {ι : Type u} {spec : OracleSpec ι} {Ev : Type u} {ω : Type u} {α β : Type u}

/-! ### Observation Spec -/

/-- An observation query carries an event as its input. Its `PUnit` response lets the program
continue whether the handler records or discards the event. -/
abbrev ObsSpec (Ev : Type u) : OracleSpec.{u, u} Ev := fun _ => PUnit.{u + 1}

/-! ### Emitting and handling events -/

section HasQueryObs

variable {m : Type u → Type*} [Monad m]

/-- Emit the event `e`: the observation query on input `e`, lifted into the monad `m`. -/
def observe [MonadLiftT (OracleQuery (ObsSpec Ev)) m] (e : Ev) : m PUnit :=
  (ObsSpec Ev).query e

namespace HasQuery

/-- A `HasQuery` implementation that answers every observation query with `pure PUnit.unit`. -/
@[reducible]
def obsDiscard : HasQuery (ObsSpec Ev) m where
  query _ := pure PUnit.unit

/-- A `HasQuery` implementation that writes `encode e` to the `WriterT` trace for each event. -/
@[reducible]
def obsAccumulate (encode : Ev → ω) : HasQuery (ObsSpec Ev) (WriterT ω m) where
  query e := tell (encode e)

end HasQuery

end HasQueryObs

/-! ### Erasing events and collecting traces -/

section SimulateQ

variable {m : Type u → Type*} [Monad m]

/-- The handler for `spec + ObsSpec Ev` that answers each query to `spec` with the handler
`base : QueryImpl spec m` and answers each observation with `pure PUnit.unit`, discarding the
event. The handler runs in the monad `m` of `base`: it works in any monad, not only in
`OracleComp spec`. -/
@[simps -isSimp]
def eraseObsImpl (base : QueryImpl spec m) : QueryImpl (spec + ObsSpec Ev) m where
  toFun
  | .inl t => base t
  | .inr _ => pure PUnit.unit

@[simp, grind =]
lemma eraseObsImpl_inl (base : QueryImpl spec m) (t : ι) :
    eraseObsImpl (Ev := Ev) base (.inl t) = base t := rfl

@[simp, grind =]
lemma eraseObsImpl_inr (base : QueryImpl spec m) (e : Ev) :
    eraseObsImpl base (.inr e) = (pure PUnit.unit : m PUnit) := rfl

/-- Run `oa` with `eraseObsImpl base`: `base` answers the queries to `spec`, and every
observation is discarded. Each `observe e` does nothing. -/
def eraseObs (base : QueryImpl spec m) (oa : OracleComp (spec + ObsSpec Ev) α) : m α :=
  simulateQ (eraseObsImpl base) oa

@[simp]
lemma eraseObs_pure (base : QueryImpl spec m) (x : α) :
    eraseObs (Ev := Ev) base (pure x) = pure x := rfl

@[simp]
lemma eraseObs_bind [LawfulMonad m] (base : QueryImpl spec m)
    (oa : OracleComp (spec + ObsSpec Ev) α) (ob : α → OracleComp (spec + ObsSpec Ev) β) :
    eraseObs base (oa >>= ob) = eraseObs base oa >>= fun x => eraseObs base (ob x) := by
  simp [eraseObs]

/-! ### Running Observed Computations -/

section runObs

variable [Monoid ω]

/-- Cost function for observation: base queries cost `1`, the monoid identity, and add nothing to
the trace; observation events cost `encode e`. -/
def obsCostFn (encode : Ev → ω) : (spec + ObsSpec Ev).Domain → ω
  | .inl _ => 1
  | .inr e => encode e

/-- Run `oa` with `base` answering the queries to `spec`, and return the output paired with the
trace: the product, in execution order, of `encode e` over the events `e` that `oa` emits. Queries
to `spec` contribute `1`. It is the run of `(eraseObsImpl base).withCost (obsCostFn encode)`,
in the monad `m` of `base`. -/
def runObs (base : QueryImpl spec m) (encode : Ev → ω)
    (oa : OracleComp (spec + ObsSpec Ev) α) : m (α × ω) :=
  (simulateQ ((eraseObsImpl base).withCost (obsCostFn encode)) oa).run

@[simp]
lemma runObs_pure (base : QueryImpl spec m) (encode : Ev → ω) (x : α) :
    runObs base encode (pure x) = pure (x, 1) := rfl

/-- Discarding the trace of `runObs base encode oa` gives `eraseObs base oa`. -/
theorem fst_map_runObs [LawfulMonad m] (base : QueryImpl spec m) (encode : Ev → ω)
    (oa : OracleComp (spec + ObsSpec Ev) α) :
    (fun z : α × ω => z.1) <$> runObs base encode oa = eraseObs base oa :=
  QueryImpl.fst_map_run_withCost (eraseObsImpl base) (obsCostFn encode) oa

/-- With `MonadAttach m`, the possible return values after dropping the trace are those of
`eraseObs base oa`. Apply `fst_map_runObs` directly to rewrite the projected computation under
an observation such as `evalDist` when the base monad has that interpretation. -/
lemma support_fst_runObs [LawfulMonad m] [MonadAttach m]
    (base : QueryImpl spec m) (encode : Ev → ω) (oa : OracleComp (spec + ObsSpec Ev) α) :
    support ((fun z : α × ω => z.1) <$> runObs base encode oa) = support (eraseObs base oa) := by
  rw [fst_map_runObs]

/-! ### Structural Lemmas for `runObs` -/

@[simp]
lemma runObs_bind [LawfulMonad m] (base : QueryImpl spec m) (encode : Ev → ω)
    (oa : OracleComp (spec + ObsSpec Ev) α) (ob : α → OracleComp (spec + ObsSpec Ev) β) :
    runObs base encode (oa >>= ob) = do
      let ⟨a, w₁⟩ ← runObs base encode oa
      let ⟨b, w₂⟩ ← runObs base encode (ob a)
      return (b, w₁ * w₂) := by
  simp [runObs, WriterT.run_bind]

@[simp]
lemma runObs_map [LawfulMonad m] (base : QueryImpl spec m) (encode : Ev → ω)
    (oa : OracleComp (spec + ObsSpec Ev) α) (f : α → β) :
    runObs base encode (f <$> oa) = Prod.map f id <$> runObs base encode oa := by
  simp only [runObs, simulateQ_map, WriterT.run_map']

/-- `runObs` on a single base-spec query lifted into `spec + ObsSpec Ev`: the trace is `1`. -/
@[simp]
lemma runObs_liftM_query_inl [LawfulMonad m] (base : QueryImpl spec m)
    (encode : Ev → ω) (t : spec.Domain) :
    runObs base encode ((liftM (OracleSpec.query t : OracleQuery spec _) :
        OracleComp (spec + ObsSpec Ev) _)) = (·, 1) <$> base t := by
  change (simulateQ ((eraseObsImpl base).withCost (obsCostFn encode))
    (liftM ((spec + ObsSpec Ev).query (Sum.inl t)))).run = _
  rw [simulateQ_spec_query, QueryImpl.withCost_apply, eraseObsImpl_inl]
  simp [obsCostFn]

/-- `runObs` on a lifted base-spec computation: the trace is `1` (monoid identity). -/
@[simp]
lemma runObs_liftComp [LawfulMonad m] (base : QueryImpl spec m) (encode : Ev → ω)
    (oa : OracleComp spec α) :
    runObs base encode ((liftM oa : OracleComp (spec + ObsSpec Ev) α)) =
      (·, 1) <$> simulateQ base oa := by
  change runObs base encode (liftComp oa (spec + ObsSpec Ev)) = _
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t oa ih =>
    simp only [OracleComp.liftComp_bind, OracleComp.liftComp_query,
      OracleQuery.cont_query, id_map, OracleQuery.input_query, runObs_bind,
      simulateQ_bind, simulateQ_query, map_bind, bind_map_left, ih]
    simp [runObs_liftM_query_inl]

/-- `runObs` on `observe e`: the result is `PUnit.unit` with trace `encode e`. -/
@[simp]
lemma runObs_observe [LawfulMonad m] (base : QueryImpl spec m) (encode : Ev → ω) (e : Ev) :
    runObs base encode (observe (Ev := Ev) e :
        OracleComp (spec + ObsSpec Ev) PUnit) =
      pure (PUnit.unit, encode e) := by
  change (simulateQ ((eraseObsImpl base).withCost (obsCostFn encode))
    (liftM ((spec + ObsSpec Ev).query (Sum.inr e)))).run = _
  rw [simulateQ_spec_query, QueryImpl.withCost_apply, eraseObsImpl_inr]
  simp [obsCostFn]

end runObs

end SimulateQ
