/-
Copyright (c) 2026 Tom Wambsgans, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Alexander Hicks
-/

module
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose
public import PolyFun.PFunctor.Handler.Free

/-!
# Dependent answer representations for oracle handlers

Let `R` and `S` be two specifications with the same inputs, and let
`e : ∀ input, R input ≃ S input` identify their answer types at each input. The handler
`QueryImpl.relabel e` answers each query of `R` by making the query at the same input to `S`, once,
and converting the `S`-answer back into an `R`-answer with the inverse `(e input).symm`. Running
a computation over `R` under this handler gives a computation over `S`. Relabelling with `e` and
then with the inverse equivalences recovers the original computation.

The handler is the one-query handler of the polynomial lens `QueryImpl.answerLens e`, which keeps
the input and maps the answer back through `(e input).symm`.

## Main definitions

* `QueryImpl.answerLens e`: the lens from `R` to `S` that keeps each input and maps each answer
  back through `(e input).symm`.
* `QueryImpl.relabel e`: the handler of `R` in `OracleComp S` that queries `S` at the same input
  and converts the answer with `(e input).symm`.

## Main statements

* `QueryImpl.relabel_apply`: `relabel e input = (e input).symm <$> liftM (S.query input)`.
* `QueryImpl.simulateQ_relabel_symm_relabel`, `QueryImpl.simulateQ_relabel_relabel_symm`:
  relabelling with `e` and then with the inverse, in either order, gives back the computation.
-/

public section

universe u v

open OracleComp OracleSpec

namespace QueryImpl

variable {ι : Type u} {R S : OracleSpec.{u, v} ι}

/-- The lens from `R` to `S` that keeps each input and maps the `S`-answer at `input` back to an
`R`-answer with `(e input).symm`. -/
@[expose] def answerLens (e : ∀ input, R input ≃ S input) :
    PFunctor.Lens R.toPFunctor S.toPFunctor where
  toFunA := id
  toFunB input := (e input).symm

/-- The handler of `R` in `OracleComp S` that answers the query `input` by querying `S` at the
same input and converting the answer to an `R`-answer with `(e input).symm`. -/
@[expose] def relabel (e : ∀ input, R input ≃ S input) : QueryImpl R (OracleComp S) :=
  ofHandler (PFunctor.Handler.ofLens (answerLens e))

/-- `relabel e` queries `S` at the same input and converts the answer with `(e input).symm`. -/
@[simp, grind =] theorem relabel_apply (e : ∀ input, R input ≃ S input) (input : ι) :
    relabel e input = (e input).symm <$> (liftM (S.query input) : OracleComp S (S input)) :=
  rfl

/-- Relabelling a program over `R` with `e` and then with the inverse equivalences gives back the
program. -/
theorem simulateQ_relabel_symm_relabel (e : ∀ input, R input ≃ S input)
    {α : Type v} (program : OracleComp R α) :
    simulateQ (relabel (fun input => (e input).symm)) (simulateQ (relabel e) program) =
      program := by
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := QueryImpl.id' _), simulateQ_id']
  intro input
  simp [relabel_apply]

/-- Relabelling a program over `S` with the inverse equivalences and then with `e` gives back the
program. -/
theorem simulateQ_relabel_relabel_symm (e : ∀ input, R input ≃ S input)
    {α : Type v} (program : OracleComp S α) :
    simulateQ (relabel e) (simulateQ (relabel (fun input => (e input).symm)) program) =
      program := by
  simpa only [Equiv.symm_symm] using
    simulateQ_relabel_symm_relabel (fun input => (e input).symm) program

end QueryImpl
