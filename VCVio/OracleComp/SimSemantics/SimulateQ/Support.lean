/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Thomas Coratger
-/

module

public import VCVio.OracleComp.Support
public import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Support of a simulated computation

A handler `impl : QueryImpl spec n` may give fewer answers to a query than the interface allows,
so `simulateQ impl oa` can return only what `oa` can return. These statements concern a handler
into any lawful monad `n` and need no probability semantics.

## Main statements

* `OracleComp.support_simulateQ_subset`: every output of a simulation is in the support of the
  original computation.
* `OracleComp.support_simulateQ_of_support_eq_univ`: the two supports are equal when the handler
  can give every answer to every query.
-/

public section

universe w

open OracleSpec

namespace OracleComp

variable {ι : Type*} {spec : OracleSpec ι} {α : Type w}

/-- Simulating an `OracleComp` through an implementation in a monad `n` can only shrink the
support: any output reachable after simulation was already reachable in the original computation
(where oracle queries may return any value). -/
theorem support_simulateQ_subset
    {n : Type w → Type _} [Monad n] [LawfulMonad n] [MonadAttach n] [LawfulMonadAttach n]
    (impl : QueryImpl spec n) (oa : OracleComp spec α) :
    support (simulateQ impl oa) ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro y hy
    rw [simulateQ_pure] at hy
    simp [← LawfulMonadAttach.eq_of_canReturn_pure hy]
  | query_bind t k ih =>
    intro x hx
    rw [simulateQ_bind, simulateQ_spec_query] at hx
    obtain ⟨u, -, hu⟩ := LawfulMonadAttach.canReturn_bind_imp' hx
    exact (mem_support_bind_iff _ _ _).2 ⟨u, mem_support_query t u, ih u hu⟩

/-- Simulating an `OracleComp` through an implementation that can give every answer to every
query keeps the support. `uniformSampleImpl.support_simulateQ` is the case of uniform sampling. -/
theorem support_simulateQ_of_support_eq_univ
    {n : Type w → Type _} [Monad n] [LawfulMonad n] [MonadAttach n] [ExactMonadAttach n]
    (impl : QueryImpl spec n) (himpl : ∀ t, support (impl t) = Set.univ) (oa : OracleComp spec α) :
    support (simulateQ impl oa) = support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih => simp [himpl, ih]

end OracleComp
