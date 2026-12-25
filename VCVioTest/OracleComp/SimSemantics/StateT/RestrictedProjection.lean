/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.RestrictedProjection

/-!
# Checks for the restricted state projection

Checks of `OracleComp.AllQueriesSatisfy.evalDist_map_run` in
`VCVio/OracleComp/SimSemantics/StateT/RestrictedProjection.lean` with handlers in monads other
than `ProbComp`. No declaration of the libraries uses the theorem.
-/

public section

open OracleComp OracleSpec

namespace VCVioTest.RestrictedProjection

/-! ## Handlers that can fail

The handlers take values in `OptionT ProbComp`, whose computations can fail. `source` keeps a
counter and the number of answered queries, and answers the query `true` with the counter. It fails
at the query `false`, and from a state with more answered queries than the counter shows. `target`
keeps only the counter and never fails. The projection forgets the number of answered queries. The
two handlers agree only at the query `true` and only on the states of the invariant, and a
computation that asks only `true` has the same run under both from such a state. The check stops
building if the theorem is restricted to `ProbComp`, or if either condition is no longer available
when the two steps are compared. -/

/-- A counter with a count of answered queries. It fails at the query `false`, and when the count
of answered queries exceeds the counter. -/
def source : QueryImpl (Bool →ₒ ℕ) (StateT (ℕ × ℕ) (OptionT ProbComp)) where
  toFun t := StateT.mk fun s =>
    if t ∧ s.2 ≤ s.1 then pure (s.1, (s.1 + 1, s.2 + 1)) else failure

/-- A counter that answers every query with its value. -/
def target : QueryImpl (Bool →ₒ ℕ) (StateT ℕ (OptionT ProbComp)) where
  toFun _ := StateT.mk fun n => pure (n, n + 1)

example {α : Type} (p : OracleComp (Bool →ₒ ℕ) α) (queries : AllQueriesSatisfy p (· = true))
    {n k : ℕ} (h : k ≤ n) :
    Prod.map id Prod.fst <$> (simulateQ source p).run (n, k) =ᵈ (simulateQ target p).run n :=
  queries.evalDist_map_run source target Prod.fst (fun s => s.2 ≤ s.1)
    (fun t allowed s hs z hz => by
      subst allowed
      simp only [source, StateT.run_mk, hs, and_self, if_true, support_pure,
        Set.mem_singleton_iff] at hz
      simpa [hz] using hs)
    (fun t allowed s hs => by subst allowed; simp [source, target, StateT.run_mk, hs]) (n, k) h

/-! ## Oracle computations with answer measures

The theorem with handlers in `OracleComp spec'`, whose queries have answer measures
(`OracleSpec.AnswerMeasure spec'`). This is the generality that the docstring states. The check
stops building if the instances that the theorem needs are not found for `OracleComp spec'`
through an ordinary import. -/

example {ι ι' σ τ α : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [OracleSpec.AnswerMeasure spec'] {P : ι → Prop} {p : OracleComp spec α}
    (queries : AllQueriesSatisfy p P) (source : QueryImpl spec (StateT σ (OracleComp spec')))
    (target : QueryImpl spec (StateT τ (OracleComp spec'))) (proj : σ → τ) (I : σ → Prop)
    (preserves : ∀ t, P t → ∀ s, I s → ∀ z ∈ support ((source t).run s), I z.2)
    (same : ∀ t, P t → ∀ s, I s →
      (Prod.map id proj <$> (source t).run s) =ᵈ (target t).run (proj s))
    (s : σ) (initial : I s) :
    (Prod.map id proj <$> (simulateQ source p).run s) =ᵈ (simulateQ target p).run (proj s) :=
  queries.evalDist_map_run source target proj I preserves same s initial

end VCVioTest.RestrictedProjection
