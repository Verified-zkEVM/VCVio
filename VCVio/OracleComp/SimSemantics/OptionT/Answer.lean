/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.OracleComp.SimSemantics.OptionT.Basic
public import VCVio.OracleComp.SimSemantics.StateT.Compensated

/-!
# Optional answers and stopped callers

`OracleComp.OptionalAnswer.Spec spec` has the queries of `spec`, and each answer is either `none`,
a refusal, or an answer of `spec`. `OracleComp.OptionalAnswer.program p` asks the queries of `p`
with optional answers, and returns `none` at the first refusal without asking any later query.

A handler `impl : QueryImpl spec (OptionT m)` may refuse a query. Unwrapped as
`fun t => (impl t).run`, it is an ordinary handler of `Spec spec` into `m`, and running
`program p` with it is `(simulateQ impl p).run`. Because the refusal is part of the answer, lemmas
about ordinary stateful runs apply to a run that stops. For `m = StateT σ ProbComp`, the run
`((simulateQ impl p).run).run s` returns the final state also when it stops: it is the state
reached by the refused query.

## Main definitions

* `OracleComp.OptionalAnswer.Spec spec`: the queries of `spec` with `Option` answers.
* `OracleComp.OptionalAnswer.program p`: the run of `p` that stops at the first refusal.

## Main statements

* `OracleComp.OptionalAnswer.simulate_program`: running `program p` with the unwrapped handler is
  the `OptionT` run of `p` with `impl`.
* `OracleComp.OptionalAnswer.run_compensated`: a per-query bound on the expected change of a value
  and a reserve holds for the whole run, refusals included.
-/

public section

namespace OracleComp.OptionalAnswer

open OracleSpec
open scoped ENNReal

variable {ι α : Type} {spec : OracleSpec ι}

/-- The queries of `spec`, each answered by `none` (a refusal) or by an answer of `spec`. -/
abbrev Spec (spec : OracleSpec ι) : OracleSpec ι := fun t => Option (spec.Range t)

/-- The program over `Spec spec` that asks the queries of `p`. It returns `none` at the first
refusal, without asking any later query, and otherwise returns `some` of the output of `p`. It is
the `OptionT` run of `p` with the handler that forwards each query to `Spec spec`. -/
@[expose] def program (p : OracleComp spec α) : OracleComp (Spec spec) (Option α) :=
  (simulateQ (spec := spec) (r := OptionT (OracleComp (Spec spec)))
    ⟨fun t => OptionT.mk (liftM ((Spec spec).query t))⟩ p).run

/-- A caller that returns at once is not stopped. -/
@[simp] theorem program_pure (a : α) :
    program (pure a : OracleComp spec α) = pure (some a) := by
  simp [program]

/-- A query followed by a continuation asks once, and continues on the reply unless it is a
refusal. -/
theorem program_query_bind (t : spec.Domain) (next : spec.Range t → OracleComp spec α) :
    program (liftM (spec.query t) >>= next) =
      liftM ((Spec spec).query t) >>= fun reply =>
        match reply with
        | none => pure none
        | some u => program (next u) := by
  simp only [program, simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM,
    OptionT.run_mk]
  refine bind_congr fun reply => ?_
  cases reply <;> rfl

/-- Running `program p` with the handler `fun t => (impl t).run`, which returns the optional
answer of `impl`, is the `OptionT` run of `p` with `impl`. -/
theorem simulate_program {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec (OptionT m)) (p : OracleComp spec α) :
    simulateQ (spec := Spec spec) ⟨fun t => (impl t).run⟩ (program p) = (simulateQ impl p).run := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [program]
  | query_bind t next ih =>
    simp only [program] at ih ⊢
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM, OptionT.run_mk]
    apply bind_congr
    rintro (_ | a)
    · simp
    · exact ih a

/-- Let `impl` answer queries in `OptionT (StateT σ ProbComp)`, and let its unwrapped handler
preserve the invariant `I`, on which `reserve` is finite. If from each state satisfying `I` one
query increases the expected `value` by at most the expected increase of `reserve`, then so does
the run of the whole caller from `s`. A run that stops at a refusal ends in the state reached by
the refused query. The proof is `QueryImpl.run_compensated` applied to `program caller`. -/
theorem run_compensated {σ : Type} (impl : QueryImpl spec (OptionT (StateT σ ProbComp)))
    (I : σ → Prop)
    (preserves : (show QueryImpl (Spec spec) (StateT σ ProbComp) from ⟨fun t =>
      (impl t).run⟩).PreservesInv I)
    (value reserve : σ → ℝ≥0∞) (finite : ∀ s, I s → reserve s ≠ ⊤)
    (step : ∀ t s, I s →
      (∑' z, Pr{let u ← ((impl t).run).run s}[u = z] * value z.2) + reserve s ≤
        value s + ∑' z, Pr{let u ← ((impl t).run).run s}[u = z] * reserve z.2)
    (caller : OracleComp spec α) (s : σ) (initial : I s) :
    let run := ((simulateQ impl caller).run).run s
    (∑' z, Pr{let u ← run}[u = z] * value z.2) + reserve s ≤
      value s + ∑' z, Pr{let u ← run}[u = z] * reserve z.2 := by
  rw [← simulate_program]
  exact QueryImpl.run_compensated _ I preserves value reserve finite step _ s initial

end OracleComp.OptionalAnswer
