/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.FactoredProjection

/-!
# Checks for two handlers with a common projection

Checks of `VCVio/OracleComp/SimSemantics/StateT/FactoredProjection.lean` with handlers in
`StateT (ℕ × ℕ) ProbComp` and `StateT (ℕ × ℕ) Option`, and the projection `proj (a, b) = (a, 0)`,
which forgets the second component. Each theorem is applied to two different handlers and two
different initial states with the same projection, so its hypotheses hold in a case that is not
trivial. A last check shows that the hypothesis on the projected steps of the second handler
cannot be dropped.
-/

public section

open OracleComp OracleSpec

namespace VCVioTest.FactoredProjection

/-- The projection that forgets the second component. -/
def proj (s : ℕ × ℕ) : ℕ × ℕ := (s.1, 0)

/-! ## Every state

`counter` answers with the first component, increments it and adds `2` to the second component.
`reset` answers like `counter` and sets the second component to `7`. The projected step of
`counter` does not read the second component, and `reset` agrees with `counter` after projection.
The checks stop building if a theorem gains a hypothesis or ties the two initial states. -/

/-- Answer with the first component, increment it, and add `2` to the second component. -/
def counter : QueryImpl (Unit →ₒ ℕ) (StateT (ℕ × ℕ) ProbComp) where
  toFun _ := StateT.mk fun s => pure (s.1, (s.1 + 1, s.2 + 2))

/-- Answer with the first component, increment it, and set the second component to `7`. -/
def reset : QueryImpl (Unit →ₒ ℕ) (StateT (ℕ × ℕ) ProbComp) where
  toFun _ := StateT.mk fun s => pure (s.1, (s.1 + 1, 7))

example {α : Type} (oa : OracleComp (Unit →ₒ ℕ) α) :
    Prod.map id proj <$> (simulateQ reset oa).run (3, 5) =
      Prod.map id proj <$> (simulateQ counter oa).run (3, 9) :=
  map_run_simulateQ_eq_of_query_map_factor reset counter proj proj
    (fun _ _ => by simp [reset, counter, proj, StateT.run_mk])
    (fun _ _ => by simp [counter, proj, StateT.run_mk]) oa rfl

example {α : Type} (oa : OracleComp (Unit →ₒ ℕ) α) :
    (simulateQ reset oa).run' (3, 5) = (simulateQ counter oa).run' (3, 9) :=
  run'_simulateQ_eq_of_query_map_factor reset counter proj proj
    (fun _ _ => by simp [reset, counter, proj, StateT.run_mk])
    (fun _ _ => by simp [counter, proj, StateT.run_mk]) oa rfl

/-! ## Handlers on different state types

`tally` acts like `counter` on the first component alone, so its state is one number. The check
stops building if the two handlers have to share a state type. -/

/-- Answer with the state and increment it. -/
def tally : QueryImpl (Unit →ₒ ℕ) (StateT ℕ ProbComp) where
  toFun _ := StateT.mk fun n => pure (n, n + 1)

example {α : Type} (oa : OracleComp (Unit →ₒ ℕ) α) :
    (simulateQ tally oa).run' 3 = (simulateQ counter oa).run' (3, 9) :=
  run'_simulateQ_eq_of_query_map_factor tally counter (fun n => (n, 0)) proj
    (fun _ _ => by simp [tally, counter, proj, StateT.run_mk])
    (fun _ _ => by simp [counter, proj, StateT.run_mk]) oa rfl

/-! ## A monad other than `OracleComp`

`bounded` and `boundedReset` act like `counter` and `reset` in `Option`, and fail once the first
component reaches `10`. The check stops building if the forms on every state are restricted to
handlers in `OracleComp`. -/

/-- `counter` in `Option`, failing once the first component reaches `10`. -/
def bounded : QueryImpl (Unit →ₒ ℕ) (StateT (ℕ × ℕ) Option) where
  toFun _ := StateT.mk fun s => if s.1 < 10 then some (s.1, (s.1 + 1, s.2 + 2)) else none

/-- `reset` in `Option`, failing once the first component reaches `10`. -/
def boundedReset : QueryImpl (Unit →ₒ ℕ) (StateT (ℕ × ℕ) Option) where
  toFun _ := StateT.mk fun s => if s.1 < 10 then some (s.1, (s.1 + 1, 7)) else none

example {α : Type} (oa : OracleComp (Unit →ₒ ℕ) α) :
    (simulateQ boundedReset oa).run' (3, 5) = (simulateQ bounded oa).run' (3, 9) :=
  run'_simulateQ_eq_of_query_map_factor boundedReset bounded proj proj
    (fun _ _ => by simp [boundedReset, bounded, proj, StateT.run_mk])
    (fun _ _ => by simp [bounded, proj, StateT.run_mk]) oa rfl

/-! ## Under an invariant

`parity` answers with the first component plus the parity of the second, increments the first
component and adds `2` to the second. On states whose second component is even, which `parity`
preserves, it agrees with `counter` after projection. From the odd state `(3, 1)` it answers `4`
and `counter` answers `3`, so the form without an invariant does not apply. `counter` needs no
invariant, and starts from an odd state here. The check stops building if the condition on `parity`
is required on every state, or if both handlers have to satisfy the same invariant. -/

/-- Answer with the first component plus the parity of the second, increment the first component,
and add `2` to the second. -/
def parity : QueryImpl (Unit →ₒ ℕ) (StateT (ℕ × ℕ) ProbComp) where
  toFun _ := StateT.mk fun s => pure (s.1 + s.2 % 2, (s.1 + 1, s.2 + 2))

example {α : Type} (oa : OracleComp (Unit →ₒ ℕ) α) :
    Prod.map id proj <$> (simulateQ parity oa).run (3, 4) =
      Prod.map id proj <$> (simulateQ counter oa).run (3, 9) :=
  map_run_simulateQ_eq_of_query_map_factor_inv parity counter (fun s => s.2 % 2 = 0)
    (fun _ => True) proj proj
    (fun _ s hs z hz => by
      simp only [parity, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      dsimp only
      omega)
    (fun _ _ _ _ _ => trivial)
    (fun _ s hs => by simp [parity, counter, proj, StateT.run_mk, hs])
    (fun _ _ _ => by simp [counter, proj, StateT.run_mk]) oa rfl trivial rfl

/-! ## The hypothesis on the second handler

`reader` answers with the second component, which `proj` forgets, and `zero` answers `0`. The
step of `zero` followed by `proj` is the step of `reader` from the projected state followed by
`proj`, so the hypothesis on the first handler holds. The projected step of `reader` reads the
second component, so the hypothesis on the second handler fails. The two runs of one query from
`(3, 5)` and `(3, 9)`, whose projections are equal, return `0` and `9`. The check fails if
`reader` or `zero` computes another answer. -/

/-- Answer with the second component and increment the first. -/
def reader : QueryImpl (Unit →ₒ ℕ) (StateT (ℕ × ℕ) ProbComp) where
  toFun _ := StateT.mk fun s => pure (s.2, (s.1 + 1, s.2))

/-- Answer `0` and increment the first component. -/
def zero : QueryImpl (Unit →ₒ ℕ) (StateT (ℕ × ℕ) ProbComp) where
  toFun _ := StateT.mk fun s => pure (0, (s.1 + 1, s.2))

example :
    (∀ t s, Prod.map id proj <$> (zero t).run s = Prod.map id proj <$> (reader t).run (proj s)) ∧
      proj (3, 5) = proj (3, 9) ∧
      (simulateQ zero (liftM ((Unit →ₒ ℕ).query ()))).run' (3, 5) ≠
        (simulateQ reader (liftM ((Unit →ₒ ℕ).query ()))).run' (3, 9) := by
  refine ⟨fun _ _ => by simp [zero, reader, proj, StateT.run_mk], rfl, ?_⟩
  simp [zero, reader, StateT.run_mk]

end VCVioTest.FactoredProjection
