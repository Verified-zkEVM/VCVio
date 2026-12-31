/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Commute

/-!
# Cached handlers that are not uniform: a swap and a stateful counterexample

`skewed` answers the key `true` with `0` and the key `false` with a uniform draw from `Fin 3`, so
its answers are not uniform and their law depends on the key. No library caller uses the general
theorems of `RandomOracle/Commute.lean` at such a handler. The first test is the only check that the
two-query swap elaborates there through an ordinary import. It fails if the statement gains a
hypothesis that `skewed` does not satisfy, such as uniformity or one sampler for every key.

The second group is the boundary case: for a handler that answers from a counter in its own state,
two queries to the cached handler return different answers in the two orders.
-/

public section

open OracleComp OracleSpec

namespace RandomOracleCommuteTests

/-- A handler for the keys `Bool` whose law depends on the key: `true` gets `0`, `false` gets a
uniform element of `Fin 3`. -/
def skewed : QueryImpl (Bool →ₒ Fin 3) ProbComp where
  toFun b := if b then pure 0 else $[0..2]

-- Two queries to `skewed.withCaching` at different keys commute.
example (cache : (Bool →ₒ Fin 3).QueryCache)
    (f : Fin 3 → Fin 3 → (Bool →ₒ Fin 3).QueryCache → ProbComp Bool) :
    𝒟[(skewed.withCaching true).run cache >>= fun z ↦
        (skewed.withCaching false).run z.2 >>= fun y ↦ f z.1 y.1 y.2] =
      𝒟[(skewed.withCaching false).run cache >>= fun y ↦
        (skewed.withCaching true).run y.2 >>= fun z ↦ f z.1 y.1 z.2] :=
  QueryImpl.evalDist_withCaching_run_bind_run_swap skewed true false cache f

/-! ### Order matters for a stateful handler

`counter` answers from a counter, so two fresh queries return different answers in the two orders.
The swap theorems of `RandomOracle/Commute.lean` therefore ask for a handler into `OracleComp spec`
under answer measures. These values fail if `withCaching` answers a miss without calling `counter`.
-/

/-- A handler that answers every query with its counter and then increments the counter. -/
private def counter : QueryImpl (Nat →ₒ Nat) (StateM Nat) where
  toFun _ := do
    let r ← get
    modify (· + 1)
    return r

example : (((do
      let a ← QueryImpl.withCaching counter 1
      let b ← QueryImpl.withCaching counter 2
      pure (a, b)) : StateT (Nat →ₒ Nat).QueryCache (StateM Nat) (Nat × Nat)).run' ∅).run' 0 =
    (0, 1) := rfl

example : (((do
      let b ← QueryImpl.withCaching counter 2
      let a ← QueryImpl.withCaching counter 1
      pure (a, b)) : StateT (Nat →ₒ Nat).QueryCache (StateM Nat) (Nat × Nat)).run' ∅).run' 0 =
    (1, 0) := rfl

end RandomOracleCommuteTests
