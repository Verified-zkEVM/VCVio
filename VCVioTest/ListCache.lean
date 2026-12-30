/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.ListCache
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# Association-list cache regressions

A counter distinguishes fresh draws from cache hits. The adaptive client queries
its first response and then revisits the original key, exposing both cache updates
and the fact that a repeated query performs no additional draw.

A test game keeps a lazy table in its own state: a stateful reduction is closed once with the
table as an association list in the game state and once with the table answered by
`QueryImpl.withCaching`, and whole runs agree after decoding the list. For the uniform sampler, the
run of the reduction followed by the lazy random oracle on its table queries has the distribution
of the game with the association list in its state.
-/

public section

open OracleComp OracleSpec QueryImpl.ListCache

namespace ListCacheTests

@[expose] def fresh : QueryImpl (Nat →ₒ Nat) (StateM Nat) where
  toFun _ := do
    let r ← get
    modify (· + 1)
    return r

-- A duplicate key keeps the first binding, and a hit leaves both states unchanged.
example : ((handler fresh 1).run [(1, 7), (1, 3)]).run 20 =
    ((7, [(1, 7), (1, 3)]), 20) := rfl

example : ((handler fresh 2).run [(1, 7), (1, 3)]).run 20 =
    ((20, [(2, 20), (1, 7), (1, 3)]), 21) := rfl

example : ((handler fresh 2).run []).run 20 = ((20, [(2, 20)]), 21) := rfl

@[expose] def adaptive : OracleComp (Nat →ₒ Nat) (Nat × Nat × Nat) :=
  queryBind 2 fun first =>
    queryBind first fun second =>
      queryBind 2 fun repeated => pure (first, second, repeated)

example : ((simulateQ (handler fresh) adaptive).run []).run 20 =
    (((20, 21, 20), [(20, 21), (2, 20)]), 22) := rfl

example : ((simulateQ (handler fresh) adaptive).run [(2, 7), (2, 3)]).run 20 =
    (((7, 20, 7), [(7, 20), (2, 7), (2, 3)]), 21) := rfl

-- The same adaptive run through the function cache has the decoded joint state.
example :
    Prod.map id decode <$>
      (simulateQ (handler fresh) adaptive).run [(2, 7), (2, 3)] =
    (simulateQ (QueryImpl.withCaching fresh) adaptive).run (decode [(2, 7), (2, 3)]) :=
  adaptive_projection fresh adaptive _

-- Ordinary imports expose the reusable law at a nonzero Lean universe.
example (draw : QueryImpl (ULift.{1} Nat →ₒ ULift.{1} Nat) Id)
    (program : OracleComp (ULift.{1} Nat →ₒ ULift.{1} Nat) (ULift.{1} Bool))
    (cache : List (ULift.{1} Nat × ULift.{1} Nat)) :
    Prod.map id decode <$> (simulateQ (handler draw) program).run cache =
      (simulateQ draw.withCaching program).run (decode cache) :=
  adaptive_projection draw program cache

/-! ### A game with its lazy table in its own state

A reduction keeps a game state `S` and asks a table oracle `D →ₒ R`. `closeList so reduction`
answers the table queries with `handler so` and keeps the association list beside `S`, and
`closeWithCaching so reduction` answers them with `so.withCaching` and keeps an
`OracleSpec.QueryCache`. Whole runs of an adversary agree after decoding the list, for every
handler `so` in a lawful monad and for the uniform sampler in particular, where the second closure
uses the lazy random oracle. The theorems fail if `QueryImpl.ListCache.adaptive_projection` gains a
hypothesis that a program built from a stateful reduction does not meet, or if
`OracleComp.map_run_simulateQ_eq_of_query_map_eq` no longer lifts the step to whole runs. -/

section Game

variable {I S D R : Type} [DecidableEq D] {spec : OracleSpec I} {m : Type → Type} [Monad m]

/-- Close a stateful reduction with the association-list table kept in the game state. -/
private def closeList (so : QueryImpl (D →ₒ R) m)
    (reduction : QueryImpl spec (StateT S (OracleComp (D →ₒ R)))) :
    QueryImpl spec (StateT (S × List (D × R)) m) where
  toFun q state := do
    let out ← (simulateQ (handler so) ((reduction q).run state.1)).run state.2
    pure (out.1.1, out.1.2, out.2)

/-- Close a stateful reduction with the table answered by `so.withCaching`. -/
private def closeWithCaching (so : QueryImpl (D →ₒ R) m)
    (reduction : QueryImpl spec (StateT S (OracleComp (D →ₒ R)))) :
    QueryImpl spec (StateT (S × (D →ₒ R).QueryCache) m) where
  toFun q state := do
    let out ← (simulateQ so.withCaching ((reduction q).run state.1)).run state.2
    pure (out.1.1, out.1.2, out.2)

private theorem closeList_projection [LawfulMonad m] (so : QueryImpl (D →ₒ R) m)
    (reduction : QueryImpl spec (StateT S (OracleComp (D →ₒ R)))) (q : spec.Domain)
    (state : S × List (D × R)) :
    Prod.map id (Prod.map id decode) <$> (closeList so reduction q).run state =
      (closeWithCaching so reduction q).run (Prod.map id decode state) := by
  have h := congrArg (fun action => (fun out => (out.1.1, out.1.2, out.2)) <$> action)
    (adaptive_projection so ((reduction q).run state.1) state.2)
  simpa only [closeList, closeWithCaching, StateT.run, bind_pure_comp, Functor.map_map, Prod.map,
    id_eq] using h

private theorem simulateQ_closeList_projection [LawfulMonad m] (so : QueryImpl (D →ₒ R) m)
    (reduction : QueryImpl spec (StateT S (OracleComp (D →ₒ R)))) {A : Type}
    (adversary : OracleComp spec A) (state : S × List (D × R)) :
    Prod.map id (Prod.map id decode) <$> (simulateQ (closeList so reduction) adversary).run state =
      (simulateQ (closeWithCaching so reduction) adversary).run (Prod.map id decode state) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ _ (closeList_projection so reduction) adversary state

/-- `closeWithCaching` with the cache first in the state, the order of the pair of states in
`OracleComp.simulateQ_run_simulateQ_run_evalDistEq`. -/
private def closeCacheFirst (so : QueryImpl (D →ₒ R) m)
    (reduction : QueryImpl spec (StateT S (OracleComp (D →ₒ R)))) :
    QueryImpl spec (StateT ((D →ₒ R).QueryCache × S) m) where
  toFun q state := do
    let out ← (simulateQ so.withCaching ((reduction q).run state.2)).run state.1
    pure (out.1.1, out.2, out.1.2)

-- The layered form at the uniform instance: the run of the reduction, then the lazy random oracle
-- `(D →ₒ R).randomOracle` on its table queries, has the distribution of the game with the
-- association list in its state. It fails if `OracleComp.simulateQ_run_simulateQ_run_evalDistEq`
-- gains a hypothesis that a reduction into `OracleComp (D →ₒ R)` does not meet.
example [SampleableType R] (reduction : QueryImpl spec (StateT S (OracleComp (D →ₒ R))))
    {A : Type} (adversary : OracleComp spec A) (s : S) :
    (simulateQ (D →ₒ R).randomOracle ((simulateQ reduction adversary).run s)).run ∅ =ᵈ
      (fun z => ((z.1, z.2.1), decode z.2.2)) <$>
        (simulateQ (closeList uniformSampleImpl reduction) adversary).run (s, []) := by
  have hclose : Prod.map id (Prod.map id decode) <$>
      (simulateQ (closeList uniformSampleImpl reduction) adversary).run (s, []) =
        (simulateQ (closeWithCaching uniformSampleImpl reduction) adversary).run (s, ∅) := by
    simpa using simulateQ_closeList_projection uniformSampleImpl reduction adversary (s, [])
  have hswap : Prod.map id Prod.swap <$>
      (simulateQ (closeWithCaching uniformSampleImpl reduction) adversary).run (s, ∅) =
        (simulateQ (closeCacheFirst uniformSampleImpl reduction) adversary).run (∅, s) :=
    map_run_simulateQ_eq_of_query_map_eq _ _ Prod.swap
      (fun _ _ => by simp [closeWithCaching, closeCacheFirst, StateT.run]) adversary (s, ∅)
  refine (simulateQ_run_simulateQ_run_evalDistEq (D →ₒ R).randomOracle reduction
    (closeCacheFirst uniformSampleImpl reduction) (fun _ _ _ => ?_) adversary s ∅).trans ?_
  · simp only [closeCacheFirst, StateT.run, map_bind, map_pure, Prod.mk.eta, bind_pure]
    exact EvalDistEq.rfl
  · rw [← hswap, ← hclose]
    simp only [Functor.map_map]
    exact EvalDistEq.rfl

end Game

end ListCacheTests
