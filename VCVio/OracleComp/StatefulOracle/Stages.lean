/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.StatefulOracle.Basic
public import VCVio.OracleComp.Coercions.SubSpec.Routing
public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-! # Running and routing games with shared oracle state

An experiment runs its program against `oracle.withImports.impl`, a `QueryImpl.Stateful`
handler, so the `simulateQ` and `QueryImpl.Stateful` laws apply to it directly; for example
`QueryImpl.Stateful.runState_bind` splits a stage. This file states the laws that need the bundle:
its initial state, its product and routing constructors, and the experiment built from them.

The experiment of `cached spec` is the random-oracle-model run of `spec.romImpl` from the empty
cache (`experiment_cached`). With finitely many keys it has the law of a run against a uniformly
drawn complete table (`evalDist_experiment_cached`).
-/

public section

universe v

namespace StatefulOracle

open OracleComp OracleSpec

section general

variable {ι κ δ : Type*} {I : OracleSpec.{_, v} ι} {spec : OracleSpec.{_, v} δ}
  {other : OracleSpec.{_, v} κ} {α β : Type v}

/-- Draw the oracle's initial state and return both the stage result and its final state. -/
@[expose] def experimentWithState (oracle : StatefulOracle I spec)
    (program : OracleComp (I + spec) α) : OracleComp I (α × oracle.State) :=
  oracle.init >>= fun state => oracle.withImports.impl.runState state program

/-- The experiment is the output of the experiment that also returns the final state. -/
theorem experiment_eq_map_experimentWithState (oracle : StatefulOracle I spec)
    (program : OracleComp (I + spec) α) :
    oracle.experiment program = Prod.fst <$> oracle.experimentWithState program := by
  simp only [experiment, runGame, experimentWithState, QueryImpl.Stateful.runState,
    StateT.run'_eq, _root_.map_bind]

/-- A sequential experiment runs the continuation from the result and state of the first stage. -/
theorem experiment_bind (oracle : StatefulOracle I spec) (program : OracleComp (I + spec) α)
    (next : α → OracleComp (I + spec) β) :
    oracle.experiment (program >>= next) = oracle.experimentWithState program >>= fun z =>
      oracle.withImports.impl.run z.2 (next z.1) := by
  simp only [experiment, runGame, experimentWithState, QueryImpl.Stateful.runState,
    QueryImpl.Stateful.run, simulateQ_bind, StateT.run'_eq, StateT.run_bind, _root_.map_bind,
    bind_assoc]

/-- An experiment runs a program in the right summand against the exposed handler. -/
theorem experiment_liftComp (oracle : StatefulOracle I spec) (program : OracleComp spec α) :
    oracle.experiment (program.liftRight I) = oracle.runGame (simulateQ oracle.impl program) :=
  congrArg oracle.runGame (QueryImpl.simulateQ_add_liftComp_right _ oracle.impl program)

/-- Running a mapped program in the experiment maps the experiment's result. -/
theorem experiment_map (oracle : StatefulOracle I spec) (f : α → β)
    (program : OracleComp (I + spec) α) :
    oracle.experiment (f <$> program) = f <$> oracle.experiment program := by
  simp only [experiment, runGame, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map,
    _root_.map_bind]

/-- The experiment's possible results are possible results of the program. -/
theorem support_experiment_subset (oracle : StatefulOracle I spec)
    (program : OracleComp (I + spec) α) :
    support (oracle.experiment program) ⊆ support program := by
  intro x hx
  simp only [experiment, runGame, mem_support_bind_iff] at hx
  obtain ⟨state, -, hx⟩ := hx
  exact support_simulateQ_run'_subset _ program state hx

/-- Routing queries before passing the imports through is passing the imports of the routed
oracle through. -/
theorem withImports_route_impl (oracle : StatefulOracle I spec)
    (routing : QueryImpl other (OracleComp spec)) :
    (oracle.route routing).withImports.impl =
      oracle.withImports.impl ∘ₛ routing.routeWithImports :=
  (QueryImpl.passthrough_add_compose_routeWithImports (I := I) oracle.impl routing).symm

/-- Routing queries preserves the result and final state of the initialized experiment. -/
theorem experimentWithState_simulateQ (oracle : StatefulOracle I spec)
    (routing : QueryImpl other (OracleComp spec)) (program : OracleComp (I + other) α) :
    oracle.experimentWithState (simulateQ (routing.routeWithImports (I := I)) program) =
      (oracle.route routing).experimentWithState program := by
  refine bind_congr fun state => congrArg (StateT.run · state) ?_
  exact (QueryImpl.simulateQ_compose _ _ program).symm.trans
    (congrArg (simulateQ · program) (withImports_route_impl oracle routing).symm)

/-- A product with a stateless handler runs a lifted program in the first factor's state alone. -/
theorem experiment_prod_ofStateless (side : StatefulOracle I spec)
    (answers : QueryImpl other (OracleComp I)) (program : OracleComp (spec + other) α) :
    (side.prod (.ofStateless answers)).experiment (program.liftRight I) =
      side.runGame (simulateQ (side.impl.addLift answers) program) := by
  rw [experiment_liftComp]
  simp only [runGame, prod, ofStateless, ofHandler, bind_assoc, pure_bind]
  refine bind_congr fun state => ?_
  exact (congrArg (Prod.fst <$> ·) (QueryImpl.run_simulateQ_parallelStateT_liftTarget side.impl
    answers program state PUnit.unit)).trans (Functor.map_map _ _ _)

/-- A stage that only queries the left factor runs it alone and keeps the right state. -/
theorem run_simulateQ_prod_liftLeft (left : StatefulOracle I spec)
    (right : StatefulOracle I other) (program : OracleComp spec α)
    (state : left.State × right.State) :
    (simulateQ (left.prod right).withImports.impl ((program.liftLeft other).liftRight I)).run
        state =
      (fun z => (z.1, z.2, state.2)) <$> (simulateQ left.impl program).run state.1 := by
  have lift := QueryImpl.simulateQ_add_liftComp_right
    ((QueryImpl.id' I).liftTarget (StateT (left.State × right.State) (OracleComp I)))
    (left.impl.parallelStateT right.impl) (program.liftLeft other)
  exact (congrArg (StateT.run · state) lift).trans
    (QueryImpl.run_simulateQ_parallelStateT_liftLeft left.impl right.impl program state.1 state.2)

/-- Regrouping the import, side and keyed slots commutes with combining their handlers. -/
theorem simulateQ_withImports_prod_reassocRight (side : StatefulOracle I spec)
    (answers : QueryImpl other (OracleComp I)) (program : OracleComp ((I + spec) + other) α) :
    simulateQ (side.prod (.ofStateless answers)).withImports.impl program.reassocRight =
      simulateQ (side.withImports.prod (.ofStateless answers)).withImports.impl
        (program.liftRight I) := by
  refine (QueryImpl.simulateQ_simulateQ_eq_of_apply
    (impl := (side.withImports.prod (.ofStateless answers)).impl) ?_ program).trans
    (QueryImpl.simulateQ_add_liftComp_right ((QueryImpl.id' I).liftTarget _) _ program).symm
  rintro ((q | q) | q)
  · apply StateT.ext
    rintro ⟨s, u⟩
    simp [QueryImpl.reassocRight_apply, QueryImpl.parallelStateT_apply, Functor.map_map]
  all_goals simp [QueryImpl.reassocRight_apply, QueryImpl.parallelStateT_apply]

/-- Regrouping the import, side and right slots lets the right oracle run beside the side
oracle with its imports passed through. -/
theorem simulateQ_withImports_prod_reassocLeft (side : StatefulOracle I spec)
    (right : StatefulOracle I other) (program : OracleComp (I + (spec + other)) α) :
    simulateQ (side.withImports.impl.parallelStateT right.impl) program.reassocLeft =
      simulateQ (side.prod right).withImports.impl program := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply ?_ program
  rintro (q | q | q)
  · apply StateT.ext
    rintro ⟨s, t⟩
    simp [QueryImpl.reassocLeft_apply, QueryImpl.parallelStateT_apply, Functor.map_map]
  all_goals simp [QueryImpl.reassocLeft_apply, QueryImpl.parallelStateT_apply]

/-- Experiments agree when a program regroups the import, side and keyed slots. -/
theorem experiment_reassocRight (side : StatefulOracle I spec)
    (answers : QueryImpl other (OracleComp I)) (program : OracleComp ((I + spec) + other) α) :
    (side.prod (.ofStateless answers)).experiment program.reassocRight =
      (side.withImports.prod (.ofStateless answers)).experiment (program.liftRight I) := by
  rw [experiment, simulateQ_withImports_prod_reassocRight]
  rfl

/-- If both oracle handlers are stateless, an experiment interprets all three slots directly
after sampling the initial state. -/
theorem experiment_stateless_withImports {σ : Type v} (init : OracleComp I σ)
    (g : QueryImpl spec (OracleComp I)) (ch : QueryImpl other (OracleComp I))
    (program : OracleComp (I + (spec + other)) α) :
    ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless ch)).experiment program =
      (init >>= fun _ => simulateQ (QueryImpl.id' I + (g + ch)) program) := by
  have handler : ((StatefulOracle.mk σ init (g.liftTarget _)).prod
      (.ofStateless ch)).withImports.impl =
      (QueryImpl.id' I + (g + ch)).liftTarget (StateT (σ × PUnit) (OracleComp I)) := by
    ext ((q | q | q)) : 1 <;> apply StateT.ext <;> rintro ⟨s, ⟨⟩⟩ <;>
      simp [QueryImpl.parallelStateT_apply, QueryImpl.Stateful.ofStateless]
  rw [experiment, handler, simulateQ_liftTarget]
  simp [runGame]

/-- Two stateless handlers interpret a lifted sum program directly. -/
theorem experiment_prod_ofStateless_ofStateless (left : QueryImpl spec (OracleComp I))
    (right : QueryImpl other (OracleComp I)) (program : OracleComp (spec + other) α) :
    ((ofStateless left).prod (.ofStateless right)).experiment (program.liftRight I) =
      simulateQ (left + right) program := by
  have handler : (QueryImpl.Stateful.ofStateless left).addLift right =
      (left + right).liftTarget (StateT PUnit (OracleComp I)) := by
    ext (q | q) : 1 <;> rfl
  rw [experiment_prod_ofStateless, handler, simulateQ_liftTarget]
  simp [runGame]

end general

section probability

variable {ι κ δ : Type*} {I : OracleSpec.{_, 0} ι} {spec : OracleSpec.{_, 0} δ} {α : Type}

/-- A pointwise sum bound on reachable continuations bounds the whole experiment. -/
theorem prEvent_experiment_bind_le_add [I.AnswerMeasure] (oracle : StatefulOracle I spec)
    (p : OracleComp (I + spec) α) (f g k : α → OracleComp (I + spec) Prop)
    (h : ∀ x st, (x, st) ∈ support (oracle.experimentWithState p) →
      Pr{let b ← oracle.withImports.impl.run st (f x)}[b] ≤
        Pr{let b ← oracle.withImports.impl.run st (g x)}[b] +
        Pr{let b ← oracle.withImports.impl.run st (k x)}[b]) :
    Pr{let b ← oracle.experiment (p >>= f)}[b] ≤
      Pr{let b ← oracle.experiment (p >>= g)}[b] +
        Pr{let b ← oracle.experiment (p >>= k)}[b] := by
  simp only [experiment_bind]
  simpa only [LawfulFunctor.id_map] using prEvent_bind_le_add_of_forall_le_of_support
    (oracle.experimentWithState p) _ _ _ id id id fun z hz => by
      simpa only [LawfulFunctor.id_map] using h z.1 z.2 hz

/-- Games with equal output laws from every state give equal laws after the initial draw. -/
theorem runGame_evalDistEq [I.AnswerMeasure] (oracle : StatefulOracle I spec)
    {game₁ game₂ : StateT oracle.State (OracleComp I) α}
    (h : ∀ state, game₁.run' state =ᵈ game₂.run' state) :
    oracle.runGame game₁ =ᵈ oracle.runGame game₂ :=
  EvalDistEq.bind_right oracle.init h

end probability

section randomOracle

variable {δ α : Type} {spec : OracleSpec.{0, 0} δ} [DecidableEq δ]
  [∀ t, SampleableType (spec.Range t)]

/-- The experiment of the lazy random oracle is the random-oracle-model run from the empty
cache. -/
theorem experiment_cached (program : OracleComp (unifSpec + spec) α) :
    (cached spec).experiment program = (simulateQ spec.romImpl program).run' ∅ := by
  simp only [experiment, runGame, cached, ofHandler, pure_bind]
  rfl

/-- **Lazy sampling is eager sampling.** With finitely many keys, the experiment of the lazy
random oracle has the law of a run against a uniformly drawn complete table. Private coins are
drawn as they come in both runs. -/
theorem evalDist_experiment_cached [Finite δ] [SampleableType ((t : δ) → spec.Range t)]
    [MeasurableSpace α] (program : OracleComp (unifSpec + spec) α) :
    𝒟[(cached spec).experiment program] =
      𝒟[$ᵗ ((t : δ) → spec.Range t) >>= fun g =>
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g)) program] := by
  rw [experiment_cached, evalDist_simulateQ_romImpl_run'_eq_completeTable]
  simp only [completeTable_empty]

end randomOracle

end StatefulOracle
