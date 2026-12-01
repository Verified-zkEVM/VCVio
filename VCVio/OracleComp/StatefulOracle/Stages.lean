/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.StatefulOracle.Basic
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import VCVio.EvalDist.ProbabilityBounds

/-! # Running and routing games with shared oracle state -/

public section

namespace QueryImpl

open OracleSpec OracleComp

variable {ι κ ν : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}

/-- Reassociate three oracle slots while preserving each query and its response type. -/
@[expose] def reassocRight : QueryImpl ((a + b) + c) (OracleComp (a + (b + c))) where
  toFun
  | .inl (.inl q) => liftM ((a + (b + c)).query (.inl q))
  | .inl (.inr q) => liftM ((a + (b + c)).query (.inr (.inl q)))
  | .inr q => liftM ((a + (b + c)).query (.inr (.inr q)))

/-- Reassociating the handlers with the slots preserves the interpreted computation. -/
theorem simulateQ_reassocRight {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (ha : QueryImpl a m) (hb : QueryImpl b m) (hc : QueryImpl c m)
    (program : OracleComp ((a + b) + c) α) :
    simulateQ (ha + (hb + hc)) (simulateQ reassocRight program) =
      simulateQ ((ha + hb) + hc) program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro ((q | q) | q)
  · exact simulateQ_spec_query (ha + (hb + hc)) (.inl q)
  · exact simulateQ_spec_query (ha + (hb + hc)) (.inr (.inl q))
  · exact simulateQ_spec_query (ha + (hb + hc)) (.inr (.inr q))

variable {I : OracleSpec ν}

/-- Apply a routing to the right summand while forwarding import queries. -/
@[expose] def routeWithImports (routing : QueryImpl a (OracleComp b)) :
    QueryImpl (I + a) (OracleComp (I + b)) :=
  QueryImpl.ofLift I (OracleComp (I + b)) +
    routing.liftTarget (OracleComp (I + b))

end QueryImpl

namespace StatefulOracle

open OracleComp OracleSpec

variable {ι κ ν α β : Type} {I : OracleSpec ν} {spec : OracleSpec ι} {other : OracleSpec κ}

/-- Routing side queries before running a stage gives the same result and state as the routed
oracle. The import queries pass through both stages. -/
theorem runStage_simulateQ {other : OracleSpec κ} (oracle : StatefulOracle I spec)
    (routing : QueryImpl other (OracleComp spec)) (program : OracleComp (I + other) α) :
    oracle.runStage (simulateQ (routing.routeWithImports (I := I)) program) =
      (oracle.route routing).runStage program := by
  change simulateQ _ (simulateQ (routing.routeWithImports (I := I)) program) = simulateQ _ program
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q)
  · exact simulateQ_spec_query
      ((QueryImpl.id' I).liftTarget (StateT oracle.State (OracleComp I)) + oracle.impl) (.inl q)
  · exact oracle.runStage_liftComp (routing q)

/-- Run a single stage from a freshly initialized oracle state. -/
@[expose] def experiment {ι α : Type} {spec : OracleSpec ι} (oracle : StatefulOracle I spec)
    (program : OracleComp (I + spec) α) : OracleComp I α :=
  oracle.runGame (oracle.runStage program)

/-- A freshly initialized experiment without private draws runs the original public program. -/
@[simp] theorem experiment_liftComp {ι α : Type} {spec : OracleSpec ι}
    (oracle : StatefulOracle I spec) (program : OracleComp spec α) :
    experiment oracle (liftComp program (I + spec)) =
      oracle.runGame (simulateQ oracle.impl program) := by
  rw [experiment, runStage_liftComp]

/-- Running a mapped program in the experiment maps the experiment's result. -/
theorem experiment_map {ι α β : Type} {spec : OracleSpec ι} (oracle : StatefulOracle I spec)
    (f : α → β) (program : OracleComp (I + spec) α) :
    experiment oracle (f <$> program) = f <$> experiment oracle program := by
  simp only [experiment, runGame, runStage, simulateQ_map,
    StateT.run'_eq, StateT.run_map, Functor.map_map, _root_.map_bind]

/-- The experiment's possible results are possible results of the program. -/
theorem support_experiment_subset {ι α : Type} {spec : OracleSpec ι}
    (oracle : StatefulOracle I spec)
    (program : OracleComp (I + spec) α) :
    support (experiment oracle program) ⊆ support program := by
  intro x hx
  simp only [experiment, runGame, mem_support_bind_iff] at hx
  obtain ⟨state, -, hx⟩ := hx
  exact support_simulateQ_run'_subset _ program state hx

/-- A product with a stateless handler can discard its unit state at every query. -/
theorem experiment_prod_ofStateless {ι κ α : Type} {spec : OracleSpec ι} {other : OracleSpec κ}
    (side : StatefulOracle I spec) (answers : QueryImpl other (OracleComp I))
    (program : OracleComp (spec + other) α) :
    experiment (side.prod (.ofStateless answers)) (liftComp program _) =
      side.init >>= fun state =>
        (simulateQ (QueryImpl.addLift side.impl answers :
          QueryImpl _ (StateT side.State (OracleComp I)))
          program).run' state := by
  unfold experiment runStage
  rw [QueryImpl.simulateQ_add_liftComp_right]
  simp only [runGame, prod,
    ofStateless, bind_assoc]
  apply bind_congr
  intro state
  simp only [LawfulMonad.pure_bind]
  apply run'_simulateQ_eq_of_query_map_eq _ _ Prod.fst _ program (state, PUnit.unit)
  rintro (q | q) ⟨s, u⟩
  · simp only [OracleSpec.add_apply_inl, QueryImpl.parallelStateT_apply, StateT.run_mk,
      Functor.map_map, QueryImpl.addLift_def, QueryImpl.liftTarget_self, QueryImpl.add_apply_inl]
    exact LawfulFunctor.id_map _
  · simp [QueryImpl.parallelStateT, QueryImpl.addLift_def, QueryImpl.liftTarget, Functor.map_map]

/-- Draw the oracle's initial state and return both the stage result and its final state. -/
@[expose] def experimentWithState (oracle : StatefulOracle I spec)
    (program : OracleComp (I + spec) α) :
    OracleComp I (α × oracle.State) :=
  oracle.init >>= (oracle.runStage program).run

/-- Run a stage from a specified oracle state and return its result. -/
@[expose] def experimentResume (oracle : StatefulOracle I spec) (state : oracle.State)
    (program : OracleComp (I + spec) α) : OracleComp I α :=
  (oracle.runStage program).run' state

/-- Routing queries preserves the result and final state of the initialized experiment. -/
theorem experimentWithState_simulateQ (oracle : StatefulOracle I spec)
    (routing : QueryImpl other (OracleComp spec)) (program : OracleComp (I + other) α) :
    experimentWithState oracle (simulateQ (routing.routeWithImports (I := I)) program) =
      experimentWithState (oracle.route routing) program := by
  simp only [experimentWithState, runStage_simulateQ]
  rfl

/-- Resuming a routed program gives the same result as starting its routed oracle at that state. -/
theorem experimentResume_simulateQ (oracle : StatefulOracle I spec)
    (routing : QueryImpl other (OracleComp spec)) (state : oracle.State)
    (program : OracleComp (I + other) α) :
    experimentResume oracle state (simulateQ (routing.routeWithImports (I := I)) program) =
      experiment { oracle.route routing with init := pure state } program := by
  simp only [experimentResume, runStage_simulateQ, experiment,
    runGame]
  rfl

/-- Running two programs in sequence carries the oracle state from the first to the second. -/
theorem experiment_bind (oracle : StatefulOracle I spec) (first : OracleComp (I + spec) α)
    (next : α → OracleComp (I + spec) β) :
    oracle.runStage (first >>= next) =
      (oracle.runStage first >>= fun x => oracle.runStage (next x)) :=
  simulateQ_bind _ _ _

/-- Run the continuation of a game from the result and state returned by its first step. -/
theorem runGame_bind (oracle : StatefulOracle I spec)
    (first : StateT oracle.State (OracleComp I) α)
    (next : α → StateT oracle.State (OracleComp I) β) :
    oracle.runGame (first >>= next) =
      ((oracle.init >>= first.run) >>= fun x => (next x.1).run' x.2) := by
  simp only [runGame, StateT.run'_eq, StateT.run_bind, _root_.map_bind, bind_assoc]

/-- Project the result from a stage run that also returns its final oracle state. -/
theorem experiment_eq_map_runStage (oracle : StatefulOracle I spec)
    (program : OracleComp (I + spec) α) :
    experiment oracle program = Prod.fst <$> (oracle.init >>= (oracle.runStage program).run) := by
  simp only [experiment, runGame, StateT.run'_eq, _root_.map_bind]

/-- Run a mapped stage from a given state and map its result. -/
theorem runStage_map (oracle : StatefulOracle I spec) (f : α → β)
    (program : OracleComp (I + spec) α) (state : oracle.State) :
    (oracle.runStage (f <$> program)).run' state = f <$> (oracle.runStage program).run' state := by
  simp only [runStage, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- A stage followed by a pure return maps the result of that stage. -/
theorem runStage_bind_pure (oracle : StatefulOracle I spec) (f : α → β)
    (program : OracleComp (I + spec) α) (state : oracle.State) :
    (oracle.runStage (program >>= fun x => pure (f x))).run' state =
      f <$> (oracle.runStage program).run' state := by
  rw [show (program >>= fun x => pure (f x)) = f <$> program from
    (map_eq_bind_pure_comp _ f program).symm]
  exact oracle.runStage_map f program state

/-- A stage starting at a product state with a stateless second component is the experiment
whose ambient oracle starts at the first component. -/
theorem runStage_prod_ofStateless (side : StatefulOracle I spec)
    (ch : QueryImpl other (OracleComp I)) (program : OracleComp (I + (spec + other)) α)
    (state : (side.prod (.ofStateless ch)).State) :
    ((side.prod (.ofStateless ch)).runStage program).run' state =
      experiment (({ side with init := pure state.1 }).prod (.ofStateless ch)) program := by
  rcases state with ⟨state, ⟨⟩⟩
  simp only [experiment, runGame, prod, ofStateless, LawfulMonad.pure_bind]
  rfl

/-- Reassociating the three program slots commutes with combining the import and side handlers. -/
theorem runStage_reassocRight (side : StatefulOracle I spec)
    (answers : QueryImpl other (OracleComp I)) (program : OracleComp ((I + spec) + other) α) :
    (side.prod (.ofStateless answers)).runStage
      (simulateQ QueryImpl.reassocRight program) =
    (side.withImports.prod (.ofStateless answers)).runStage (liftComp program _) := by
  rw [runStage_liftComp, runStage]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro ((coin | query) | keyed)
  · simp only [QueryImpl.reassocRight, QueryImpl.mk_apply, simulateQ_spec_query]
    apply StateT.ext
    rintro ⟨s, u⟩
    change (liftM (QueryImpl.id' I coin) :
      StateT (side.State × PUnit) (OracleComp I) _).run (s, u) = _
    simp [withImports, prod, QueryImpl.parallelStateT,
      Functor.map_map]
    rfl
  · simp only [QueryImpl.reassocRight, QueryImpl.mk_apply, simulateQ_spec_query]
    rfl
  · simp only [QueryImpl.reassocRight, QueryImpl.mk_apply, simulateQ_spec_query]
    rfl

/-- Experiments agree when a program reassociates import, side and keyed queries. -/
theorem experiment_reassocRight (side : StatefulOracle I spec)
    (answers : QueryImpl other (OracleComp I)) (program : OracleComp ((I + spec) + other) α) :
    experiment (side.prod (.ofStateless answers)) (simulateQ QueryImpl.reassocRight program) =
    experiment (side.withImports.prod (.ofStateless answers)) (liftComp program _) := by
  rw [experiment, runStage_reassocRight]
  rfl

/-- A stage that only queries the left factor preserves the right state. -/
theorem runStage_prod_left (left : StatefulOracle I spec) (right : StatefulOracle I other)
    (program : OracleComp spec α) (state : left.State × right.State) :
    ((left.prod right).runStage (liftComp (liftComp program (spec + other)) _)).run state =
      (fun z => (z.1, z.2, state.2)) <$> (simulateQ left.impl program).run state.1 := by
  rw [runStage_liftComp, liftComp_def]
  rw [QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun q =>
    simulateQ_spec_query (left.prod right).impl (.inl q))]
  exact (map_run_simulateQ_eq_of_query_map_eq _ _ (fun s => (s, state.2))
    (fun _ _ => rfl) program state.1).symm

/-- If both oracle handlers are stateless, an experiment interprets all three slots directly
after sampling the initial state. -/
theorem experiment_stateless_withImports {σ : Type} (init : OracleComp I σ)
    (g : QueryImpl spec (OracleComp I)) (ch : QueryImpl other (OracleComp I))
    (x : OracleComp (I + (spec + other)) α) :
    experiment ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless ch)) x =
      (init >>= fun _ => simulateQ (QueryImpl.id' I + (g + ch)) x) := by
  let impl := QueryImpl.id' I + (g + ch)
  let side := (StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless ch)
  have heq : side.runStage x =
      simulateQ (impl.liftTarget (StateT (σ × PUnit) (OracleComp I))) x := by
    unfold runStage
    congr 1
    ext q state
    rcases state with ⟨st, ⟨⟩⟩
    rcases q with q | q | q
    · rfl
    all_goals simp [side, impl, prod, ofStateless,
      QueryImpl.parallelStateT, QueryImpl.liftTarget, Functor.map_map]
    all_goals rfl
  change side.runGame (side.runStage x) = _
  rw [heq, simulateQ_liftTarget]
  simp [runGame, side, impl, prod, ofStateless]

/-- Routing a lifted program gives the lift of the routed program. -/
theorem _root_.QueryImpl.simulateQ_routeWithImports_liftComp {ι κ α : Type} {a : OracleSpec ι}
    {b : OracleSpec κ} (routing : QueryImpl a (OracleComp b)) (program : OracleComp a α) :
    simulateQ (routing.routeWithImports (I := I)) (liftComp program (I + a)) =
      liftComp (simulateQ routing program) (I + b) := by
  rw [QueryImpl.routeWithImports, QueryImpl.simulateQ_add_liftComp_right, simulateQ_liftTarget]
  rfl

/-- Two stateless handlers interpret a lifted sum program directly. -/
theorem experiment_prod_ofStateless_ofStateless (left : QueryImpl spec (OracleComp I))
    (right : QueryImpl other (OracleComp I)) (program : OracleComp (spec + other) α) :
    experiment ((ofStateless left).prod (.ofStateless right)) (liftComp program _) =
      simulateQ (left + right) program := by
  erw [experiment_stateless_withImports (pure (PUnit.unit : PUnit)) left right,
    LawfulMonad.pure_bind, QueryImpl.simulateQ_add_liftComp_right]

/-- A pure stage returns its value from every starting state. -/
@[simp] theorem runStage_pure (oracle : StatefulOracle I spec) (state : oracle.State) (x : α) :
    (oracle.runStage (pure x)).run' state = pure x := by
  simp [runStage, StateT.run'_eq]

/-- A pointwise sum bound on reachable continuations bounds the whole experiment. -/
theorem prEvent_experiment_bind_le_add [I.AnswerMeasure] (oracle : StatefulOracle I spec)
    (p : OracleComp (I + spec) α)
    (f g k : α → OracleComp (I + spec) Prop)
    (h : ∀ x st, (x, st) ∈ support (oracle.init >>= (oracle.runStage p).run) →
      Pr{let b ← (oracle.runStage (f x)).run' st}[b] ≤
        Pr{let b ← (oracle.runStage (g x)).run' st}[b] +
        Pr{let b ← (oracle.runStage (k x)).run' st}[b]) :
    Pr{let b ← experiment oracle (p >>= f)}[b] ≤
      Pr{let b ← experiment oracle (p >>= g)}[b] + Pr{let b ← experiment oracle (p >>= k)}[b] := by
  simp only [experiment, experiment_bind, StatefulOracle.runGame_bind]
  let stage (f : α → OracleComp (I + spec) Prop) (x : α × oracle.State) :=
    (oracle.runStage (f x.1)).run' x.2
  simpa only [LawfulFunctor.id_map] using prEvent_bind_le_add_of_forall_le_of_support
    (oracle.init >>= (oracle.runStage p).run) (stage f) (stage g) (stage k) id id id
    (fun ⟨x, st⟩ hx => by simpa only [LawfulFunctor.id_map] using h x st hx)

/-- Stages with equal joint laws from every state give equal experiment laws. -/
theorem experiment_evalDistEq [I.AnswerMeasure] (oracle : StatefulOracle I spec)
    {x y : OracleComp (I + spec) α}
    (h : ∀ state, (oracle.runStage x).run state =ᵈ (oracle.runStage y).run state) :
    experiment oracle x =ᵈ experiment oracle y := by
  simp only [experiment, StatefulOracle.runGame, StateT.run'_eq]
  exact EvalDistEq.bind (EvalDistEq.refl _) fun state => (h state).map Prod.fst

/-- For stateless factors, agreement in distribution of the output and ambient state
suffices for the two product experiments to agree. -/
theorem experiment_prod_ofStateless_evalDistEq [I.AnswerMeasure] {κ₁ κ₂ α : Type}
    {ambient : OracleSpec ι} {spec₁ : OracleSpec κ₁} {spec₂ : OracleSpec κ₂}
    (side : StatefulOracle I ambient)
    (ch₁ : QueryImpl spec₁ (OracleComp I)) (ch₂ : QueryImpl spec₂ (OracleComp I))
    {x : OracleComp (ambient + spec₁) α} {y : OracleComp (ambient + spec₂) α}
    (h : ∀ state, (simulateQ (QueryImpl.addLift side.impl ch₁ :
        QueryImpl _ (StateT side.State (OracleComp I))) x).run state =ᵈ
      (simulateQ (QueryImpl.addLift side.impl ch₂ :
        QueryImpl _ (StateT side.State (OracleComp I))) y).run state) :
    experiment (side.prod (.ofStateless ch₁)) (liftComp x _) =ᵈ
      experiment (side.prod (.ofStateless ch₂)) (liftComp y _) := by
  simp only [experiment_prod_ofStateless, StateT.run'_eq]
  exact EvalDistEq.bind (EvalDistEq.refl _) fun state => (h state).map Prod.fst

/-- Stages over different interfaces agree when their joint laws agree from every state. -/
theorem experiment_liftComp_evalDistEq [I.AnswerMeasure] {κ₁ κ₂ α : Type}
    {spec₁ : OracleSpec κ₁} {spec₂ : OracleSpec κ₂} (oracle : StatefulOracle I spec₁)
    (impl : QueryImpl spec₂ (StateT oracle.State (OracleComp I)))
    {x : OracleComp spec₁ α} {y : OracleComp spec₂ α}
    (h : ∀ state, (simulateQ oracle.impl x).run state =ᵈ (simulateQ impl y).run state) :
    experiment oracle (liftComp x _) =ᵈ
      experiment ⟨oracle.State, oracle.init, impl⟩ (liftComp y _) := by
  simp only [experiment_liftComp, StatefulOracle.runGame, StateT.run'_eq]
  exact EvalDistEq.bind (EvalDistEq.refl _) fun state => (h state).map Prod.fst

end StatefulOracle
