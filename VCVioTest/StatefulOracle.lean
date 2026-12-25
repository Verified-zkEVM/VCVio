/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.StatefulOracle.Stages
public import PolyFun.Control.Monad.Measure.WithFailure
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Measure.GiryMonad
public import VCVio.EvalDist.ProbabilityNotation
public import VCVio.EvalDist.Defs.Measure
public import VCVio.OracleComp.EvalDist.Measure

/-! # Stateful runtime producer regressions

The counter starts at seven; each query adds its argument and returns the new state.
Two distinct queries distinguish state reset, reversed logs, and incorrect output pairing.
-/

public section

-- Ordinary imports must not expose a split-projection run-result constructor.
/-- info: Unknown constant `StatefulOracle.RunResult.mk` -/
#guard_msgs in
#check_failure StatefulOracle.RunResult.mk

namespace VCVioTest.StatefulOracle

open OracleSpec OracleComp

variable {ι κ : Type} {Import : OracleSpec ι} {Surface : OracleSpec κ}
    {Γ : StatefulOracle Import Surface} {α : Type}

/-- Ordinary imports can introduce the runtime's provenance predicate from support membership. -/
example (program : OracleComp Surface α) (result : StatefulOracle.RunResult Γ α)
    (h : result ∈ support (Γ.run program)) : Γ.GeneratedBy program result :=
  (StatefulOracle.generatedBy_iff_mem_support Γ program result).2 h

/-- Ordinary imports can eliminate the runtime's provenance predicate to support membership. -/
example (program : OracleComp Surface α) (result : StatefulOracle.RunResult Γ α)
    (h : Γ.GeneratedBy program result) : result ∈ support (Γ.run program) :=
  (StatefulOracle.generatedBy_iff_mem_support Γ program result).1 h

/-- Ordinary imports can bound a resumed run's success by a pointwise bound on every resumption:
with no exceptional prefix results, the almost-everywhere premise of the uniform bound follows
from the pointwise one. -/
example [EvalDistSemantics (OracleComp Import)] [LawfulEvalDistSemantics (OracleComp Import)]
    {X : Type} (first : OracleComp Surface α) (next : α → OracleComp Surface X)
    (Success : X → Prop) (ε : ENNReal)
    (h : ∀ b, Pr{let result ← Γ.resume b next}[Success result.output] ≤ ε) :
    Pr{let result ← Γ.run (first >>= next)}[Success result.output] ≤
      Pr{let b ← Γ.run first}[(fun _ => False) b] + ε :=
  Γ.run_bind_success_le_uniform first next (fun _ => False) Success ε
    (Filter.Eventually.of_forall fun b _ => h b)

abbrev counter : StatefulOracle (fun _ : Empty => PUnit) (fun _ : Nat => Nat) where
  State := Nat
  init := pure 7
  impl := ⟨fun n => fun s => pure (s + n, s + n)⟩

@[expose] def program : OracleComp (fun _ : Nat => Nat) (Nat × Nat) := do
  let a ← (query (spec := fun _ : Nat => Nat) 2)
  let b ← (query (spec := fun _ : Nat => Nat) 3)
  pure (a, b)

/-- The observations must come from the same stateful run in query order. -/
theorem counter_observations :
    (fun a => (a.output, a.state, a.trace)) <$> counter.run program =
    pure ((9, 12), 12, [⟨2, 9⟩, ⟨3, 12⟩]) := by
  rw [StatefulOracle.run_eq]
  simp only [counter, pure_bind]
  rw [StatefulOracle.runFrom_observe]
  simp [program,
    QueryImpl.Stateful.runState, OracleComp.withQueryLog, monad_norm]
  rfl

/-- Returning `none` is a successful return, distinct from missing runtime mass. -/
theorem returnedNone_is_not_runtimeFailure :
    evalDistWithFailure (pure none : ProbComp (Option Bool)) {some none} = 1 ∧
      evalDistWithFailure (pure none : ProbComp (Option Bool)) {none} = 0 := by
  simp [evalDistWithFailure_some, evalDistWithFailure_none]

/-- Runtime failure does not masquerade as a successfully returned `none`. -/
theorem runtimeFailure_has_no_returnedValue :
    evalDistWithFailure (failure : OptionT ProbComp (Option Bool)) {some none} = 0 ∧
      evalDistWithFailure (failure : OptionT ProbComp (Option Bool)) {none} = 1 := by
  simp [evalDistWithFailure_some, evalDistWithFailure_none]

private abbrev oneKey : OracleSpec Unit := fun _ => Bool

example : (StatefulOracle.fresh oneKey).impl () PUnit.unit =
    ((fun b => (b, PUnit.unit)) <$> ($ᵗ Bool : ProbComp Bool)) := rfl

example : (StatefulOracle.cached oneKey).init = pure (∅ : oneKey.QueryCache) := rfl

example : ((StatefulOracle.cached oneKey).impl ()).run (∅ : oneKey.QueryCache) =
    (($ᵗ Bool : ProbComp Bool) >>= fun b => pure (b, (∅ : oneKey.QueryCache).cacheQuery () b)) := by
  change (oneKey.randomOracle ()).run ∅ = _
  rw [randomOracle.run_eq, QueryCache.empty_apply]

example (cache : oneKey.QueryCache) (b : Bool) (h : cache () = some b) :
    ((StatefulOracle.cached oneKey).impl ()).run cache = pure (b, cache) := by
  simp [StatefulOracle.cached, randomOracle, QueryImpl.withCaching, h]

example : ((counter.prod counter).impl (.inl 2)).run (7, 1) = pure ((9 : Nat), (9, 1)) := rfl

example : ((counter.prod counter).impl (.inr 2)).run (7, 1) = pure ((3 : Nat), (7, 3)) := rfl

example (q : unifSpec.Domain) :
    ((StatefulOracle.fresh oneKey).withImports.impl (.inl q)).run PUnit.unit =
      (fun x => (x, PUnit.unit)) <$> (QueryImpl.id' unifSpec q) := rfl

example : StatefulOracle.RunResult.output <$> counter.withImports.run (liftComp program _) =
    counter.experiment (liftComp program _) :=
  counter.map_output_run_withImports _

/-- Both slots take the same query. The import answers true and the exposed oracle answers false. -/
example :
    let exposed : StatefulOracle oneKey oneKey := .ofStateless ⟨fun _ => pure false⟩
    let stage := do
      let imported ← query (spec := oneKey + oneKey) (.inl ())
      let handled ← query (spec := oneKey + oneKey) (.inr ())
      pure (imported, handled)
    simulateQ (⟨fun _ => pure true⟩ : QueryImpl oneKey Id)
      (exposed.experiment stage) = (true, false) := by
  rfl

/-- With both slots `oneKey`, plain `liftComp` lifts into the exposed slot. Naming the left
embedding lifts into the import slot. -/
example :
    let exposed : StatefulOracle oneKey oneKey := .ofStateless ⟨fun _ => pure false⟩
    let ask : OracleComp oneKey Bool := query (spec := oneKey) ()
    simulateQ (⟨fun _ => pure true⟩ : QueryImpl oneKey Id)
        (exposed.experiment (liftComp ask (oneKey + oneKey)
          (h := ⟨OracleQuery.subSpec_add_left.monadLift⟩))) = true ∧
      simulateQ (⟨fun _ => pure true⟩ : QueryImpl oneKey Id)
        (exposed.experiment (liftComp ask (oneKey + oneKey))) = false :=
  ⟨rfl, rfl⟩

/-- Forward import queries into the import slot and route exposed queries into the exposed slot,
naming both embeddings. -/
private def importsThenRoute (routing : QueryImpl oneKey (OracleComp oneKey)) :
    QueryImpl (oneKey + oneKey) (OracleComp (oneKey + oneKey)) :=
  (⟨fun t => liftComp (QueryImpl.id' oneKey t) _
      (h := ⟨OracleQuery.subSpec_add_left.monadLift⟩)⟩ :
      QueryImpl oneKey (OracleComp (oneKey + oneKey))) +
    (⟨fun t => liftComp (routing t) _ (h := ⟨OracleQuery.subSpec_add_right.monadLift⟩)⟩ :
      QueryImpl oneKey (OracleComp (oneKey + oneKey)))

/-- At coinciding import and exposed specs, the routing law uses `importsThenRoute`. -/
example (oracle : StatefulOracle oneKey oneKey) (routing : QueryImpl oneKey (OracleComp oneKey))
    (stage : OracleComp (oneKey + oneKey) Bool) :
    oracle.experimentWithState (simulateQ (importsThenRoute routing) stage) =
      (oracle.route routing).experimentWithState stage :=
  oracle.experimentWithState_simulateQ routing stage

/-- `importsThenRoute` sends the import query to the import, which answers true. Writing
`(QueryImpl.id' oneKey).addLift routing` here instead sends it to the exposed oracle. -/
example :
    let exposed : StatefulOracle oneKey oneKey := .ofStateless ⟨fun _ => pure false⟩
    let routing : QueryImpl oneKey (OracleComp oneKey) := ⟨fun _ => query (spec := oneKey) ()⟩
    let stage := do
      let imported ← query (spec := oneKey + oneKey) (.inl ())
      let handled ← query (spec := oneKey + oneKey) (.inr ())
      pure (imported, handled)
    simulateQ (⟨fun _ => pure true⟩ : QueryImpl oneKey Id)
        (exposed.experiment (simulateQ (importsThenRoute routing) stage)) = (true, false) ∧
      simulateQ (⟨fun _ => pure true⟩ : QueryImpl oneKey Id)
        (exposed.experiment (simulateQ ((QueryImpl.id' oneKey).addLift routing) stage)) =
          (false, false) :=
  ⟨rfl, rfl⟩

end VCVioTest.StatefulOracle
