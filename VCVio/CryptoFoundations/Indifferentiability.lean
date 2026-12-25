/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.QueryBound.Weighted
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.CryptoFoundations.SecExp.Measure

/-!
# Real and ideal experiments for indifferentiability

A client sees private coins, a construction and its underlying primitive. The real
construction and direct primitive calls share one implementation. In the ideal world the
simulator has private state and calls the same ideal oracle as the client. Inlining either
side leaves an open program, so a runtime can be chosen after proving a query bound.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Indifferentiability

variable {ι κ : Type} {C : OracleSpec ι} {P : OracleSpec κ} {σ α : Type}

/-- The real construction may call the public primitive and draw private coins. -/
@[expose] def real (construction : QueryImpl C (OracleComp (unifSpec + P)))
    (A : OracleComp ((unifSpec + C) + P) α) : OracleComp (unifSpec + P) α :=
  let coins : QueryImpl unifSpec (OracleComp (unifSpec + P)) :=
    ⟨fun t => (unifSpec + P).query (.inl t)⟩
  let direct : QueryImpl P (OracleComp (unifSpec + P)) :=
    ⟨fun t => (unifSpec + P).query (.inr t)⟩
  simulateQ ((coins + construction) + direct) A

/-- In the ideal world the simulator retains its state across direct primitive requests. -/
@[expose] def ideal (sim : QueryImpl P (StateT σ (OracleComp (unifSpec + C)))) (s : σ)
    (A : OracleComp ((unifSpec + C) + P) α) : OracleComp (unifSpec + C) α :=
  (simulateQ ((unifSpec + C).passthrough + sim) A).run' s

/-- Compare the Boolean outputs after interpreting each remaining public interface once.
A runtime can implement a lazy random function, or a different primitive with its own state. -/
noncomputable def advantage
    (construction : QueryImpl C (OracleComp (unifSpec + P)))
    (sim : QueryImpl P (StateT σ (OracleComp (unifSpec + C)))) (s : σ)
    (runP : ProbCompRuntime (OracleComp (unifSpec + P)))
    (runC : ProbCompRuntime (OracleComp (unifSpec + C)))
    (A : OracleComp ((unifSpec + C) + P) Bool) : ℝ≥0∞ :=
  (runP.evalDist (real construction A)).boolDist (runC.evalDist (ideal sim s A))

/-- Price a construction call at its primitive budget. Each direct call costs one. -/
theorem real_bound (construction : QueryImpl C (OracleComp (unifSpec + P)))
    (cost : ι → ℕ) (step : ∀ t, (construction t).IsQueryBoundP (·.isRight) (cost t))
    {A : OracleComp ((unifSpec + C) + P) α} {B : ℕ}
    (h : A.IsChargeBound (Sum.elim (Sum.elim (fun _ => 0) cost) (fun _ => 1)) B) :
    (real construction A).IsQueryBoundP (·.isRight) B := by
  rw [isQueryBoundP_iff_isChargeBound]
  unfold real
  refine isChargeBound_simulateQ ?_ h
  intro t
  rw [← isQueryBoundP_iff_isChargeBound]
  rcases t with (n | t) | t
  · simp
  · exact step t
  · simp

/-- Price a primitive call at the simulator's ideal-oracle budget. The bound holds for every
initial simulator state and includes queries issued directly to the ideal oracle. -/
theorem ideal_bound (sim : QueryImpl P (StateT σ (OracleComp (unifSpec + C)))) (s : σ)
    (cost : κ → ℕ) (step : ∀ t st, ((sim t).run st).IsQueryBoundP (·.isRight) (cost t))
    {A : OracleComp ((unifSpec + C) + P) α} {B : ℕ}
    (h : A.IsChargeBound (Sum.elim (fun t => if t.isRight then 1 else 0) cost) B) :
    (ideal sim s A).IsQueryBoundP (·.isRight) B := by
  rw [ideal, StateT.run'_eq, isQueryBoundP_map_iff]
  refine isQueryBoundP_run_simulateQ_of_isChargeBound ?_ h s
  intro t st
  rcases t with (n | t) | t
  · simp [QueryImpl.passthrough_add]
  · simp [QueryImpl.passthrough_add]
  · exact step t st

end Indifferentiability
