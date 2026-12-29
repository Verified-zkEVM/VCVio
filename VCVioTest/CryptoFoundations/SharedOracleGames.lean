/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.Indifferentiability
public import VCVio.CryptoFoundations.PRF.Ambient

/-!
# Shared answers and private simulator state

The real evaluator sees the same answer as the client. The ideal simulator can instead
answer two repeated requests using one private bit.
-/

public section

open OracleComp OracleSpec

namespace VCVioTest.SharedOracleGames

/-- The real candidate returns the same ambient answer a direct call obtains. -/
def echo : PRFScheme.Ambient (Bool →ₒ Bool) Unit Unit Bool Bool where
  keygen := pure ((), ())
  eval _ _ b := (Bool →ₒ Bool).query b

/-- Ask both interfaces about the same input. -/
def compareAnswers (_ : Unit) :
    OracleComp (PRFScheme.PRFOracleSpec Bool Bool + (Bool →ₒ Bool)) Bool := do
  let port := PRFScheme.PRFOracleSpec Bool Bool + (Bool →ₒ Bool)
  let a ← port.query (.inl (.inr true))
  let b ← port.query (.inr true)
  return a == b

example (table : Bool → Bool) :
    echo.real (pure table) compareAnswers = pure true := by
  change (pure (table true == table true) : ProbComp Bool) = pure true
  simp

/-- The ideal candidate samples a fresh bit even at the same input as the ambient query. -/
example (table : Bool → Bool) :
    echo.ideal (pure table) compareAnswers =
      (do let b ← ($ᵗ Bool); pure (b == table true)) := rfl

namespace Simulation

open Indifferentiability

/-- Construction and primitive each have a single Boolean port. -/
abbrev Port := Bool →ₒ Bool

/-- Clients see private coins and both public ports. -/
abbrev Ports := (unifSpec + Port) + Port

/-- Two direct calls to the same primitive input. -/
def twoDirect : OracleComp Ports (Bool × Bool) := do
  let first ← Ports.query (.inr true)
  let second ← Ports.query (.inr true)
  return (first, second)

/-- The simulator remembers a bit and needs no queries to the ideal port. -/
def flipSim : QueryImpl Port (StateT Bool (OracleComp (unifSpec + Port))) :=
  ⟨fun _ => StateT.mk fun s => pure (s, !s)⟩

example : ideal flipSim false twoDirect = pure (false, true) := by
  simp [ideal, flipSim, twoDirect, StateT.run'_eq]

example : (ideal flipSim false twoDirect).IsQueryBoundP (·.isRight) 0 := by
  refine ideal_bound flipSim _ (fun _ => 0) ?_ ?_
  · intro t st
    exact isQueryBoundP_pure _ _ _
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => le_rfl⟩⟩

/-- The real construction forwards each request unchanged. -/
def forward : QueryImpl Port (OracleComp (unifSpec + Port)) :=
  ⟨fun i => (unifSpec + Port).query (.inr i)⟩

example : (real forward twoDirect).IsQueryBoundP (·.isRight) 2 := by
  refine real_bound forward (fun _ => 1) ?_ ?_
  · intro t
    simp [forward]
  · exact ⟨by decide, fun _ => ⟨le_rfl, fun _ => le_rfl⟩⟩

end Simulation

end VCVioTest.SharedOracleGames
