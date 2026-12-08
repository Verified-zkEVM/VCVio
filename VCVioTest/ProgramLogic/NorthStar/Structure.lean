/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.Constructions.Replicate.Basic

/-!
# North star, tier 1: program structure

Probability-one facts that follow from the shape of a program alone: `pure`, `bind`, `map`,
`if`, `match`, `let`, loops with an invariant, and the `StateT`, `ReaderT` and `ExceptT` layers
over `ProbComp`. A paper never states these; it reads them off the code.

| | `pvcgen` alone | with a hint | gap |
|---|---|---|---|
| Structure | 13 | 2 | 0 |

An event over `x.run s` for a `StateT` or `ReaderT` program becomes a triple about `x` at the
state `s` (`StateT.wp_run_eq`, `ReaderT.wp_run_eq`), which core `vcgen` steps with the
transformer's own rules. The two loops take an invariant in core's form, and the hint is the
parity fact that the step's verification condition needs.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.NorthStar.Structure

/-! ## `pure`, `bind`, `map`, `if`, `match` and `let` -/

example (a : ℕ) : Pr{let x ← (pure a : ProbComp ℕ)}[x = a] = 1 := by
  pvcgen

example :
    Pr{let x ← (do let a ← pure 2; let b ← pure 3; pure (a + b) : ProbComp ℕ)}[x = 5] = 1 := by
  pvcgen

example : Pr{let x ← ((· + 1) <$> (pure 2 : ProbComp ℕ))}[x = 3] = 1 := by
  pvcgen

example (c : Bool) : Pr{let x ← (if c then pure 1 else pure 2 : ProbComp ℕ)}[0 < x] = 1 := by
  pvcgen

example (o : Option ℕ) :
    Pr{let x ← (match o with | some n => pure (n + 1) | none => pure 1 : ProbComp ℕ)}[0 < x] =
      1 := by
  pvcgen

example : Pr{let x ← (do let k := 3; pure (k + 1) : ProbComp ℕ)}[x = 4] = 1 := by
  pvcgen

/-! ## Loops

`n` draws give a list of length `n`. A loop over `List.foldlM` takes its invariant as a function
of the prefix, the suffix and the state, and leaves the step's parity condition. -/

example (n : ℕ) : Pr{let xs ← ($ᵗ Bool).replicate n}[xs.length = n] = 1 := by
  pvcgen

example (xs : List ℕ) :
    Pr{let s ← xs.foldlM (fun acc x => do
        let b ← $ᵗ Bool
        pure (if b then acc + 2 * x else acc)) 0}[Even s] = 1 := by
  pvcgen inv (fun _ _ acc => 𝟙⟦Even acc⟧)
  · split_ifs <;> simp_all [Nat.even_add]

/-! ## Transformer layers

Programs over `ExceptT`, `StateT` and `ReaderT`, alone or stacked, with and without a draw. A
`for` loop over `StateT` takes an invariant that is also a function of the program state. -/

example :
    Pr{let z ← (do let x ← pure 3; if x > 5 then throw "big" else pure x :
      ExceptT String ProbComp ℕ).run}[z = .ok 3] = 1 := by
  pvcgen

example :
    Pr{let z ← (do let b ← liftM ($ᵗ Bool); if b && !b then throw "never" else pure b :
      ExceptT String ProbComp Bool).run}[z ≠ .error "never"] = 1 := by
  pvcgen

example (s₀ : ℕ) :
    Pr{let z ← (do let s ← get; set (s + 1); pure s : StateT ℕ ProbComp ℕ).run s₀}[
      z = (s₀, s₀ + 1)] = 1 := by
  pvcgen

example (s₀ : ℕ) :
    Pr{let z ← (do let b ← liftM ($ᵗ Bool); modify (· + 1); pure b :
      StateT ℕ ProbComp Bool).run s₀}[z.2 = s₀ + 1] = 1 := by
  pvcgen

example (r : ℕ) :
    Pr{let z ← (do let x ← read; pure (x + 1) : ReaderT ℕ ProbComp ℕ).run r}[z = r + 1] = 1 := by
  pvcgen

example :
    Pr{let z ← ((do modify (· + 1); let s ← get; if s = 0 then throw "zero" else pure s :
      StateT ℕ (ExceptT String ProbComp) ℕ).run 0).run}[z = .ok (1, 1)] = 1 := by
  pvcgen

/-- A `for` loop over `StateT` that adds `2 * x` or nothing keeps its state even. -/
example (xs : List ℕ) :
    Pr{let z ← (do for x in xs do
        let b ← liftM ($ᵗ Bool)
        if b then modify (· + 2 * x) : StateT ℕ ProbComp Unit).run 0}[Even z.2] = 1 := by
  pvcgen inv (fun _ _ _ s => 𝟙⟦Even s⟧)
  · simp_all [Nat.even_add]

end VCVioTest.ProgramLogic.NorthStar.Structure
