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
| Structure | 8 | 1 | 6 |

The gaps share two causes. An event over `x.run s` for a transformer program `x` lowers to
`wp ((…) s)`, an `OracleComp` program applied to a state, and no rule turns it back into the
transformer triple that core `vcgen` steps; the events over plain `ExceptT` without a draw are
the exception. A loop step whose precondition is an indicator takes the exact rules and leaves an
average over the draw instead of a case split on the indicator.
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

`n` draws give a list of length `n`. The verification condition keeps the length as a
hypothesis, and the finish does not use it. -/

example (n : ℕ) : Pr{let xs ← ($ᵗ Bool).replicate n}[xs.length = n] = 1 := by
  pvcgen
  simp_all

/- gap(pvcgen, 2026-12-02): with the invariant, the step condition is
`𝟙⟦Even s⟧ ≤ (∑' b, 𝟙⟦Even (if b then s + 2 * x else s)⟧) / Nat.card Bool`. An indicator
precondition selects the exact rules of the lower reading; the pointwise rules after a case split
on the indicator would close each branch. Missing: that case split, or pointwise rules keyed on
an indicator precondition. -/
example (xs : List ℕ) :
    Pr{let s ← xs.foldlM (fun acc x => do
        let b ← $ᵗ Bool
        pure (if b then acc + 2 * x else acc)) 0}[Even s] = 1 := by
  fail_if_success (pvcgen inv (fun acc => 𝟙⟦Even acc⟧); done)
  refine le_antisymm (prEvent_le_one _) ?_
  rw [le_prEvent_iff_triple_indicator]
  refine triple_list_foldlM (I := fun acc => if Even acc then 1 else 0) (by simp) (fun _ => le_rfl)
    fun s x _ => ?_
  by_cases hs : Even s
  · simp only [hs, ite_true]
    pvcgen
    cases ‹Bool› <;> simp [hs, Nat.even_add]
  · simpa [hs] using triple_zero (do let b ← $ᵗ Bool; pure (if b then s + 2 * x else s) :
      ProbComp ℕ) (fun s' => if Even s' then 1 else 0)

/-! ## Transformer layers

An `ExceptT` program closes, also with a draw. Under `StateT` or `ReaderT`,
`pvcgen` stops at `1 ≤ wp ((…) s) post` (gap(pvcgen, 2026-12-02), for the rest of the section):
the event over `x.run s` is lowered on `OracleComp`, and no rule turns `wp (x.run s)` back into
the transformer triple of `x`. Missing: a `StateT.run`/`ReaderT.run`/`ExceptT.run` bridge in the
lowering, so that core `vcgen` and the transformer `@[spec]` rules take over. `simp` closes most
of these, so `pvcgen` does worse here than the simplifier. -/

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
  fail_if_success (pvcgen; done)
  simp

example (s₀ : ℕ) :
    Pr{let z ← (do let b ← liftM ($ᵗ Bool); modify (· + 1); pure b :
      StateT ℕ ProbComp Bool).run s₀}[z.2 = s₀ + 1] = 1 := by
  fail_if_success (pvcgen; done)
  simp

example (r : ℕ) :
    Pr{let z ← (do let x ← read; pure (x + 1) : ReaderT ℕ ProbComp ℕ).run r}[z = r + 1] = 1 := by
  fail_if_success (pvcgen; done)
  simp only [bind_pure_comp, ReaderT.run_map, Functor.map_map, Nat.add_right_cancel_iff]
  exact (by simp : Pr{let a ← (pure r : ProbComp ℕ)}[a = r] = 1)

example :
    Pr{let z ← ((do modify (· + 1); let s ← get; if s = 0 then throw "zero" else pure s :
      StateT ℕ (ExceptT String ProbComp) ℕ).run 0).run}[z = .ok (1, 1)] = 1 := by
  fail_if_success (pvcgen; done)
  simp

/-- A `for` loop over `StateT` that adds `2 * x` or nothing keeps its state even. -/
example (xs : List ℕ) :
    Pr{let z ← (do for x in xs do
        let b ← liftM ($ᵗ Bool)
        if b then modify (· + 2 * x) : StateT ℕ ProbComp Unit).run 0}[Even z.2] = 1 := by
  fail_if_success (pvcgen; done)
  rw [OracleComp.prEvent_eq_one_iff]
  suffices h : ∀ s, Even s → ∀ z ∈ support ((forIn xs PUnit.unit fun x _ =>
      (do let b ← liftM ($ᵗ Bool)
          if b then (fun _ => ForInStep.yield PUnit.unit) <$> modify (· + 2 * x)
          else pure (ForInStep.yield PUnit.unit)) : StateT ℕ ProbComp PUnit).run s), Even z.2 by
    intro z hz
    exact h 0 (by decide) z (by simpa using hz)
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro s hs z hz
    simp only [List.forIn_cons, bind_assoc, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      bind_pure_comp, bind_map_left, MonadAttach.support_bind, support_uniformSample, Bool.univ_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, Bool.eq_false_or_eq_true_self,
      MonadAttach.mem_support, Set.iUnion_true, Set.mem_iUnion, exists_prop, Prod.exists,
      Bool.exists_bool, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
      MonadAttach.canReturn_pure_iff, Prod.mk.injEq, ↓existsAndEq, and_true, exists_eq_left,
      StateT.run_map, StateT.run_modify, map_pure] at hz
    rcases hz with hz | hz
    · exact ih s hs z hz
    · exact ih (s + 2 * x) (by simpa [Nat.even_add] using hs) z hz

end VCVioTest.ProgramLogic.NorthStar.Structure
