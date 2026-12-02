/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.SimSemantics.Append.Core
import Mathlib.Algebra.Order.Group.Multiset

/-!
# Query implementations and ordinary function types

`QueryImpl spec m` is a structure with one field, so instance search does not look through it:
an instance stated for query implementations is not a candidate for an ordinary function type into
a monad. Importing query implementations must not change the default value of such a type, and
their `+` must leave the pointwise sum of functions alone. (Core's `instInhabitedForallOfMonad`
already makes `pure` the default of `α → m α`; the examples use other shapes.)
-/

public section

namespace VCVioTest.ModuleAPI.QueryImpl

open OracleSpec

example : (default : ℕ → Option Bool) 0 = none := rfl

example : (default : Bool → List ℕ) true = [] := rfl

-- Functions into a monad with an `Add` still add pointwise.
example (f g : ℕ → Multiset ℕ) : (f + g) 0 = f 0 + g 0 := rfl

-- Query implementations add to an implementation of the sum of their specifications.
example {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {m : Type → Type}
    (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ m) (t : ι₁) :
    (impl₁ + impl₂) (.inl t) = impl₁ t := by
  simp

-- A function is not a query implementation: it has to be wrapped.
example {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    (f : (t : spec.Domain) → m (spec.Range t)) : True := by
  fail_if_success have : QueryImpl spec m := f
  have : QueryImpl spec m := ⟨f⟩
  trivial

end VCVioTest.ModuleAPI.QueryImpl
