/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import PolyFun.Control.Monad.Measure
public import ToCslib.MeasureTheory.Measure.Prop
public import ToMathlib.MeasureTheory.Measure.Bool
public import Mathlib.MeasureTheory.Measure.Prod
public import VCVio.Prelude.Core

/-!
# Notation for the output distribution

`evalDist mx` is the output distribution of a computation `mx : m α`: a measure on `α` whose
value on a measurable set `s` is the probability that `mx` succeeds and returns a value in `s`.
Its total mass is at most one; the missing mass is the probability that `mx` fails or does not
terminate. `EvalDistSemantics`, `evalDist` and their composition laws live in PolyFun's
`PolyFun.Control.Monad.Measure`.

This file adds the notation `𝒟[mx]` for `evalDist mx` and adds the Dirac law `evalDist_pure`
to the `game_rule` simp set.
-/

public section

/-- `𝒟[mx]` is `evalDist mx`, the measure of the successful outputs of `mx`: `𝒟[mx] s` is the
probability that `mx` succeeds and returns a value in `s`. -/
notation "𝒟[" mx "]" => evalDist mx

attribute [game_rule] evalDist_pure
