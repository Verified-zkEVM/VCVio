/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import VCVio.Prelude.Core
public import Mathlib.Probability.Distributions.Uniform
public import VCVio.EvalDist.Defs.Support
public import VCVio.EvalDist.Defs.Measure.Core
public import PolyFun.Control.Monad.Measure.Deterministic
public import VCVio.EvalDist.ProbabilityNotation
public import ToMathlib.Control.Except
public import ToMathlib.Control.Option
public import PolyFun.Control.Monad.Measure.ExceptT
public import ToMathlib.MeasureTheory.Measure.GiryMonad
public import PolyFun.Control.Monad.Measure.OptionT
public import ToCslib.MeasureTheory.Measure.Option

/-!
# Output distributions of computations

This file gathers the measure semantics of computations. An instance `EvalDistSemantics m` gives
each computation `mx : m α` a measure `evalDist mx` on `α`, written `𝒟[mx]`. For a measurable
set `s`, the number `𝒟[mx] s` is the probability that `mx` succeeds and returns a value in `s`.
The total mass `𝒟[mx] Set.univ` is at most one, and the missing mass is the probability that `mx`
fails or does not terminate. The output distribution has no separate outcome for failure: it does
not introduce an `Option` result. Under lawful semantics, `prFail mx` equals this missing mass
(`prFail_eq_one_sub_evalDist_univ`).

The imported files give the instances for deterministic computations (`Id`, `Option`,
`Except ε`), for optional computations (`OptionT m`) and for exceptional computations
(`ExceptT ε m`). They also give the event probability `Pr{…}[…]` (`prEvent`) and the finite
support `finSupport`.

The measurable space on the output type is an instance argument `[MeasurableSpace α]` of
`evalDist`, not a fixed structure of each type. There is deliberately no global measurable-space
instance for finite types: each statement states the countability and measurability assumptions
it uses.

`LawfulPureEvalDistSemantics m` states that `𝒟[pure x]` is the Dirac measure at `x`, with no
condition on other effects. `LawfulEvalDistSemantics m` adds the bind law
`𝒟[mx >>= f] = 𝒟[mx].bind (fun x => 𝒟[f x])`, which assumes that `fun x => 𝒟[f x]` is measurable.
`evalDist_bind_of_discrete` is the bind law for a discrete intermediate type, where that
assumption always holds; this is the usual case in cryptographic proofs.
-/
