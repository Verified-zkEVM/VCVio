/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Measure.Coupling.Discard

/-!
# Replacing a continuation outside a bad set

This file proves that replacing the continuation `f` of `mx >>= f` by `g` changes the probability
of any event by at most the probability that `mx` returns a result in a bad set, when `f a` and
`g a` have the same measure for almost every result `a` outside that set. The measures come from
`EvalDistSemantics m` with `LawfulEvalDistSemantics m`. No computation needs to be lossless:
`mx`, `f` and `g` may all fail, and the bad set is measured under `𝒟[mx]` without
normalization.

The proof uses `MeasureTheory.Measure.bind_apply_le_of_discard`, which couples the two output
measures by running the common continuation outside the bad set.
`evalDist_bind_apply_le_add_of_disagree` in `VCVio/EvalDist/Monad/Measure.lean` proves a bound
with an extra error `ε` from a weaker hypothesis: outside the bad set, the event is at most `ε`
more likely after `f a` than after `g a`.

## Main statements

* `evalDist_bind_apply_le_of_discard`: the event probability after `mx >>= f` is at most the
  event probability after `mx >>= g` plus the mass of the bad set under `𝒟[mx]`.
-/

public section

open MeasureTheory

universe u v

variable {m : Type u → Type v} [Monad m] [EvalDistSemantics m]
  [LawfulEvalDistSemantics m] {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]

/-- If `𝒟[f a] = 𝒟[g a]` for almost every result `a` of `mx` outside `bad`, then
`𝒟[mx >>= f] event ≤ 𝒟[mx >>= g] event + 𝒟[mx] bad`. The mass of `bad` is taken under
`𝒟[mx]` itself, which may have total mass below one, and no measure is normalized. -/
theorem evalDist_bind_apply_le_of_discard (mx : m α) (f g : α → m β)
    (hf : Measurable fun a => 𝒟[f a]) (hg : Measurable fun a => 𝒟[g a])
    {bad : Set α} (hbad : MeasurableSet bad)
    (heq : ∀ᵐ a ∂𝒟[mx], a ∉ bad → 𝒟[f a] = 𝒟[g a])
    {event : Set β} (hevent : MeasurableSet event) :
    𝒟[mx >>= f] event ≤ 𝒟[mx >>= g] event + 𝒟[mx] bad := by
  rw [evalDist_bind mx f hf, evalDist_bind mx g hg]
  exact Measure.bind_apply_le_of_discard 𝒟[mx] hf hg hbad heq hevent
