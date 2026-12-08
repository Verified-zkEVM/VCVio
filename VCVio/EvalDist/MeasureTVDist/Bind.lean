/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.EvalDist.MeasureTVDist.Basic
public import ToMathlib.MeasureTheory.Measure.TotalVariation.Bind
public import ToMathlib.Probability.Kernel.TotalVariation

/-!
# Total variation of sequenced computations

This file bounds the total variation distance `measureETVDist` (and its real value
`measureTVDist`), defined in `VCVio/EvalDist/MeasureTVDist/Basic.lean`, between two computations
of the form `mx >>= f`. Each continuation `f` must be measurable as a family of output measures,
`Measurable fun a ↦ 𝒟[f a]`, for the given measurable spaces on `α` and `β`.

There are two kinds of bound. Running the same continuation on two computations does not increase
the distance. Running two continuations after the same prefix `mx` gives at most the integral of a
bound on the distance between `f a` and `g a`, with respect to `𝒟[mx]`. That bound need only hold
for almost every `a` under `𝒟[mx]`. The integral is with respect to the measure of successful
outputs of the prefix and is not normalized: a prefix that may fail contributes only its success
mass.

## Main statements

* `measureETVDist_bind_le`: `mx >>= f` and `my >>= f` are no further apart than `mx` and `my`.
* `measureETVDist_bind_bind_le_lintegral`: after a common prefix `mx`, the distance is at most
  `∫⁻ a, bound a ∂𝒟[mx]` when `bound a` bounds the distance between `f a` and `g a`.
* `measureETVDist_bind_bind_le_add_lintegral`: with different prefixes, add the distance between
  the prefixes.
* `measureETVDist_bind_bind_le_of_bad`: if the continuations are within `ε` outside a measurable
  bad set, the distance is at most `𝒟[mx] bad + ε * 𝒟[mx] badᶜ`.

## Implementation notes

This file imports `ToMathlib.Probability.Kernel.TotalVariation`, which states the same bounds for
the composition of kernels, for example `ProbabilityTheory.Kernel.statEDist_comp_le`.
-/

public section

open MeasureTheory
open scoped ENNReal

universe u v

variable {m : Type u → Type v} [Monad m] [EvalDistSemantics m]
  [LawfulEvalDistSemantics m] {α β : Type u}
  [MeasurableSpace α] [MeasurableSpace β]

/-- Running the same measurable continuation `f` on `mx` and `my` does not increase their
total variation distance. -/
theorem measureETVDist_bind_le (mx my : m α) (f : α → m β)
    (hf : Measurable fun a ↦ 𝒟[f a]) :
    measureETVDist (mx >>= f) (my >>= f) ≤ measureETVDist mx my := by
  simp only [measureETVDist, evalDist_bind _ _ hf]
  exact Measure.statEDist_bind_le 𝒟[mx] 𝒟[my] (fun a ↦ 𝒟[f a]) hf

/-- After a common prefix `mx`, the distance between `mx >>= f` and `mx >>= g` is at most the
integral of `bound` under `𝒟[mx]`, when `measureETVDist (f a) (g a) ≤ bound a` for almost every
`a`. The function `bound` need not be measurable. -/
theorem measureETVDist_bind_bind_le_lintegral (mx : m α) (f g : α → m β)
    (hf : Measurable fun a ↦ 𝒟[f a]) (hg : Measurable fun a ↦ 𝒟[g a])
    (bound : α → ENNReal) (hbound : ∀ᵐ a ∂𝒟[mx], measureETVDist (f a) (g a) ≤ bound a) :
    measureETVDist (mx >>= f) (mx >>= g) ≤ ∫⁻ a, bound a ∂𝒟[mx] := by
  simp only [measureETVDist, evalDist_bind _ _ hf, evalDist_bind _ _ hg] at hbound ⊢
  exact Measure.statEDist_bind_bind_le_lintegral 𝒟[mx] (fun a ↦ 𝒟[f a]) (fun a ↦ 𝒟[g a])
    hf.aemeasurable hg.aemeasurable bound hbound

/-- With different prefixes and continuations, the distance between `mx >>= f` and `my >>= g` is
at most the distance between `mx` and `my` plus the integral of `bound` under `𝒟[my]`, when
`measureETVDist (f a) (g a) ≤ bound a` for `𝒟[my]`-almost every `a`. -/
theorem measureETVDist_bind_bind_le_add_lintegral (mx my : m α) (f g : α → m β)
    (hf : Measurable fun a ↦ 𝒟[f a]) (hg : Measurable fun a ↦ 𝒟[g a])
    (bound : α → ENNReal) (hbound : ∀ᵐ a ∂𝒟[my], measureETVDist (f a) (g a) ≤ bound a) :
    measureETVDist (mx >>= f) (my >>= g) ≤
      measureETVDist mx my + ∫⁻ a, bound a ∂𝒟[my] := by
  simp only [measureETVDist, evalDist_bind _ _ hf, evalDist_bind _ _ hg] at hbound ⊢
  exact Measure.statEDist_bind_bind_le_add_lintegral 𝒟[mx] 𝒟[my]
    (fun a ↦ 𝒟[f a]) (fun a ↦ 𝒟[g a]) hf hg.aemeasurable bound hbound

/-- **Up to a bad event.** If `f a` and `g a` are within distance `ε` for almost every `a`
outside the measurable set `bad`, then `mx >>= f` and `mx >>= g` are within
`𝒟[mx] bad + ε * 𝒟[mx] badᶜ`. The factor `𝒟[mx] badᶜ` is the success mass outside `bad`, not
`1 - 𝒟[mx] bad`. The bound does not assume that `mx` never fails. -/
theorem measureETVDist_bind_bind_le_of_bad (mx : m α) (f g : α → m β)
    (hf : Measurable fun a ↦ 𝒟[f a]) (hg : Measurable fun a ↦ 𝒟[g a])
    {bad : Set α} (hbad : MeasurableSet bad) (ε : ENNReal)
    (hgood : ∀ᵐ a ∂𝒟[mx], a ∉ bad → measureETVDist (f a) (g a) ≤ ε) :
    measureETVDist (mx >>= f) (mx >>= g) ≤ 𝒟[mx] bad + ε * 𝒟[mx] badᶜ := by
  simp only [measureETVDist, evalDist_bind _ _ hf, evalDist_bind _ _ hg] at hgood ⊢
  exact Measure.statEDist_bind_bind_le_of_bad 𝒟[mx] (fun a ↦ 𝒟[f a]) (fun a ↦ 𝒟[g a])
    hf.aemeasurable hg.aemeasurable hbad ε hgood

/-- Running the same measurable continuation on two computations does not increase their real
total variation distance. -/
theorem measureTVDist_bind_le (mx my : m α) (f : α → m β)
    (hf : Measurable fun a ↦ 𝒟[f a]) :
    measureTVDist (mx >>= f) (my >>= f) ≤ measureTVDist mx my := by
  simp only [measureTVDist, evalDist_bind _ _ hf]
  exact Measure.statDist_bind_le 𝒟[mx] 𝒟[my] (fun a ↦ 𝒟[f a]) hf

/-- The real version of `measureETVDist_bind_bind_le_lintegral`: when the integral of `bound` is
finite, the real distance between `mx >>= f` and `mx >>= g` is at most its real value. -/
theorem measureTVDist_bind_bind_le_lintegral (mx : m α) (f g : α → m β)
    (hf : Measurable fun a ↦ 𝒟[f a]) (hg : Measurable fun a ↦ 𝒟[g a])
    (bound : α → ENNReal) (hbound : ∀ᵐ a ∂𝒟[mx], measureETVDist (f a) (g a) ≤ bound a)
    (hfinite : (∫⁻ a, bound a ∂𝒟[mx]) ≠ ⊤) :
    measureTVDist (mx >>= f) (mx >>= g) ≤ (∫⁻ a, bound a ∂𝒟[mx]).toReal := by
  simp only [measureTVDist, measureETVDist, evalDist_bind _ _ hf, evalDist_bind _ _ hg]
    at hbound ⊢
  exact Measure.statDist_bind_bind_le_lintegral 𝒟[mx] (fun a ↦ 𝒟[f a]) (fun a ↦ 𝒟[g a])
    hf.aemeasurable hg.aemeasurable bound hbound hfinite
