/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import VCVio.EvalDist.Kernel
public import PolyFun.PFunctor.Free.Measure.EvalDist
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn
public import VCVio.EvalDist.Defs.Measure.Core
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Kullback-Leibler divergence between denoted programs

This file applies Mathlib's Kullback-Leibler divergence `InformationTheory.klDiv`, valued in
`ℝ≥0∞`, to programs `FreeM P α` over a polynomial functor `P` with answer measures
`PFunctor.AnswerMeasure`. A program denotes the measure `PFunctor.FreeM.denote`, defined in
`PolyFun/PFunctor/Free/Measure.lean`, which is also its `evalDist`
(`PFunctor.FreeM.evalDist_eq_denote`).

The main results are data processing inequalities: running the same continuation on two programs,
or applying the same function to their outputs, does not increase the divergence between them.
This is the shape in which a reduction step is usually argued: whatever an adversary does after
the point where two games differ, it cannot recover information that the two distributions do not
already distinguish.

`Measure.bind` is the composition of a measure with a kernel, which Mathlib writes `κ ∘ₘ μ`. This
file reads a continuation as a Markov kernel (`PFunctor.FreeM.denoteKernel`) and shows that `>>=`
is composition with it. The bounds are then Mathlib's `InformationTheory.klDiv_comp_right_le` for
`>>=` and `InformationTheory.klDiv_map_le` for `<$>`.

The theorems assume that every answer type `P.B a` and the intermediate result type `α` carry
discrete measurable spaces. Only the final output type `β` may carry an arbitrary measurable
space, for example a continuous one. Under these assumptions every program denotes a probability
measure. Total variation (`measureETVDist`) and the Rényi divergence (`InformationTheory.renyiDiv`,
in `ToMathlib/Probability/Divergence/Renyi.lean`) are other ways to compare the same output
measures. This file proves no relation between them and `klDiv`.

## Main definitions

* `PFunctor.FreeM.denoteKernel f`: the continuation `f : α → FreeM P β` as a kernel from `α` to
  `β`, for a discrete type `α`.

## Main statements

* `PFunctor.FreeM.denote_bind_eq_comp`: the denotation of `program >>= f` is the composition of
  `denoteKernel f` with the denotation of `program`.
* `PFunctor.FreeM.klDiv_denote_bind_le`: `klDiv` of `mx >>= f` and `my >>= f` is at most `klDiv`
  of `mx` and `my`.
* `PFunctor.FreeM.klDiv_denote_map_le`: the same for `g <$> mx` and `g <$> my`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory

universe u uA

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, u}} [∀ a, MeasurableSpace (P.B a)] [P.AnswerMeasure] {α β : Type u}
  [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]

/-! ### A continuation as a Markov kernel -/

/-- A continuation `f : α → FreeM P β` out of a discrete type `α`, read as the kernel that maps
`x` to the denotation of `f x`. Measurability holds by `Measurable.of_discrete` because the domain
`α` is discrete. The output type `β` may carry any measurable space, for example a continuous
one. It is a Markov kernel when the answer types are discrete
(`PFunctor.FreeM.isMarkovKernel_denoteKernel`). -/
noncomputable def denoteKernel (f : α → FreeM P β) : Kernel α β :=
  evalDistKernelOfDiscrete f

@[simp]
theorem denoteKernel_apply (f : α → FreeM P β) (x : α) :
    denoteKernel f x = denote (f x) := rfl

variable [∀ a, DiscreteMeasurableSpace (P.B a)]

/-- Over discrete answer types, `denoteKernel f` is a Markov kernel: every program denotes a
probability measure. -/
instance isMarkovKernel_denoteKernel (f : α → FreeM P β) :
    IsMarkovKernel (denoteKernel f) :=
  ⟨fun x => isProbabilityMeasure_denote (f x)⟩

/-- Binding a continuation is composing with its kernel. -/
theorem denote_bind_eq_comp (program : FreeM P α) (f : α → FreeM P β) :
    denote (program >>= f) = denoteKernel f ∘ₘ denote program :=
  denote_bind_of_discrete program f

/-- Mapping a function is pushing the denotation forward along it. -/
theorem denote_map (g : α → β) (program : FreeM P α) :
    denote (g <$> program) = (denote program).map g := by
  change denote (FreeM.map g program) = (denote program).map g
  exact denote_map_of_discrete program g

/-! ### Data processing -/

/-- **Data processing inequality** for program composition: running the same continuation on two
computations cannot increase the Kullback-Leibler divergence between them.

This is Mathlib's `InformationTheory.klDiv_comp_right_le`, applied to `denoteKernel`. -/
theorem klDiv_denote_bind_le (mx my : FreeM P α) (f : α → FreeM P β) :
    klDiv (denote (mx >>= f)) (denote (my >>= f)) ≤ klDiv (denote mx) (denote my) := by
  have := isProbabilityMeasure_denote (P := P) mx
  have := isProbabilityMeasure_denote (P := P) my
  rw [denote_bind_eq_comp, denote_bind_eq_comp]
  exact klDiv_comp_right_le _ _ (denoteKernel f)

/-- **Data processing inequality** for post-processing by a function: applying the same function
`g` to the outputs of two programs cannot increase the Kullback-Leibler divergence between them.

This is Mathlib's `InformationTheory.klDiv_map_le`. -/
theorem klDiv_denote_map_le (g : α → β) (mx my : FreeM P α) :
    klDiv (denote (g <$> mx)) (denote (g <$> my)) ≤ klDiv (denote mx) (denote my) := by
  have := isProbabilityMeasure_denote (P := P) mx
  have := isProbabilityMeasure_denote (P := P) my
  rw [denote_map, denote_map]
  exact klDiv_map_le _ _ Measurable.of_discrete

end PFunctor.FreeM
