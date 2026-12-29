/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Control.Monad.Measure.SemanticsVia
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Measure.GiryMonad
public import ToCslib.Probability.Kernel.Subprobability

/-!
# Kernel-valued evaluation semantics

A single computation `mx : m α` denotes a measure `𝒟[mx]`. This file treats a family of
computations `f : ρ → m α`, indexed by an input `r : ρ`, as a Mathlib kernel from `ρ` to `α`:
the kernel sends `r` to `𝒟[f r]`. A kernel must be measurable in its input: the family defines
a kernel exactly when `fun r => 𝒟[f r]` is measurable. On a discrete input type every
family is measurable.

The kernel is a subprobability kernel, since each `𝒟[f r]` has total mass at most one. When each
`𝒟[f r]` is a probability measure, the kernel is a Markov kernel. Monad bind becomes kernel
composition: `𝒟[mx >>= f]` is `𝒟[mx]` bound with the kernel of `f`, and the kernel of
`fun r => f r >>= g` is the kernel of `g` composed with the kernel of `f`. These forms let a proof
use Mathlib's kernel API for sequential composition.

## Main definitions

* `evalDistKernel f hf`: the kernel `r ↦ 𝒟[f r]`, given a proof `hf` that it is measurable.
* `evalDistKernelOfDiscrete f`: the same kernel on a discrete input type, with no measurability
  proof.
* `SemanticsVia.evalDistKernel`: the kernel of a family under a bundled semantics `SemanticsVia m`
  in place of the `EvalDistSemantics` instance.
* `ReaderT.evalDistKernel`: a reader computation as a kernel from environments to outputs.
* `StateT.evalDistKernel`: a state computation as a kernel from the initial state to pairs of a
  result and a final state.

## Main statements

* `evalDist_bind_eq_comp`: `𝒟[mx >>= f]` is `Measure.bind 𝒟[mx] (evalDistKernel f hf)`.
* `evalDistKernel_bind`: the kernel of `fun r => f r >>= g` is
  `evalDistKernel g hg ∘ₖ evalDistKernel f hf`.
* `isMarkovKernel_evalDistKernel`: the kernel of a family of probability measures is Markov.
* `StateT.evalDistKernel_bind`: the kernel of a stateful bind is the composition of the two
  kernels, where the continuation receives the result and the final state of the first step.
* `StateT.evalDist_run'`: discarding the final state takes the first marginal of the output
  measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

universe u v w

variable {m : Type u → Type v} {α β : Type u}

section

variable {ρ : Type w}

/-- The kernel `r ↦ 𝒟[f r]` of a family of computations `f : ρ → m α`. The proof `hf` that
this map is measurable is what makes it a kernel. Use it to state bind as kernel composition
(`evalDist_bind_eq_comp`, `evalDistKernel_bind`) and to apply Mathlib's kernel lemmas to
families of computations. -/
noncomputable def evalDistKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (f : ρ → m α)
    (hf : Measurable fun r => 𝒟[f r]) : Kernel ρ α :=
  ⟨fun r => 𝒟[f r], hf⟩

/-- The kernel `r ↦ 𝒟[f r]` on a discrete input type `ρ`, where every family of computations is
measurable and no proof is needed. -/
noncomputable def evalDistKernelOfDiscrete [EvalDistSemantics m]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace α]
    (f : ρ → m α) : Kernel ρ α :=
  evalDistKernel f Measurable.of_discrete

@[simp]
theorem evalDistKernel_apply [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (f : ρ → m α)
    (hf : Measurable fun r => 𝒟[f r]) (r : ρ) :
    evalDistKernel f hf r = 𝒟[f r] := rfl

@[simp]
theorem evalDistKernelOfDiscrete_apply [EvalDistSemantics m]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace α]
    (f : ρ → m α) (r : ρ) :
    evalDistKernelOfDiscrete f r = 𝒟[f r] := rfl

instance evalDistKernel.instIsSubprobabilityKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (f : ρ → m α)
    (hf : Measurable fun r => 𝒟[f r]) :
    IsSubprobabilityKernel (evalDistKernel f hf) :=
  ⟨fun r => evalDist_apply_univ_le_one (f r)⟩

instance evalDistKernelOfDiscrete.instIsSubprobabilityKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace α]
    (f : ρ → m α) : IsSubprobabilityKernel (evalDistKernelOfDiscrete f) :=
  ⟨fun r => evalDist_apply_univ_le_one (f r)⟩

/-- A lossless computation family denotes a Markov kernel. -/
theorem isMarkovKernel_evalDistKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (f : ρ → m α)
    (hf : Measurable fun r => 𝒟[f r])
    (hProbability : ∀ r, IsProbabilityMeasure 𝒟[f r]) :
    IsMarkovKernel (evalDistKernel f hf) :=
  ⟨hProbability⟩

instance evalDistKernel.instIsMarkovKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (f : ρ → m α)
    (hf : Measurable fun r ↦ 𝒟[f r]) [∀ r, IsProbabilityMeasure 𝒟[f r]] :
    IsMarkovKernel (evalDistKernel f hf) :=
  isMarkovKernel_evalDistKernel f hf fun _ ↦ inferInstance

instance evalDistKernelOfDiscrete.instIsMarkovKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace α]
    (f : ρ → m α) [∀ r, IsProbabilityMeasure 𝒟[f r]] :
    IsMarkovKernel (evalDistKernelOfDiscrete f) :=
  inferInstanceAs (IsMarkovKernel (evalDistKernel f Measurable.of_discrete))

/-- Monad bind is composition of a measure with the continuation kernel. -/
theorem evalDist_bind_eq_comp [Monad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    [MeasurableSpace α] [MeasurableSpace β] (mx : m α) (f : α → m β)
    (hf : Measurable fun x => 𝒟[f x]) :
    𝒟[mx >>= f] = Measure.bind 𝒟[mx] (evalDistKernel f hf) :=
  evalDist_bind mx f hf

/-- Discrete-domain specialization of `evalDist_bind_eq_comp`. -/
theorem evalDist_bind_eq_comp_of_discrete [Monad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] (mx : m α) (f : α → m β) :
    𝒟[mx >>= f] = Measure.bind 𝒟[mx] (evalDistKernelOfDiscrete f) :=
  evalDist_bind_of_discrete mx f

/-- Composing measurable families of computation measures gives a measurable family. -/
@[fun_prop]
theorem measurable_evalDist_bind [Monad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] [MeasurableSpace ρ] [MeasurableSpace α]
    [MeasurableSpace β] (f : ρ → m α) (g : α → m β)
    (hf : Measurable fun r ↦ 𝒟[f r]) (hg : Measurable fun a ↦ 𝒟[g a]) :
    Measurable fun r ↦ 𝒟[f r >>= g] := by
  simp only [evalDist_bind _ _ hg]
  exact (Measure.measurable_bind' hg).comp hf

/-- A composed computation family denotes Mathlib's composition of its kernels. -/
theorem evalDistKernel_bind [Monad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] [MeasurableSpace β]
    (f : ρ → m α) (g : α → m β)
    (hf : Measurable fun r ↦ 𝒟[f r]) (hg : Measurable fun a ↦ 𝒟[g a]) :
    evalDistKernel (fun r ↦ f r >>= g) (measurable_evalDist_bind f g hf hg) =
      evalDistKernel g hg ∘ₖ evalDistKernel f hf := by
  ext r : 1
  exact evalDist_bind (f r) g hg

namespace SemanticsVia

variable [Monad m]

/-- The kernel `r ↦ sem.evalDist (f r)` of a family of computations under the bundled semantics
`sem : SemanticsVia m`, given a proof `hf` that this map is measurable. -/
noncomputable def evalDistKernel (sem : SemanticsVia m)
    [MeasurableSpace ρ] [MeasurableSpace α] (f : ρ → m α)
    (hf : Measurable fun r => sem.evalDist (f r)) : Kernel ρ α :=
  ⟨fun r => sem.evalDist (f r), hf⟩

@[simp]
theorem evalDistKernel_apply (sem : SemanticsVia m)
    [MeasurableSpace ρ] [MeasurableSpace α] (f : ρ → m α)
    (hf : Measurable fun r => sem.evalDist (f r)) (r : ρ) :
    sem.evalDistKernel f hf r = sem.evalDist (f r) := rfl

instance evalDistKernel.instIsSubprobabilityKernel (sem : SemanticsVia m)
    [MeasurableSpace ρ] [MeasurableSpace α] (f : ρ → m α)
    (hf : Measurable fun r => sem.evalDist (f r)) :
    IsSubprobabilityKernel (sem.evalDistKernel f hf) :=
  ⟨fun r => sem.evalDist_apply_univ_le_one (f r)⟩

/-- A bundled family with lossless output measures denotes a Markov kernel. -/
instance evalDistKernel.instIsMarkovKernel (sem : SemanticsVia m)
    [MeasurableSpace ρ] [MeasurableSpace α] (f : ρ → m α)
    (hf : Measurable fun r ↦ sem.evalDist (f r))
    [∀ r, IsProbabilityMeasure (sem.evalDist (f r))] :
    IsMarkovKernel (sem.evalDistKernel f hf) where
  isProbabilityMeasure r := inferInstanceAs (IsProbabilityMeasure (sem.evalDist (f r)))

end SemanticsVia

end

namespace ReaderT

variable {ρ : Type u}

/-- A reader computation denotes a kernel from environments to output distributions. -/
noncomputable def evalDistKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (mx : ReaderT ρ m α)
    (hMeasurable : Measurable fun environment => 𝒟[mx environment]) : Kernel ρ α :=
  _root_.evalDistKernel mx hMeasurable

/-- Discrete environments discharge the reader kernel's measurability obligation. -/
noncomputable def evalDistKernelOfDiscrete [EvalDistSemantics m]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace α]
    (mx : ReaderT ρ m α) : Kernel ρ α :=
  _root_.evalDistKernelOfDiscrete mx

@[simp]
theorem evalDistKernel_apply [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (mx : ReaderT ρ m α)
    (hMeasurable : Measurable fun environment => 𝒟[mx environment]) (environment : ρ) :
    ReaderT.evalDistKernel mx hMeasurable environment = 𝒟[mx environment] := rfl

@[simp]
theorem evalDistKernelOfDiscrete_apply [EvalDistSemantics m]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace α]
    (mx : ReaderT ρ m α) (environment : ρ) :
    ReaderT.evalDistKernelOfDiscrete mx environment = 𝒟[mx environment] := rfl

instance evalDistKernel.instIsSubprobabilityKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (mx : ReaderT ρ m α)
    (hMeasurable : Measurable fun environment => 𝒟[mx environment]) :
    IsSubprobabilityKernel (ReaderT.evalDistKernel mx hMeasurable) :=
  ⟨fun environment => evalDist_apply_univ_le_one (mx environment)⟩

instance evalDistKernelOfDiscrete.instIsSubprobabilityKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace α]
    (mx : ReaderT ρ m α) : IsSubprobabilityKernel (ReaderT.evalDistKernelOfDiscrete mx) :=
  inferInstanceAs (IsSubprobabilityKernel (_root_.evalDistKernelOfDiscrete mx))

instance evalDistKernel.instIsMarkovKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (mx : ReaderT ρ m α)
    (hMeasurable : Measurable fun environment ↦ 𝒟[mx environment])
    [∀ environment, IsProbabilityMeasure 𝒟[mx environment]] :
    IsMarkovKernel (ReaderT.evalDistKernel mx hMeasurable) :=
  inferInstanceAs (IsMarkovKernel (_root_.evalDistKernel mx hMeasurable))

instance evalDistKernelOfDiscrete.instIsMarkovKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace α]
    (mx : ReaderT ρ m α) [∀ environment, IsProbabilityMeasure 𝒟[mx environment]] :
    IsMarkovKernel (ReaderT.evalDistKernelOfDiscrete mx) :=
  inferInstanceAs (IsMarkovKernel (_root_.evalDistKernelOfDiscrete mx))

/-- A lossless reader computation denotes a Markov kernel. -/
theorem isMarkovKernel_evalDistKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (mx : ReaderT ρ m α)
    (hMeasurable : Measurable fun environment => 𝒟[mx environment])
    (hProbability : ∀ environment, IsProbabilityMeasure 𝒟[mx environment]) :
    IsMarkovKernel (ReaderT.evalDistKernel mx hMeasurable) :=
  _root_.isMarkovKernel_evalDistKernel mx hMeasurable hProbability

end ReaderT

namespace StateT

variable {ρ : Type u}

/-- A state computation denotes a kernel from initial state to result and final state. -/
noncomputable def evalDistKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (mx : StateT ρ m α)
    (hMeasurable : Measurable fun state => 𝒟[mx state]) : Kernel ρ (α × ρ) :=
  _root_.evalDistKernel mx hMeasurable

/-- Discrete states discharge the state kernel's measurability obligation. -/
noncomputable def evalDistKernelOfDiscrete [EvalDistSemantics m]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace α]
    (mx : StateT ρ m α) : Kernel ρ (α × ρ) :=
  _root_.evalDistKernelOfDiscrete mx

@[simp]
theorem evalDistKernel_apply [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (mx : StateT ρ m α)
    (hMeasurable : Measurable fun state => 𝒟[mx state]) (state : ρ) :
    StateT.evalDistKernel mx hMeasurable state = 𝒟[mx state] := rfl

@[simp]
theorem evalDistKernelOfDiscrete_apply [EvalDistSemantics m]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace α]
    (mx : StateT ρ m α) (state : ρ) :
    StateT.evalDistKernelOfDiscrete mx state = 𝒟[mx state] := rfl

instance evalDistKernel.instIsSubprobabilityKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (mx : StateT ρ m α)
    (hMeasurable : Measurable fun state => 𝒟[mx state]) :
    IsSubprobabilityKernel (StateT.evalDistKernel mx hMeasurable) :=
  ⟨fun state => evalDist_apply_univ_le_one (mx state)⟩

instance evalDistKernelOfDiscrete.instIsSubprobabilityKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace α]
    (mx : StateT ρ m α) : IsSubprobabilityKernel (StateT.evalDistKernelOfDiscrete mx) :=
  inferInstanceAs (IsSubprobabilityKernel (_root_.evalDistKernelOfDiscrete mx))

instance evalDistKernel.instIsMarkovKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (mx : StateT ρ m α)
    (hMeasurable : Measurable fun state ↦ 𝒟[mx state])
    [∀ state, IsProbabilityMeasure 𝒟[mx state]] :
    IsMarkovKernel (StateT.evalDistKernel mx hMeasurable) :=
  inferInstanceAs (IsMarkovKernel (_root_.evalDistKernel mx hMeasurable))

instance evalDistKernelOfDiscrete.instIsMarkovKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace α]
    (mx : StateT ρ m α) [∀ state, IsProbabilityMeasure 𝒟[mx state]] :
    IsMarkovKernel (StateT.evalDistKernelOfDiscrete mx) :=
  inferInstanceAs (IsMarkovKernel (_root_.evalDistKernelOfDiscrete mx))

/-- A lossless state computation denotes a Markov kernel. -/
theorem isMarkovKernel_evalDistKernel [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] (mx : StateT ρ m α)
    (hMeasurable : Measurable fun state => 𝒟[mx state])
    (hProbability : ∀ state, IsProbabilityMeasure 𝒟[mx state]) :
    IsMarkovKernel (StateT.evalDistKernel mx hMeasurable) :=
  _root_.isMarkovKernel_evalDistKernel mx hMeasurable hProbability

/-- Stateful bind composes the joint output-state kernel with a continuation on that pair.
The continuation receives the final state produced by the first computation. -/
theorem evalDistKernel_bind [Monad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α] [MeasurableSpace β]
    (mx : StateT ρ m α) (f : α → StateT ρ m β)
    (hmx : Measurable fun state ↦ 𝒟[mx state])
    (hf : Measurable fun p : α × ρ ↦ 𝒟[f p.1 p.2]) :
    StateT.evalDistKernel (mx >>= f)
        (_root_.measurable_evalDist_bind mx (fun p : α × ρ ↦ f p.1 p.2) hmx hf) =
      _root_.evalDistKernel (fun p : α × ρ ↦ f p.1 p.2) hf ∘ₖ
        StateT.evalDistKernel mx hmx := by
  ext state : 1
  exact _root_.evalDist_bind (mx state) (fun p ↦ f p.1 p.2) hf

/-- Discarding the final state maps its denotation along the first projection. -/
@[simp↓, grind =]
theorem evalDist_run' [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] [MeasurableSpace ρ] [MeasurableSpace α]
    (mx : StateT ρ m α) (state : ρ) :
    𝒟[mx.run' state] = (𝒟[mx state]).fst := by
  rw [StateT.run'_eq, StateT.run, _root_.evalDist_map _ measurable_fst]
  rfl

/-- Discarding the final state is the first marginal of the state kernel. -/
theorem evalDist_run'_eq_fst [Functor m] [EvalDistSemantics m]
    [MeasurableSpace ρ] [MeasurableSpace α]
    (mx : StateT ρ m α) (hMeasurable : Measurable fun state => 𝒟[mx state])
    (state : ρ)
    (hMap : 𝒟[Prod.fst <$> mx state] = (𝒟[mx state]).map Prod.fst) :
    𝒟[mx.run' state] = (StateT.evalDistKernel mx hMeasurable).fst state := by
  rw [StateT.run', hMap, Kernel.fst_apply, StateT.evalDistKernel_apply]

end StateT
