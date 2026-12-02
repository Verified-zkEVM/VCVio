/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ToCslib.MeasureTheory.MeasurableSpace.Except
public import ToCslib.MeasureTheory.Measure.Option
public import ToMathlib.MeasureTheory.Measure.GiryMonad
public import VCVio.EvalDist.Kernel
public import PolyFun.PFunctor.Free.Measure.EvalDist
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn
public import VCVio.EvalDist.Defs.Measure.Core
public import Mathlib.Control.Monad.Writer

/-!
# Measure semantics for monads and transformer stacks

`ProbabilitySemantics m` is a measure semantics for `m` in which no computation fails or
diverges: it interprets each `mx : m α` as a Mathlib `Measure α` of total mass one. It extends
`EvalDistSemantics m` with that proof, and it is a structure passed as an argument, not a global
instance. Mathlib's `Measure` is not a Lean `Monad`: it needs a measurable space on each type,
and its bind needs a measurable continuation. This file keeps those measurable spaces and
measurability proofs as hypotheses where Mathlib requires them.

Over a `ProbabilitySemantics` of the base monad `m`, the transformer operations keep each effect
in the output type of the measure:

* an `OptionT` computation denotes a measure on `Option α`, which keeps the mass of `none`;
* an `ExceptT ε` computation denotes a measure on `Except ε α`;
* a `WriterT ω` computation denotes a measure on `α × ω`, the result together with the log;
* `ReaderT` and `StateT` computations denote Mathlib kernels, given a proof that the measure is
  measurable in the environment or initial state.

A proof then chooses how to read the measure it needs, for example `Measure.dropNone` to keep
only the successful outputs, `Measure.map Prod.fst` to drop a log or a final state, or the
measure of a measurable event.

## Main definitions

* `ProbabilitySemantics m`: a measure semantics for `m` with total mass one.
* `ProbabilitySemantics.freeM`: the semantics of `PFunctor.FreeM P` that answers each query with
  the distribution given by `P.AnswerMeasure`, for discrete answer types.
* `ProbabilitySemantics.optionT`, `ProbabilitySemantics.exceptT`, `ProbabilitySemantics.writerT`:
  the measures of `OptionT`, `ExceptT` and `WriterT` computations, with the effect kept in the
  output.
* `ProbabilitySemantics.readerTKernel`, `ProbabilitySemantics.stateTKernel`: the kernels of
  `ReaderT` and `StateT` computations. `ReaderT.evalDistKernel` and `StateT.evalDistKernel` in
  `VCVio.EvalDist.Kernel` build the same kernels from an `EvalDistSemantics` instance.

## Implementation notes

The transformer denotations in this file are definitions, not instances. A global instance
would silently choose an environment, an initial state or a way to treat failure. As definitions,
they keep each effect visible in the denotation until a proof chooses how to read it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u v uA

/-- A measure semantics for `m` in which every computation denotes a probability measure: no
computation fails or diverges. It extends `EvalDistSemantics m` with the proof of total mass one.

The measurable space on the output type is an instance argument `[MeasurableSpace α]` of
`denote`, chosen at each use, because it is semantic data and not structure carried by the Lean
type itself. -/
structure ProbabilitySemantics (m : Type u → Type v) extends EvalDistSemantics m where
  /-- The denotation of a total computation has mass one. -/
  isProbabilityMeasure : ∀ {α : Type u} [MeasurableSpace α] (computation : m α),
    IsProbabilityMeasure (denote computation)

namespace ProbabilitySemantics

variable {m : Type u → Type v} {α ε ω ρ σ : Type u}

/-- The semantics of `PFunctor.FreeM P` that answers each query with the distribution given by
`P.AnswerMeasure`, as computed by `PFunctor.FreeM.denote`. The answer types must be discrete,
which makes every denotation a probability measure. -/
noncomputable def freeM {P : PFunctor.{uA, u}} [∀ a, MeasurableSpace (P.B a)]
    [P.AnswerMeasure] [∀ a, DiscreteMeasurableSpace (P.B a)] :
    ProbabilitySemantics (PFunctor.FreeM P) where
  denote := PFunctor.FreeM.denote
  apply_univ_le_one := PFunctor.FreeM.denote_apply_univ_le_one
  isProbabilityMeasure := PFunctor.FreeM.isProbabilityMeasure_denote

variable (semantics : ProbabilitySemantics m)

/-- Under a `ProbabilitySemantics`, every denotation is a probability measure. -/
instance isProbabilityMeasure_denote [MeasurableSpace α] (computation : m α) :
    IsProbabilityMeasure (semantics.denote computation) :=
  semantics.isProbabilityMeasure computation

/-! ## Effect-preserving transformer denotations -/

/-- Denote an `OptionT` computation without erasing whether it returned `none`. -/
noncomputable def optionT [MeasurableSpace α] (computation : OptionT m α) :
    Measure (Option α) :=
  semantics.denote computation.run

instance isProbabilityMeasure_optionT [MeasurableSpace α] (computation : OptionT m α) :
    IsProbabilityMeasure (semantics.optionT computation) :=
  semantics.isProbabilityMeasure computation.run

/-- Denote an `ExceptT` computation without erasing its error value. -/
noncomputable def exceptT [MeasurableSpace ε] [MeasurableSpace α]
    (computation : ExceptT ε m α) : Measure (Except ε α) :=
  semantics.denote computation.run

instance isProbabilityMeasure_exceptT [MeasurableSpace ε] [MeasurableSpace α]
    (computation : ExceptT ε m α) :
    IsProbabilityMeasure (semantics.exceptT computation) :=
  semantics.isProbabilityMeasure computation.run

/-- Denote a `WriterT` computation together with its final log. -/
noncomputable def writerT [MeasurableSpace ω] [MeasurableSpace α]
    (computation : WriterT ω m α) : Measure (α × ω) :=
  semantics.denote computation.run

instance isProbabilityMeasure_writerT [MeasurableSpace ω] [MeasurableSpace α]
    (computation : WriterT ω m α) :
    IsProbabilityMeasure (semantics.writerT computation) :=
  semantics.isProbabilityMeasure computation.run

/-! ## Environment- and state-indexed kernels -/

/-- A reader computation is a kernel from environments to output distributions.

`hMeasurable` is the semantic well-formedness obligation: arbitrary Lean functions need not be
measurable. Keeping it as an argument is what permits continuous environments without making an
unsound blanket assumption. -/
noncomputable def readerTKernel [MeasurableSpace ρ] [MeasurableSpace α]
    (computation : ReaderT ρ m α)
    (hMeasurable : Measurable fun environment => semantics.denote (computation environment)) :
    Kernel ρ α :=
  ⟨fun environment => semantics.denote (computation environment), hMeasurable⟩

@[simp]
theorem readerTKernel_apply [MeasurableSpace ρ] [MeasurableSpace α]
    (computation : ReaderT ρ m α)
    (hMeasurable : Measurable fun environment => semantics.denote (computation environment))
    (environment : ρ) :
    semantics.readerTKernel computation hMeasurable environment =
      semantics.denote (computation environment) := rfl

instance isMarkovKernel_readerTKernel [MeasurableSpace ρ] [MeasurableSpace α]
    (computation : ReaderT ρ m α)
    (hMeasurable : Measurable fun environment => semantics.denote (computation environment)) :
    IsMarkovKernel (semantics.readerTKernel computation hMeasurable) where
  isProbabilityMeasure environment :=
    semantics.isProbabilityMeasure (computation environment)

/-- A state computation is a kernel from its initial state to its result and final state.

Fixing an initial state recovers the usual measure of a run, but the kernel is the compositional
object: it retains the state threaded to the next computation. -/
noncomputable def stateTKernel [MeasurableSpace σ] [MeasurableSpace α]
    (computation : StateT σ m α)
    (hMeasurable : Measurable fun state => semantics.denote (computation state)) :
    Kernel σ (α × σ) :=
  ⟨fun state => semantics.denote (computation state), hMeasurable⟩

@[simp]
theorem stateTKernel_apply [MeasurableSpace σ] [MeasurableSpace α]
    (computation : StateT σ m α)
    (hMeasurable : Measurable fun state => semantics.denote (computation state))
    (state : σ) :
    semantics.stateTKernel computation hMeasurable state =
      semantics.denote (computation state) := rfl

instance isMarkovKernel_stateTKernel [MeasurableSpace σ] [MeasurableSpace α]
    (computation : StateT σ m α)
    (hMeasurable : Measurable fun state => semantics.denote (computation state)) :
    IsMarkovKernel (semantics.stateTKernel computation hMeasurable) where
  isProbabilityMeasure state :=
    semantics.isProbabilityMeasure (computation state)

end ProbabilitySemantics
