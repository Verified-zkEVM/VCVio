/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Control.Monad.Algebra
public import ToMathlib.Control.Except
public import ToMathlib.Control.OptionT
public import ToMathlib.Control.StateT
public import ToMathlib.Control.WriterT
public import VCVio.ProgramLogic.Unary.WP.Measure
public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import PolyFun.Control.Monad.Algebra.WP
public import PolyFun.Control.Monad.WriterT.WP
public import PolyFun.Control.Do.Spec
public import PolyFun.PFunctor.Free.Measure.WP

/-!
# Expectation weakest preconditions for oracle computations

This file defines the expectation reading of `OracleComp spec`, called the lower reading. Each
query is answered by a sample from the answer measure that `[OracleSpec.AnswerMeasure spec]`
assigns to it, and `wp oa post` is the expected value of the postcondition `post : α → ℝ≥0∞` over
the outputs of `oa`. For a measurable `post` this is `∫⁻ x, post x ∂𝒟[oa]`
(`ExpectationWP.Lower.wp_eq_lintegral`). A core triple `⦃ r ⦄ oa ⦃ post ⦄` in this reading states
the lower bound `r ≤ wp oa post` on the expectation. Enable the reading with
`open scoped OracleComp.Lower`.

The other weakest-precondition readings of `OracleComp spec` are:

* `OracleComp.Probabilistic.instWP_prob`: the same expectation, for postconditions with values in
  `Prob`, the interval `[0, 1]`;
* `OracleComp.Necessary.instWP`: `Prop`-valued, `wp oa post` holds when `post` holds at every
  possible output of `oa`.

The second half of the file computes `wp` for programs in `StateT`, `OptionT`, `ExceptT`,
`ReaderT` and `WriterT` over `OracleComp spec`.

## Main definitions

* `OracleComp.ProgramLogic.instMAlgOrdered`: the expectation algebra, which sends a computation
  `oa : OracleComp spec ℝ≥0∞` to the expected value of its output.
* `OracleComp.ProgramLogic.μ oa`: that expected value.
* `OracleComp.Lower.instWP`: the lower reading, as a scoped `Std.WP.WPMonad` instance.

## Main statements

* `OracleComp.Lower.instWP_eq_expectationWPMonad`: the lower reading equals PolyFun's
  `PFunctor.FreeM.expectationWPMonad`, which integrates against the answer measure one query at a
  time.
* `OracleComp.Lower.wp_StateT_bind`, `OracleComp.Lower.wp_OptionT_bind`,
  `OracleComp.Lower.wp_ExceptT_bind`, `OracleComp.Lower.wp_ReaderT_bind`,
  `OracleComp.Lower.WriterT.wp_bind`: the weakest precondition of `x >>= f` in each transformer is
  that of `x` for the postcondition given by the weakest precondition of `f`.
* `OracleComp.Lower.wp_OptionT_failure`, `OracleComp.Lower.wp_ExceptT_throw`: failure and a
  thrown error take the value that the exception postcondition assigns to them.

## Implementation notes

The instance is `ExpectationWP.Lower.instWP` of `VCVio.ProgramLogic.Unary.WP.Measure` for the
monad `OracleComp spec`, built on PolyFun's expectation algebra `ExpectationWP.algebra`. PolyFun
also supplies the step from an ordered algebra to a weakest-precondition reading, and the lattice
instances. This reading depends on the answer measures. The possible outputs `support oa` and the
`Prop`-valued reading `OracleComp.Necessary.instWP` do not.
-/

@[expose] public section

open ENNReal MeasureTheory
open Std.WP
open scoped WriterT.MonoidWP

universe u v

namespace OracleComp.ProgramLogic

variable {ι : Type u} {spec : OracleSpec ι}
variable [OracleSpec.AnswerMeasure spec]
variable {α β : Type}

/-! ## The expectation algebra -/

/-- The expectation algebra of `OracleComp spec`: it sends `oa : OracleComp spec ℝ≥0∞` to the
expected value of its output, with each query answered according to its answer measure. -/
noncomputable instance instMAlgOrdered : MAlgOrdered (OracleComp spec) ℝ≥0∞ :=
  ExpectationWP.algebra (OracleComp spec)

/-- The expected value of the output of `oa : OracleComp spec ℝ≥0∞` under the answer measures of
`spec`. -/
noncomputable def μ (oa : OracleComp spec ℝ≥0∞) : ℝ≥0∞ :=
  MAlgOrdered.μ oa

end OracleComp.ProgramLogic

namespace OracleComp.Lower

/-! ## `Std.WP.WP` instance for `OracleComp` -/

variable {ι : Type u} {spec : OracleSpec ι}
variable [OracleSpec.AnswerMeasure spec]
variable {α β : Type}

/-- The lower reading of `OracleComp spec`: `wp oa post` is the expected value of
`post : α → ℝ≥0∞` over the outputs of `oa`, with each query answered according to its answer
measure. A triple `⦃ r ⦄ oa ⦃ post ⦄` states `r ≤ wp oa post`. There is no exception
postcondition (`EStack⟨⟩`). Enable with `open scoped OracleComp.Lower`. -/
noncomputable scoped instance instWP :
    Std.WP.WPMonad (OracleComp spec) ℝ≥0∞ EStack⟨⟩ :=
  ExpectationWP.Lower.instWP (OracleComp spec)

/-- The lower reading, defined from the output measure `𝒟[oa]`, equals PolyFun's
`PFunctor.FreeM.expectationWPMonad` for the answer measures of `spec`. That reading computes the
expectation on the query tree, integrating against the answer measure of each query in turn.
Answer types carry the discrete σ-algebra. -/
theorem instWP_eq_expectationWPMonad : instWP (spec := spec) =
    @PFunctor.FreeM.expectationWPMonad spec.toPFunctor (fun _ => ⊤)
      OracleSpec.AnswerMeasure.toMeasure := by
  let : ∀ a, MeasurableSpace (spec.toPFunctor.B a) := fun _ => ⊤
  let : ∀ a, DiscreteMeasurableSpace (spec.toPFunctor.B a) := fun _ =>
    inferInstanceAs (@DiscreteMeasurableSpace _ ⊤)
  exact ExpectationWP.toWPMonad_algebra_freeM (P := spec.toPFunctor)

open Lean.Order

/-! ## `StateT (OracleComp spec)` WP normalization -/

@[simp]
theorem wp_StateT_bind {σ : Type} (x : StateT σ (OracleComp spec) α)
    (f : α → StateT σ (OracleComp spec) β) (post : β → σ → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (StateT.bind x f) post epost =
      fun s => Std.WP.wp x (fun a s' => Std.WP.wp (f a) post epost s')
        epost s := by
  funext s
  simp only [StateT.wp_apply_eq, ← StateT.monad_bind_def, StateT.run_bind,
    ExactWPMonad.wp_bind]

theorem wp_StateT_bind' {σ : Type} (x : StateT σ (OracleComp spec) α)
    (f : α → StateT σ (OracleComp spec) β) (post : β → σ → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (x >>= f) post epost =
      fun s => Std.WP.wp x (fun a s' => Std.WP.wp (f a) post epost s')
        epost s :=
  wp_StateT_bind x f post epost

theorem wp_StateT_pure {σ : Type} (x : α) (post : α → σ → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (pure x : StateT σ (OracleComp spec) α) post epost =
      fun s => post x s := by
  funext s
  rw [StateT.wp_apply_eq]
  exact ExactWPMonad.wp_pure (m := OracleComp spec) (Pred := ℝ≥0∞) (epost := epost) (x, s)
    (fun p : α × σ => post p.1 p.2)

theorem wp_StateT_get {σ : Type} (post : σ → σ → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (MonadStateOf.get : StateT σ (OracleComp spec) σ) post epost =
      fun s => post s s := by
  funext s
  rw [StateT.wp_apply_eq]
  exact ExactWPMonad.wp_pure (m := OracleComp spec) (Pred := ℝ≥0∞) (epost := epost) (s, s)
    (fun p : σ × σ => post p.1 p.2)

@[simp]
theorem wp_StateT_set {σ : Type} (s' : σ) (post : PUnit → σ → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (MonadStateOf.set s' : StateT σ (OracleComp spec) PUnit) post
      epost = fun _ => post ⟨⟩ s' := by
  funext s
  rw [StateT.wp_apply_eq]
  exact ExactWPMonad.wp_pure (m := OracleComp spec) (Pred := ℝ≥0∞)
      (epost := epost) (PUnit.unit, s')
    (fun p : PUnit × σ => post p.1 p.2)

theorem wp_StateT_modifyGet {σ : Type} (f : σ → α × σ) (post : α → σ → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (MonadStateOf.modifyGet f : StateT σ (OracleComp spec) α) post
      epost = fun s => post (f s).1 (f s).2 := by
  funext s
  rw [StateT.wp_apply_eq]
  exact ExactWPMonad.wp_pure (m := OracleComp spec) (Pred := ℝ≥0∞) (epost := epost) (f s)
    (fun p : α × σ => post p.1 p.2)

@[simp]
theorem wp_StateT_monadLift {σ : Type} (oa : OracleComp spec α)
    (post : α → σ → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (MonadLift.monadLift oa : StateT σ (OracleComp spec) α) post
      epost = fun s => Std.WP.wp oa (fun a => post a s) epost := by
  funext s
  simp only [StateT.wp_apply_eq, StateT.run_core_monadLift,
    ExactWPMonad.wp_bind, ExactWPMonad.wp_pure]

/-! ## `OptionT (OracleComp spec)` WP normalization -/

theorem wp_OptionT_bind (x : OptionT (OracleComp spec) α)
    (f : α → OptionT (OracleComp spec) β) (post : β → ℝ≥0∞)
    (epost : EStack⟨Unit → ℝ≥0∞⟩) :
    Std.WP.wp (x >>= f) post epost =
      Std.WP.wp x (fun a => Std.WP.wp (f a) post epost) epost :=
  ExactWPMonad.wp_bind x f post epost

theorem wp_OptionT_pure (x : α) (post : α → ℝ≥0∞)
    (epost : EStack⟨Unit → ℝ≥0∞⟩) :
    Std.WP.wp (pure x : OptionT (OracleComp spec) α) post epost = post x :=
  (OptionT.wp_apply_eq _ _ _).trans <| ExactWPMonad.wp_pure (m := OracleComp spec) (Pred := ℝ≥0∞) (epost := epost.snd)
    (some x) (Lean.Order.pushOption post epost.fst)

theorem wp_OptionT_failure (post : α → ℝ≥0∞)
    (epost : EStack⟨Unit → ℝ≥0∞⟩) :
    Std.WP.wp (failure : OptionT (OracleComp spec) α) post epost = epost.fst () :=
  (OptionT.wp_apply_eq _ _ _).trans <| ExactWPMonad.wp_pure (m := OracleComp spec) (Pred := ℝ≥0∞) (epost := epost.snd)
    none (Lean.Order.pushOption post epost.fst)

theorem wp_OptionT_monadLift (oa : OracleComp spec α) (post : α → ℝ≥0∞)
    (epost : EStack⟨Unit → ℝ≥0∞⟩) :
    Std.WP.wp (MonadLift.monadLift oa : OptionT (OracleComp spec) α) post epost =
      Std.WP.wp oa post Lean.Order.bot := by
  simp only [OptionT.wp_apply_eq, OptionT.run_core_monadLift,
    ExactWPMonad.wp_bind, ExactWPMonad.wp_pure, Lean.Order.pushOption]

theorem wp_OptionT_lift (oa : OracleComp spec α) (post : α → ℝ≥0∞)
    (epost : EStack⟨Unit → ℝ≥0∞⟩) :
    Std.WP.wp (OptionT.lift oa : OptionT (OracleComp spec) α) post epost =
      Std.WP.wp oa post Lean.Order.bot :=
  wp_OptionT_monadLift oa post epost

theorem wp_OptionT_liftM (oa : OracleComp spec α) (post : α → ℝ≥0∞)
    (epost : EStack⟨Unit → ℝ≥0∞⟩) :
    Std.WP.wp (liftM oa : OptionT (OracleComp spec) α) post epost =
      Std.WP.wp oa post Lean.Order.bot :=
  wp_OptionT_monadLift oa post epost

/-- `OptionT.mk mx` runs `mx`; an absent result takes the exception postcondition. -/
theorem wp_OptionT_mk (mx : OracleComp spec (Option α)) (post : α → ℝ≥0∞)
    (epost : EStack⟨Unit → ℝ≥0∞⟩) :
    Std.WP.wp (OptionT.mk mx) post epost =
      Std.WP.wp mx (fun o => o.elim (epost.fst ()) post) epost.snd := by
  rw [OptionT.wp_apply_eq]
  congr 1
  funext o
  cases o <;> rfl

theorem wp_OptionT_map (f : α → β) (x : OptionT (OracleComp spec) α)
    (post : β → ℝ≥0∞) (epost : EStack⟨Unit → ℝ≥0∞⟩) :
    Std.WP.wp (f <$> x) post epost = Std.WP.wp x (fun a => post (f a)) epost :=
  ExactWPMonad.wp_map f x post epost

/-! ## `ExceptT (OracleComp spec)` WP normalization -/

theorem wp_ExceptT_bind {ε : Type} (x : ExceptT ε (OracleComp spec) α)
    (f : α → ExceptT ε (OracleComp spec) β) (post : β → ℝ≥0∞)
    (epost : EStack⟨ε → ℝ≥0∞⟩) :
    Std.WP.wp (x >>= f) post epost =
      Std.WP.wp x (fun a => Std.WP.wp (f a) post epost) epost :=
  ExactWPMonad.wp_bind x f post epost

theorem wp_ExceptT_pure {ε : Type} (x : α) (post : α → ℝ≥0∞)
    (epost : EStack⟨ε → ℝ≥0∞⟩) :
    Std.WP.wp (pure x : ExceptT ε (OracleComp spec) α) post epost = post x :=
  (ExceptT.wp_apply_eq _ _ _).trans <| ExactWPMonad.wp_pure (m := OracleComp spec) (Pred := ℝ≥0∞) (epost := epost.snd)
    (Except.ok x) (Lean.Order.pushExcept post epost.fst)

theorem wp_ExceptT_throw {ε : Type} (e : ε) (post : α → ℝ≥0∞)
    (epost : EStack⟨ε → ℝ≥0∞⟩) :
    Std.WP.wp (throw e : ExceptT ε (OracleComp spec) α) post epost = epost.fst e :=
  (ExceptT.wp_apply_eq _ _ _).trans <| ExactWPMonad.wp_pure (m := OracleComp spec) (Pred := ℝ≥0∞) (epost := epost.snd)
    (Except.error e) (Lean.Order.pushExcept post epost.fst)

theorem wp_ExceptT_monadLift {ε : Type} (oa : OracleComp spec α) (post : α → ℝ≥0∞)
    (epost : EStack⟨ε → ℝ≥0∞⟩) :
    Std.WP.wp (MonadLift.monadLift oa : ExceptT ε (OracleComp spec) α) post epost =
      Std.WP.wp oa post Lean.Order.bot := by
  simp only [ExceptT.wp_apply_eq, ExceptT.run_core_monadLift,
    ExactWPMonad.wp_map, Lean.Order.pushExcept]

/-! ## `ReaderT (OracleComp spec)` WP normalization -/

theorem wp_ReaderT_bind {ρ : Type} (x : ReaderT ρ (OracleComp spec) α)
    (f : α → ReaderT ρ (OracleComp spec) β) (post : β → ρ → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (x >>= f) post epost =
      fun r => Std.WP.wp x (fun a r' => Std.WP.wp (f a) post epost r')
        epost r := by
  funext r
  simp only [ReaderT.wp_apply_eq, ReaderT.run_bind,
    ExactWPMonad.wp_bind]

theorem wp_ReaderT_pure {ρ : Type} (x : α) (post : α → ρ → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (pure x : ReaderT ρ (OracleComp spec) α) post epost =
      fun r => post x r :=
  funext fun r => (ReaderT.wp_apply_eq _ _ _ _).trans <| ExactWPMonad.wp_pure
      (m := OracleComp spec) (Pred := ℝ≥0∞) (epost := epost)
    x (fun a => post a r)

@[simp]
theorem wp_ReaderT_read {ρ : Type} (post : ρ → ρ → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (MonadReaderOf.read : ReaderT ρ (OracleComp spec) ρ) post epost =
      fun r => post r r :=
  funext fun r => (ReaderT.wp_apply_eq _ _ _ _).trans <| ExactWPMonad.wp_pure
      (m := OracleComp spec) (Pred := ℝ≥0∞) (epost := epost)
    r (fun a => post a r)

end OracleComp.Lower

namespace OracleComp.Lower

variable {ι : Type u} {spec : OracleSpec ι}
variable [OracleSpec.AnswerMeasure spec]
variable {α β : Type}

namespace WriterT

theorem wp_bind {ω : Type} [Monoid ω] (x : _root_.WriterT ω (OracleComp spec) α)
    (f : α → _root_.WriterT ω (OracleComp spec) β) (post : β → ω → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (x >>= f) post epost =
      fun w => Std.WP.wp x
        (fun a w' => Std.WP.wp (f a) post epost w') epost w :=
  ExactWPMonad.wp_bind x f post epost

theorem wp_pure {ω : Type} [Monoid ω] (x : α) (post : α → ω → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (pure x : _root_.WriterT ω (OracleComp spec) α) post epost =
      fun w => post x w :=
  ExactWPMonad.wp_pure (m := _root_.WriterT ω (OracleComp spec)) x post epost

@[simp]
theorem wp_tell {ω : Type} [Monoid ω] (out : ω) (post : PUnit → ω → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (MonadWriter.tell out : _root_.WriterT ω (OracleComp spec) PUnit) post
      epost = fun w => post ⟨⟩ (w * out) := by
  funext w
  simp only [_root_.WriterT.wp_apply_eq,
    _root_.WriterT.run_tell, ExactWPMonad.wp_pure]

@[simp]
theorem wp_monadLift {ω : Type} [Monoid ω] (oa : OracleComp spec α)
    (post : α → ω → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (MonadLift.monadLift oa : _root_.WriterT ω (OracleComp spec) α) post
      epost = fun w => Std.WP.wp oa (fun a => post a w) epost := by
  funext w
  simp only [_root_.WriterT.wp_apply_eq,
    _root_.WriterT.run_core_monadLift, ExactWPMonad.wp_map, mul_one]

theorem wp_map {ω : Type} [Monoid ω] (f : α → β)
    (x : _root_.WriterT ω (OracleComp spec) α) (post : β → ω → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (f <$> x) post epost =
      Std.WP.wp x (fun a w => post (f a) w) epost :=
  ExactWPMonad.wp_map f x post epost

end WriterT

end OracleComp.Lower
