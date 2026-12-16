/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.ProgramLogic.Prob
public import VCVio.ProgramLogic.Unary.WP.Measure
public import PolyFun.Control.Monad.Algebra.Restrict
public import ToMathlib.Control.Monad.Algebra

/-!
# Probability-bounded weakest preconditions for measure semantics

This file restricts the expectation reading of `VCVio.ProgramLogic.Unary.WP.Measure` to
postconditions with values in `Prob`, the interval `[0, 1]` of `ℝ≥0∞`. For a monad `m` with a
lawful measure semantics, `wp mx post` is the integral of the values of `post : α → Prob` against
the output measure `𝒟[mx]`, as in the expectation reading. It lies in `[0, 1]` because `𝒟[mx]`
has total mass at most one. Enable the reading with `open scoped ExpectationWP.Probabilistic`.

## Main definitions

* `ExpectationWP.Probabilistic.algebra m`: the expectation algebra restricted to `Prob` with
  `MAlgOrdered.restrictIic`.
* `ExpectationWP.Probabilistic.instWP`: the probability-bounded reading, as a scoped
  `Std.WP.WPMonad` instance.
* `ExpectationWP.Probabilistic.wpInst`: the same reading as a `WP (m α)` instance.

## Main statements

* `ExpectationWP.Probabilistic.wp_val`: the value of `wp mx post` in `ℝ≥0∞` is the expectation of
  the values of `post`.
* `ExpectationWP.Probabilistic.wp_val_eq_lintegral`: for measurable values of `post`, it is
  `∫⁻ a, (post a).val ∂𝒟[mx]`.
* `ExpectationWP.Probabilistic.wp_const`: a constant `p` has weakest precondition `p` times the
  success mass of `mx`.
-/

public section

open MeasureTheory Std.WP
open scoped ENNReal

universe v

namespace ExpectationWP.Probabilistic

variable (m : Type → Type v) [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m]

attribute [local instance] ExpectationWP.Lower.instMAlgOrdered

omit [LawfulMonad m] in
/-- The expectation of the constant `1` is at most `1`, because the output measure has total
mass at most one. This is the bound that lets the algebra restrict to `Prob`. -/
theorem μ_one_le {α : Type} (mx : m α) :
    MAlgOrdered.μ (mx >>= fun _ ↦ pure (1 : ENNReal)) ≤ 1 := by
  let : MeasurableSpace α := MeasurableSpace.comap (fun _ : α ↦ (1 : ENNReal)) inferInstance
  simpa only [MAlgOrdered.toWP_wp] using
    Lower.wp_le_const mx measurable_const (Filter.Eventually.of_forall fun _ ↦ le_rfl)

/-- The expectation algebra restricted to `Prob`: it sends `mx : m Prob` to the integral of the
values of its output, which lies in `[0, 1]`. -/
@[expose, instance_reducible]
noncomputable def algebra : MAlgOrdered m Prob :=
  MAlgOrdered.restrictIic 1 (fun {_} mx ↦ μ_one_le m mx)

/-- The restricted expectation algebra `ExpectationWP.Probabilistic.algebra` as a scoped
instance. -/
noncomputable scoped instance (priority := 1100) instMAlgOrdered : MAlgOrdered m Prob :=
  algebra m

/-- The probability-bounded reading of `m`: `wp mx post` is the integral of the values of
`post : α → Prob` against the output measure `𝒟[mx]`, a value in `[0, 1]`. There is no exception
postcondition (`EStack⟨⟩`). -/
noncomputable scoped instance (priority := 1100) instWP : WPMonad m Prob EStack⟨⟩ :=
  MAlgOrdered.toWPMonad

/-- The bounded interpretation as a direct `WP` instance on programs, which outranks core's direct
instances for its concrete monads (`Id`, `Option`, `Except`, …) while the scope is open. -/
noncomputable scoped instance (priority := 1100) wpInst {α : Type} : WP (m α) α Prob EStack⟨⟩ :=
  (instWP m).toWP α

variable {m} {α : Type}

/-- The value in `ℝ≥0∞` of the probability-bounded weakest precondition is the expectation of the
values of `post`. -/
@[simp]
theorem wp_val (mx : m α) (post : α → Prob) (epost : EStack⟨⟩) :
    (wp mx post epost).val =
      MAlgOrdered.μ (mx >>= fun a ↦ pure (post a).val) := by
  rw [MAlgOrdered.toWPMonad_wp]
  change (MAlgOrdered.μ (Subtype.val <$> (mx >>= fun a ↦ pure (post a))) : ENNReal) = _
  simp only [map_bind, map_pure]
  rfl

/-- Pointwise bounded assertion comparisons are understood by generalized congruence. -/
@[gcongr low]
theorem wp_mono (mx : m α) {f g : α → Prob} (hfg : ∀ a, f a ≤ g a) (epost : EStack⟨⟩) :
    wp mx f epost ≤ wp mx g epost := by
  simpa only [MAlgOrdered.toWPMonad_wp] using MAlgOrdered.μ_bind_pure_mono (l := Prob) mx hfg

/-- The value of `wp mx post` is the integral of the identity against the output measure of
`(fun a ↦ (post a).val) <$> mx`. This form needs no measurable space on `α`. -/
theorem wp_val_eq_lintegral_map (mx : m α) (post : α → Prob) :
    (wp mx post (Lean.Order.bot : EStack⟨⟩)).val = ∫⁻ y, y ∂𝒟[(fun a ↦ (post a).val) <$> mx] := by
  rw [wp_val, bind_pure_comp]
  exact Lower.μ_eq_lintegral _

variable [MeasurableSpace α]

/-- When the values of `post` are measurable, the value of `wp mx post` is their integral against
the output measure. -/
theorem wp_val_eq_lintegral (mx : m α) (post : α → Prob)
    (hpost : Measurable fun a ↦ (post a).val) :
    (wp mx post (Lean.Order.bot : EStack⟨⟩)).val = ∫⁻ a, (post a).val ∂𝒟[mx] := by
  rw [wp_val, ← Lower.wp_eq_lintegral mx _ hpost, MAlgOrdered.toWP_wp]

/-- A constant postcondition `p` has weakest precondition `p` times the success mass of `mx`. -/
theorem wp_const (mx : m α) (p : Prob) :
    (wp mx (fun _ ↦ p) (Lean.Order.bot : EStack⟨⟩)).val = p.val * 𝒟[mx] Set.univ := by
  rw [wp_val_eq_lintegral mx _ measurable_const, lintegral_const]

end ExpectationWP.Probabilistic
