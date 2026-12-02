/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.EvalDist.Defs.Measure.Core
public import PolyFun.Control.Monad.Algebra.WP
public import PolyFun.Control.Monad.Measure.Expectation

/-!
# Expectation weakest preconditions for measure semantics

This file defines the expectation reading of a monad `m` with a lawful measure semantics
(`EvalDistSemantics m` and `LawfulEvalDistSemantics m`). In this reading, `wp mx post` is the
integral of the postcondition `post : α → ℝ≥0∞` against the output measure `𝒟[mx]`. The measure
`𝒟[mx]` has total mass at most one, and the missing mass is the probability that `mx` fails or
does not terminate. Failure contributes zero, and the integral is not divided by the success mass:
a constant postcondition `c` has weakest precondition `c * 𝒟[mx] Set.univ`
(`ExpectationWP.Lower.wp_const`). A core triple `⦃ r ⦄ mx ⦃ post ⦄` states `r ≤ wp mx post`. Enable
the reading with `open scoped ExpectationWP.Lower`. It needs neither uniform sampling nor
losslessness. For oracle computations it is `OracleComp.Lower.instWP`.

The reading comes from PolyFun's expectation algebra `ExpectationWP.algebra` (in
`PolyFun.Control.Monad.Measure.Expectation`), which sends `mx : m ℝ≥0∞` to `∫⁻ x, x ∂𝒟[mx]`.

## Main definitions

* `ExpectationWP.Lower.instMAlgOrdered`: the expectation algebra, as a scoped instance.
* `ExpectationWP.Lower.instWP`: the expectation reading, as a scoped `Std.WP.WPMonad` instance.
* `ExpectationWP.Lower.wpInst`: the same reading as a `WP (m α)` instance, which takes priority
  over core's direct instances for concrete monads while the scope is open.

## Main statements

* `ExpectationWP.Lower.wp_eq_lintegral`: for measurable `post`, `wp mx post` is
  `∫⁻ x, post x ∂𝒟[mx]`.
* `ExpectationWP.Lower.wp_eq_lintegral_map`: with no measurable space on `α`, `wp mx post` is the
  integral of the identity against the output measure of `post <$> mx`.
* `ExpectationWP.Lower.wp_const`: a constant `c` has weakest precondition `c * 𝒟[mx] Set.univ`.
* `ExpectationWP.Lower.wp_iSup`: monotone convergence for weakest preconditions.
* `ExpectationWP.Lower.wp_le_const`: a postcondition bounded by `c` almost everywhere has weakest
  precondition at most `c`.

## Implementation notes

`ExpectationWP.Lower.wp_eq_lintegral` uses the measurable space chosen on the output type and needs
a measurable postcondition. `ExpectationWP.Lower.wp_eq_lintegral_map` avoids both by mapping the
outputs to their values in `ℝ≥0∞` first. Continuous effects require their own measurable program
interface rather than a blanket lawful interpretation of arbitrary bind continuations.
-/

public section

open MeasureTheory Std.WP
open scoped ENNReal

universe v

namespace ExpectationWP

variable (m : Type → Type v) [Monad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]

namespace Lower

/-- The expectation algebra as a scoped instance: it sends `mx : m ℝ≥0∞` to
`∫⁻ x, x ∂𝒟[mx]`. -/
noncomputable scoped instance (priority := 1100) instMAlgOrdered : MAlgOrdered m ENNReal :=
  algebra m

/-- The expectation reading of `m`: `wp mx post` is the integral of `post : α → ℝ≥0∞` against
the output measure `𝒟[mx]`, and a triple `⦃ r ⦄ mx ⦃ post ⦄` states `r ≤ wp mx post`. There is no
exception postcondition (`EStack⟨⟩`).

Opening this scope selects this reading, with values in `ℝ≥0∞`, over core instances whose values
are `Prop`. -/
noncomputable scoped instance (priority := 1100) instWP [LawfulMonad m] :
    Std.WP.WPMonad m ENNReal EStack⟨⟩ :=
  MAlgOrdered.toWPMonad

/-- The expectation reading as a `WP (m α)` instance. While the scope is open, it takes priority
over core's direct `WP` instances for concrete monads. -/
noncomputable scoped instance (priority := 1100) wpInst {α : Type} :
    WP (m α) α ENNReal EStack⟨⟩ :=
  MAlgOrdered.toWP α

variable {m} {α : Type}

/-- The expectation algebra sends `mx : m ℝ≥0∞` to the integral of its output value. -/
@[simp]
theorem μ_eq_lintegral (mx : m ENNReal) :
    MAlgOrdered.μ mx = ∫⁻ x, x ∂𝒟[mx] := rfl

/-- The weakest precondition of `post` is the integral of the identity against the output measure
of `post <$> mx`. This form needs no measurable space on `α`. -/
theorem wp_eq_lintegral_map [LawfulMonad m] (mx : m α) (post : α → ENNReal) :
    wp mx post Lean.Order.bot = ∫⁻ y, y ∂𝒟[post <$> mx] := by
  change MAlgOrdered.μ (mx >>= fun a => pure (post a)) = _
  rw [bind_pure_comp]
  exact μ_eq_lintegral _

/-- Pointwise comparison of postconditions is understood by generalized congruence. -/
@[gcongr low]
theorem wp_mono (mx : m α) {f g : α → ENNReal} (hfg : ∀ x, f x ≤ g x) :
    wp mx f Lean.Order.bot ≤ wp mx g Lean.Order.bot := MAlgOrdered.μ_bind_pure_mono mx hfg

variable [MeasurableSpace α]

/-- The weakest precondition of a measurable postcondition is its integral against the output
measure. -/
theorem wp_eq_lintegral (mx : m α) (post : α → ENNReal) (hpost : Measurable post) :
    wp mx post Lean.Order.bot = ∫⁻ x, post x ∂𝒟[mx] := by
  have hf : Measurable (fun x ↦ 𝒟[(pure (post x) : m ENNReal)]) := by
    simpa only [evalDist_pure, Function.comp_def] using Measure.measurable_dirac.comp hpost
  change MAlgOrdered.μ (mx >>= fun x ↦ pure (post x)) = _
  rw [μ_eq_lintegral,
    lintegral_evalDist_bind mx (fun x ↦ pure (post x)) hf (g := fun y ↦ y) measurable_id]
  simp

/-- A constant postcondition `c` has weakest precondition `c` times the success mass of `mx`. -/
@[simp]
theorem wp_const (mx : m α) (c : ENNReal) (epost : EStack⟨⟩ := Lean.Order.bot) :
    wp mx (fun _ ↦ c) epost = c * 𝒟[mx] Set.univ := by
  change wp mx (fun _ ↦ c) Lean.Order.bot = _
  rw [wp_eq_lintegral mx _ measurable_const, lintegral_const]

/-- Expectation is additive in measurable postconditions. -/
theorem wp_add (mx : m α) (f g : α → ENNReal) (hf : Measurable f) (hg : Measurable g) :
    wp mx (fun x ↦ f x + g x) Lean.Order.bot = wp mx f Lean.Order.bot + wp mx g Lean.Order.bot := by
  rw [wp_eq_lintegral mx (fun x ↦ f x + g x) (hf.add hg), wp_eq_lintegral mx _ hf,
    wp_eq_lintegral mx _ hg, lintegral_add_left hf]

/-- Scaling a measurable postcondition scales its expectation. -/
theorem wp_const_mul (mx : m α) (c : ENNReal) (f : α → ENNReal) (hf : Measurable f) :
    wp mx (fun x ↦ c * f x) Lean.Order.bot = c * wp mx f Lean.Order.bot := by
  rw [wp_eq_lintegral mx (fun x ↦ c * f x) (measurable_const.mul hf), wp_eq_lintegral mx _ hf,
    lintegral_const_mul c hf]

/-- Finite sums of measurable postconditions commute with their expectation. -/
theorem wp_finsetSum {κ : Type*} (mx : m α) (s : Finset κ) (f : κ → α → ENNReal)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    wp mx (fun x ↦ ∑ i ∈ s, f i x) Lean.Order.bot = ∑ i ∈ s, wp mx (f i) Lean.Order.bot := by
  rw [wp_eq_lintegral mx _ (Finset.measurable_sum s hf), lintegral_finsetSum s hf]
  exact Finset.sum_congr rfl fun i hi ↦ (wp_eq_lintegral mx _ (hf i hi)).symm

/-- Almost-everywhere comparison is sufficient for measurable quantitative assertions. -/
theorem wp_mono_ae (mx : m α) {f g : α → ENNReal} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ᵐ x ∂𝒟[mx], f x ≤ g x) : wp mx f Lean.Order.bot ≤ wp mx g Lean.Order.bot := by
  rw [wp_eq_lintegral mx _ hf, wp_eq_lintegral mx _ hg]
  exact lintegral_mono_ae hfg

/-- Monotone convergence for measurable quantitative weakest preconditions. -/
theorem wp_iSup (mx : m α) (f : ℕ → α → ENNReal) (hf : Monotone f)
    (hmeas : ∀ n, Measurable (f n)) :
    wp mx (fun x ↦ ⨆ n, f n x) Lean.Order.bot = ⨆ n, wp mx (f n) Lean.Order.bot := by
  rw [wp_eq_lintegral mx _ (Measurable.iSup hmeas), lintegral_iSup hmeas hf]
  simp only [wp_eq_lintegral mx _ (hmeas _)]

/-- Bounding a measurable postcondition almost everywhere retains the success mass. -/
theorem wp_le_mul_mass (mx : m α) {post : α → ENNReal} {c : ENNReal}
    (hmeas : Measurable post) (hpost : ∀ᵐ x ∂𝒟[mx], post x ≤ c) :
    wp mx post Lean.Order.bot ≤ c * 𝒟[mx] Set.univ := by
  rw [wp_eq_lintegral mx _ hmeas]
  exact (lintegral_mono_ae hpost).trans_eq (lintegral_const c)

/-- A subprobability expectation of a bounded measurable postcondition is bounded. -/
theorem wp_le_const (mx : m α) {post : α → ENNReal} {c : ENNReal}
    (hmeas : Measurable post) (hpost : ∀ᵐ x ∂𝒟[mx], post x ≤ c) :
    wp mx post Lean.Order.bot ≤ c :=
  (wp_le_mul_mass mx hmeas hpost).trans <| by
    exact (mul_le_mul' le_rfl (evalDist_apply_univ_le_one mx)).trans_eq (mul_one c)

/-- An almost-everywhere bound `f ≤ c + g` gives `wp mx f ≤ c * 𝒟[mx] Set.univ + wp mx g`. The
constant is scaled by the success mass, which is below one when `mx` fails with positive
probability. -/
theorem wp_le_const_mul_mass_add (mx : m α) {f g : α → ENNReal} {c : ENNReal}
    (hf : Measurable f) (hg : Measurable g) (hfg : ∀ᵐ x ∂𝒟[mx], f x ≤ c + g x) :
    wp mx f Lean.Order.bot ≤ c * 𝒟[mx] Set.univ + wp mx g Lean.Order.bot := by
  rw [wp_eq_lintegral mx _ hf, wp_eq_lintegral mx _ hg]
  exact (lintegral_mono_ae hfg).trans_eq <| by
    rw [lintegral_add_left measurable_const, lintegral_const]

end Lower
end ExpectationWP
