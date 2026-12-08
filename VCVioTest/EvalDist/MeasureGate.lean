/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import VCVio

/-!
# The measure gate

Goal families about the output measure `𝒟[…]`, each closed by one terminal tactic, following the
conventions of `docs/agents/probability.md` (*Normal forms and the tactic contract*). The contract
it pins is that `simp` keeps the measure side in measure normal form: singleton, event and total
masses stay `𝒟[mx] s`, and integrals against `𝒟[mx]` keep their measure-theoretic normal form. The
Giry laws for `bind`/`map` stay out of default `simp`, and the integral form of a bind is an
intermediate, not a target.

The entries run on `ProbComp`, whose uniform answer measures are built in, and on
`OptionT ProbComp`, where failure is missing mass. The total-mass entries use `Fin 3` rather than
`Bool` because Mathlib's `simp` rewrites `(Set.univ : Set Bool)` to the literal `{false, true}`
before any `𝒟`-keyed lemma can see it.
-/

public section

open MeasureTheory OracleComp OracleSpec
open scoped ENNReal

namespace VCVioTest.MeasureGate

/-! ## Successful-output measure normalization

`simp` takes the successful-output part of a measure pushed through `some` back to the measure. This
fails if `Measure.dropNone_map_some` leaves the simp set. -/

example {α : Type} [MeasurableSpace α] (μ : Measure α) :
    (μ.map some).dropNone = μ := by simp

/-! ## Operational optional failure

`simp` empties the support of `failure` in `OptionT r` over any exactly attached monad. This fails
if `support_failure` leaves the simp set or `OptionT r` loses its `HasEvalSet.LawfulFailure`
instance. -/

example {r : Type → Type} [Monad r] [LawfulMonad r] [MonadAttach r]
    [ExactMonadAttach r] {α : Type} : support (failure : OptionT r α) = ∅ := by simp

/-! ## `ProbComp`

`simp` reaches the closed forms of `pure` and of a bind whose continuation ignores its input, and
leaves a dependent bind and its integral form alone. These fail if `evalDist_pure` or
`evalDist_bind_const` leaves the simp set, or if a Giry bind rule joins it. -/

example (x : Bool) : 𝒟[(pure x : ProbComp Bool)] = Measure.dirac x := by simp
example (x : Bool) : 𝒟[(pure x : ProbComp Bool)] {x} = 1 := by simp

example (mx : ProbComp (Fin 2)) (my : ProbComp (Fin 3)) (y : Fin 3) :
    𝒟[mx >>= fun _ => my] {y} = 𝒟[my] {y} := by simp
example (mx : ProbComp Bool) (my : ProbComp (Fin 3)) :
    𝒟[mx >>= fun _ => my] = 𝒟[mx] Set.univ • 𝒟[my] := by simp

/-- The Giry bind law is a `rw`/`exact` target, not a simp rule. -/
example (mx : ProbComp Bool) (f : Bool → ProbComp (Fin 3)) :
    𝒟[mx >>= f] = 𝒟[mx].bind fun x => 𝒟[f x] := by
  fail_if_success simp  -- by design: bind expansion is not default simp
  exact evalDist_bind_of_discrete mx f

/-- The integral form of a bind is an intermediate, not a target: `simp` neither produces nor
closes it. -/
example (mx : ProbComp Bool) (f : Bool → ProbComp (Fin 3)) (s : Set (Fin 3)) :
    𝒟[mx >>= f] s = ∫⁻ x, 𝒟[f x] s ∂𝒟[mx] := by
  fail_if_success simp  -- by design: the integral form is not a normal form
  rw [evalDist_bind_of_discrete,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]

/-! ## `OptionT ProbComp`: failure mass is visible -/

example (mx : OptionT ProbComp Bool) (my : OptionT ProbComp (Fin 3)) :
    𝒟[mx >>= fun _ => my] = 𝒟[mx] Set.univ • 𝒟[my] := by simp

/-! ## Repeated sampling

The total mass of `oa.replicate n` is the `n`-th power of the mass of `oa`, by both `simp` and
`grind`. This fails if `evalDist_replicate_apply_univ_of_discrete` loses `@[simp]` or `grind =`. -/

section repeatedSampling

local instance : MeasurableSpace (List Bool) := ⊤

/-- Repeated sampling computes its mass through Mathlib's measure bind. -/
example (oa : ProbComp Bool) (n : ℕ) :
    𝒟[oa.replicate n] Set.univ = (𝒟[oa] Set.univ) ^ n := by simp
example (oa : ProbComp Bool) (n : ℕ) :
    𝒟[oa.replicate n] Set.univ = (𝒟[oa] Set.univ) ^ n := by grind

end repeatedSampling

/-! ## Failure is missing mass -/

example : 𝒟[(failure : OptionT ProbComp Bool)] = 0 := by simp
example (mx : ProbComp (Fin 3)) (f : Fin 3 → ProbComp (Fin 2)) : 𝒟[mx >>= f] Set.univ = 1 := by
  simp

/-- A lossy computation that succeeds exactly on the `true` outcome of a fair coin. -/
def lossyCoin : OptionT ProbComp Bool := do
  let b ← $ᵗ Bool
  if b then pure true else failure

example : Pr{let x ← lossyCoin}[x = true] = 2⁻¹ := by
  rw [lossyCoin, prEvent_bind_eq_lintegral_of_discrete]
  simp [lintegral_fintype]
example : Pr{let x ← lossyCoin}[x = false] = 0 := by
  rw [lossyCoin, prEvent_bind_eq_lintegral_of_discrete]
  simp [lintegral_fintype]
example : Pr{let _ ← lossyCoin}[True] = 2⁻¹ := by
  rw [lossyCoin, prEvent_bind_eq_lintegral_of_discrete]
  simp [lintegral_fintype]
example : prFail lossyCoin = 2⁻¹ := by
  rw [lossyCoin, prFail_bind_eq_add_lintegral_of_discrete]
  simp [lintegral_fintype]
-- The only check that the failure mass of an `OptionT` computation, read from the optional
-- measure, is `prFail` on a computation that can actually fail.
example : evalDistWithFailure lossyCoin {none} = prFail lossyCoin :=
  evalDistWithFailure_none_eq_prFail lossyCoin

/-! ## A unit-test program

A coin and a die drawn independently. The point probability is the product of the two uniform
masses (the closed form `simp` reaches; merging `2⁻¹ * 6⁻¹` into `12⁻¹` is `ℝ≥0∞` arithmetic, not a
probability rule). -/

/-- A coin and a die, drawn independently. -/
def coinDie : ProbComp (Bool × Fin 6) := do
  let b ← $ᵗ Bool
  let d ← $ᵗ (Fin 6)
  pure (b, d)

example : Pr{let x ← coinDie}[x = (true, 0)] = 2⁻¹ * 6⁻¹ := by simp [coinDie, Finset.filter_eq']

end VCVioTest.MeasureGate
