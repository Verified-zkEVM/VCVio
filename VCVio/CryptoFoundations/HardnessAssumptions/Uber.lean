/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Computational and decisional uber problems

The uber assumption of Boneh, Boyen and Goh (2005), and Boyen's *The Uber-Assumption
Family* (2008), supplies group elements whose discrete logarithms are related by polynomials.
The experiments sample a uniform point `x : Fin n → F` and give the adversary the lists
`p x • g₁` for `p ∈ P`, `r x • g₂` for `r ∈ R` and `q x • e g₁ g₂` for `q ∈ Q`, where
`e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ` is the pairing and `p x` stands for `MvPolynomial.eval x p`. The
computational problem asks for `f x • e g₁ g₂`. The decisional problem asks the adversary to
tell `f x • e g₁ g₂` from `y • e g₁ g₂` for an independent uniform `y`.

For a Type 3 pairing, the independence condition requires the target polynomial to lie outside
the linear span of the supplied target polynomials and products of supplied source polynomials.
The pairing is public and may be captured by the adversary. These experiments themselves
impose neither the independence condition nor a resource restriction.

The adversary receives exactly the listed elements. The generators `g₁` and `g₂` are among them
only if `1 ∈ P` and `1 ∈ R`, unlike in `XDH`, which always supplies them.

The generic-group bounds at Type 3 are `Uber.computationalExperiment_ofGeneric_le` and
`Uber.advantage_ofGeneric_le`.

## Main definitions

* `Uber.ComputationalAdversary`, `Uber.computationalExperiment`: the computational uber problem.
* `Uber.DecisionalAdversary`, `Uber.realExperiment`, `Uber.randomExperiment`: the decisional
  uber problem with the real and the random challenge.
* `Uber.advantage`: `|Pr[real = true] - Pr[random = true]|`.

## References

* D. Boneh, X. Boyen, E.-J. Goh, *Hierarchical Identity Based Encryption with Constant Size
  Ciphertext*, EUROCRYPT 2005, ePrint 2005/015.
* X. Boyen, *The Uber-Assumption Family: A Unified Complexity Framework for Bilinear Groups*,
  Pairing 2008.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Uber

/-- A computational adversary receives the ordered lists in all three sorts and returns a
candidate target-group element. The public pairing may be captured in the adversary. -/
abbrev ComputationalAdversary (G₁ G₂ Gₜ : Type) :=
  List G₁ → List G₂ → List Gₜ → ProbComp Gₜ

/-- A decisional adversary receives the ordered lists and a target-sort challenge. -/
abbrev DecisionalAdversary (G₁ G₂ Gₜ : Type) :=
  List G₁ → List G₂ → List Gₜ → Gₜ → ProbComp Bool

/-- The computational uber experiment. It samples a uniform `x : Fin n → F`, gives the
adversary the lists `p x • g₁` for `p ∈ P`, `r x • g₂` for `r ∈ R` and `q x • e g₁ g₂` for
`q ∈ Q`, and returns `true` when the adversary's output equals `f x • e g₁ g₂`. The success
probability is `Pr[computationalExperiment e g₁ g₂ P R Q f A = true]`. -/
@[expose] def computationalExperiment {F G₁ G₂ Gₜ : Type} {n : ℕ} [Field F]
    [SampleableType (Fin n → F)]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (P R Q : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F)
    (A : ComputationalAdversary G₁ G₂ Gₜ) : ProbComp Bool := do
  let x ← $ᵗ (Fin n → F)
  let z ← A (P.map (fun p => MvPolynomial.eval x p • g₁))
    (R.map (fun p => MvPolynomial.eval x p • g₂))
    (Q.map (fun p => MvPolynomial.eval x p • e g₁ g₂))
  return decide (z = MvPolynomial.eval x f • e g₁ g₂)

/-- The real decisional uber experiment. It samples a uniform `x : Fin n → F`, gives the
adversary the three lists of `computationalExperiment` and the challenge `f x • e g₁ g₂`, and
returns the adversary's output bit. -/
@[expose] def realExperiment {F G₁ G₂ Gₜ : Type} {n : ℕ} [Field F]
    [SampleableType (Fin n → F)]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (P R Q : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F)
    (A : DecisionalAdversary G₁ G₂ Gₜ) : ProbComp Bool := do
  let x ← $ᵗ (Fin n → F)
  A (P.map (fun p => MvPolynomial.eval x p • g₁))
    (R.map (fun p => MvPolynomial.eval x p • g₂))
    (Q.map (fun p => MvPolynomial.eval x p • e g₁ g₂))
    (MvPolynomial.eval x f • e g₁ g₂)

/-- The random decisional uber experiment. It samples a uniform `x : Fin n → F` and an
independent uniform scalar `y : F`, gives the adversary the three lists of
`computationalExperiment` and the challenge `y • e g₁ g₂`, and returns the adversary's output
bit. -/
@[expose] def randomExperiment {F G₁ G₂ Gₜ : Type} {n : ℕ} [Field F]
    [SampleableType (Fin n → F)] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (P R Q : List (MvPolynomial (Fin n) F))
    (A : DecisionalAdversary G₁ G₂ Gₜ) : ProbComp Bool := do
  let x ← $ᵗ (Fin n → F)
  let y ← $ᵗ F
  A (P.map (fun p => MvPolynomial.eval x p • g₁))
    (R.map (fun p => MvPolynomial.eval x p • g₂))
    (Q.map (fun p => MvPolynomial.eval x p • e g₁ g₂)) (y • e g₁ g₂)

/-- The decisional uber advantage: the Boolean distance
`|Pr[realExperiment e g₁ g₂ P R Q f A = true] - Pr[randomExperiment e g₁ g₂ P R Q A = true]|`
between the real and random experiments. -/
@[expose] noncomputable def advantage {F G₁ G₂ Gₜ : Type} {n : ℕ} [Field F]
    [SampleableType (Fin n → F)] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (P R Q : List (MvPolynomial (Fin n) F)) (f : MvPolynomial (Fin n) F)
    (A : DecisionalAdversary G₁ G₂ Gₜ) : ℝ≥0∞ :=
  𝒟[realExperiment e g₁ g₂ P R Q f A].boolDist 𝒟[randomExperiment e g₁ g₂ P R Q A]

end Uber
