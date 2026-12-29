/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman

/-! # External Diffie–Hellman

XDH is DDH in the first source group `G₁` of a Type 3 bilinear group, with the second generator
`g₂` and the pairing public. The adversary receives `g₁, a • g₁, b • g₁, T, g₂` for uniform
scalars `a, b`, where `T` is either `(a * b) • g₁` or `c • g₁` for an independent uniform `c`, and
guesses which. The name external Diffie–Hellman follows the literature of Ballard, Green,
de Medeiros and Monrose, and Boneh, Boyen and Shacham. `XDH₂` in `SXDH.lean` is the same problem
in the second source group.

These experiments define the distinguishing problem. They impose no hardness or resource
assumption: an adversary may close over the public pairing and other system parameters. The
generic-group bound is `XDH.advantage_ofGeneric_le`.

## Main definitions

* `XDH.Adversary`: a distinguisher for a tuple in `G₁` together with `g₂`.
* `XDH.realExperiment`, `XDH.randomExperiment`: the experiments with `T = (a * b) • g₁` and
  with `T = c • g₁`.
* `XDH.advantage`: `|Pr[real = true] - Pr[random = true]|`.

## References

* L. Ballard, M. Green, B. de Medeiros, F. Monrose, *Correlation-Resistant Storage via
  Keyword-Searchable Encryption*, ePrint 2005/417.
* D. Boneh, X. Boyen, H. Shacham, *Short Group Signatures*, CRYPTO 2004.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace XDH

/-- An XDH adversary receives `g₁, a • g₁, b • g₁, T, g₂`. The scalar field is a phantom
parameter; the public pairing can be captured by the adversary. -/
@[expose] def Adversary (_F G₁ G₂ : Type) := G₁ → G₁ → G₁ → G₁ → G₂ → ProbComp Bool

/-- The real XDH experiment. It samples independent uniform scalars `a, b : F`, gives the
adversary `(g₁, a • g₁, b • g₁, (a * b) • g₁, g₂)`, a Diffie–Hellman tuple in the first source
group with the public second-source generator, and returns the adversary's output bit. -/
@[expose] def realExperiment {F G₁ G₂ : Type} [Field F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁]
    (g₁ : G₁) (g₂ : G₂) (A : Adversary F G₁ G₂) : ProbComp Bool := do
  let a ← $ᵗ F
  let b ← $ᵗ F
  A g₁ (a • g₁) (b • g₁) ((a * b) • g₁) g₂

/-- The random XDH experiment. It samples independent uniform scalars `a, b, c : F`, gives the
adversary `(g₁, a • g₁, b • g₁, c • g₁, g₂)`, and returns the adversary's output bit. -/
@[expose] def randomExperiment {F G₁ G₂ : Type} [Field F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁]
    (g₁ : G₁) (g₂ : G₂) (A : Adversary F G₁ G₂) : ProbComp Bool := do
  let a ← $ᵗ F
  let b ← $ᵗ F
  let c ← $ᵗ F
  A g₁ (a • g₁) (b • g₁) (c • g₁) g₂

/-- The XDH advantage: the Boolean distance
`|Pr[realExperiment g₁ g₂ A = true] - Pr[randomExperiment g₁ g₂ A = true]|`. -/
@[expose] noncomputable def advantage {F G₁ G₂ : Type} [Field F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁]
    (g₁ : G₁) (g₂ : G₂) (A : Adversary F G₁ G₂) : ℝ≥0∞ :=
  𝒟[realExperiment g₁ g₂ A].boolDist 𝒟[randomExperiment g₁ g₂ A]

end XDH
