/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman

/-! # Symmetric external Diffie–Hellman

SXDH is XDH in both source groups of a Type 3 bilinear group, in the terminology of
Ballard, Green, de Medeiros and Monrose, and Boneh, Boyen and Shacham.
The namespace `XDH₂` defines the second-source problem: DDH in `G₂`, with the first
source generator and the pairing public. Together with `XDH` this gives the two
constituent distinguishing problems of SXDH.

The adversary receives `g₂, a • g₂, b • g₂, T, g₁` for uniform scalars `a, b`, where `T` is
either `(a * b) • g₂` or `c • g₂` for an independent uniform `c`, and guesses which.

These experiments impose no hardness or resource assumption: an adversary may close
over the public pairing and other system parameters. The generic-group bound is
`XDH₂.advantage_ofGeneric_le`.

## Main definitions

* `XDH₂.Adversary`: a distinguisher for a tuple in `G₂` together with `g₁`.
* `XDH₂.realExperiment`, `XDH₂.randomExperiment`: the experiments with `T = (a * b) • g₂` and
  with `T = c • g₂`.
* `XDH₂.advantage`: `|Pr[real = true] - Pr[random = true]|`.

## References

* L. Ballard, M. Green, B. de Medeiros, F. Monrose, *Correlation-Resistant Storage via
  Keyword-Searchable Encryption*, ePrint 2005/417.
* D. Boneh, X. Boyen, H. Shacham, *Short Group Signatures*, CRYPTO 2004.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace XDH₂

/-- An XDH₂ adversary receives `g₂, a • g₂, b • g₂, T, g₁`. The scalar field is a phantom
parameter; the public pairing can be captured by the adversary. -/
@[expose] def Adversary (_F G₁ G₂ : Type) := G₂ → G₂ → G₂ → G₂ → G₁ → ProbComp Bool

/-- The real XDH₂ experiment. It samples independent uniform scalars `a, b : F`, gives the
adversary `(g₂, a • g₂, b • g₂, (a * b) • g₂, g₁)`, a Diffie–Hellman tuple in the second source
group with the public first-source generator, and returns the adversary's output bit. -/
@[expose] def realExperiment {F G₁ G₂ : Type} [Field F] [SampleableType F]
    [AddCommGroup G₂] [Module F G₂]
    (g₂ : G₂) (g₁ : G₁) (A : Adversary F G₁ G₂) : ProbComp Bool := do
  let a ← $ᵗ F
  let b ← $ᵗ F
  A g₂ (a • g₂) (b • g₂) ((a * b) • g₂) g₁

/-- The random XDH₂ experiment. It samples independent uniform scalars `a, b, c : F`, gives the
adversary `(g₂, a • g₂, b • g₂, c • g₂, g₁)`, and returns the adversary's output bit. -/
@[expose] def randomExperiment {F G₁ G₂ : Type} [Field F] [SampleableType F]
    [AddCommGroup G₂] [Module F G₂]
    (g₂ : G₂) (g₁ : G₁) (A : Adversary F G₁ G₂) : ProbComp Bool := do
  let a ← $ᵗ F
  let b ← $ᵗ F
  let c ← $ᵗ F
  A g₂ (a • g₂) (b • g₂) (c • g₂) g₁

/-- The XDH₂ advantage: the Boolean distance
`|Pr[realExperiment g₂ g₁ A = true] - Pr[randomExperiment g₂ g₁ A = true]|`. -/
@[expose] noncomputable def advantage {F G₁ G₂ : Type} [Field F] [SampleableType F]
    [AddCommGroup G₂] [Module F G₂]
    (g₂ : G₂) (g₁ : G₁) (A : Adversary F G₁ G₂) : ℝ≥0∞ :=
  𝒟[realExperiment g₂ g₁ A].boolDist 𝒟[randomExperiment g₂ g₁ A]

end XDH₂
