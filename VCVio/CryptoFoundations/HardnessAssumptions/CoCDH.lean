/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Mathlib.Algebra.Module.Basic

/-! # Co-computational Diffie–Hellman problems

This file defines two forms of the co-CDH problem in a bilinear group with source groups `G₁` and
`G₂` and scalar field `F`. Both sample a uniform scalar `x` and an independent uniform point
`h : G₁`, and ask the adversary for `x • h`. They differ in what the adversary receives. The
Type 3 challenge supplies the common scalar multiple of the generators in both source groups,
`x • g₁` and `x • g₂`. The Type 2 challenge supplies only the second-source multiple `x • g₂`, with
a public map `ψ : G₂ → G₁` to the first source. The pairing is public in both forms. Each
experiment returns `true` when the adversary wins; the success probability is
`Pr[experiment = true]`, and the file defines no separate advantage.

The generic-group bounds for the two forms are `GroupModel.CoCDH.experiment_ofGeneric_le` and
`GroupModel.CoCDH.isoExperiment_ofGeneric_le`.

## Main definitions

* `CoCDH.Adversary`, `CoCDH.experiment`: the Type 3 co-CDH problem, as used for BLS signatures.
* `CoCDH.IsoAdversary`, `CoCDH.isoExperiment`: the Type 2 co-CDH problem with a map
  `ψ : G₂ → G₁`, as used for aggregate BLS signatures.

## References

* D. Boneh, B. Lynn, H. Shacham, *Short Signatures from the Weil Pairing*, ASIACRYPT 2001.
* D. Boneh, C. Gentry, B. Lynn, H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003.
-/

public section

open OracleComp OracleSpec

namespace CoCDH

/-- A Type 3 co-CDH adversary receives `g₁, g₂, x • g₁, x • g₂, h`: the generators, their
common scalar multiples, and a challenge point `h` in the first source group. It returns a point
in the first source group. -/
@[expose] def Adversary (_F G₁ G₂ : Type) := G₁ → G₂ → G₁ → G₂ → G₁ → ProbComp G₁

/-- The Type 3 co-CDH experiment of Boneh, Lynn and Shacham as used for BLS, in the form that
also gives `x • g₁`. It samples a uniform scalar `x : F` and an independent uniform point
`h : G₁`, gives the adversary `(g₁, g₂, x • g₁, x • g₂, h)`, and returns `true` when the
adversary's output `w : G₁` equals `x • h`. The pairing is public. Section 6.5 of
`docs/design/group-models.md` distinguishes this form from co-CDH with a map between the source
groups. -/
@[expose] def experiment {F G₁ G₂ : Type} [Field F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module F G₂]
    (g₁ : G₁) (g₂ : G₂) (A : Adversary F G₁ G₂) : ProbComp Bool := do
  let x ← $ᵗ F
  let h ← $ᵗ G₁
  let w ← A g₁ g₂ (x • g₁) (x • g₂) h
  return decide (w = x • h)

/-- A Type 2 co-CDH adversary receives `g₂, x • g₂, h`: the second-source generator, its scalar
multiple, and an independent challenge point `h` in the first source group. It returns a point
in the first source group. -/
@[expose] def IsoAdversary (_F G₁ G₂ : Type) := G₂ → G₂ → G₁ → ProbComp G₁

/-- The Type 2 co-CDH experiment of Boneh, Gentry, Lynn and Shacham (aggregate signatures,
EUROCRYPT 2003). It samples a uniform scalar `x : F` and an independent uniform point `h : G₁`,
gives the adversary `(g₂, x • g₂, h)`, and returns `true` when the adversary's output `w : G₁`
equals `x • h`. The map `ψ : G₂ → G₁` and the pairing are public system parameters: they are not
arguments of the experiment, and the adversary may capture them. -/
@[expose] def isoExperiment {F G₁ G₂ : Type} [Field F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module F G₂]
    (g₂ : G₂) (A : IsoAdversary F G₁ G₂) : ProbComp Bool := do
  let x ← $ᵗ F
  let h ← $ᵗ G₁
  let w ← A g₂ (x • g₂) h
  return decide (w = x • h)

end CoCDH
