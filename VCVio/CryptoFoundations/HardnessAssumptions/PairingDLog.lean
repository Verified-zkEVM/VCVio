/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Mathlib.Algebra.Module.Basic

/-!
# The two-source powers discrete-logarithm problem

The `(q₁, q₂)`-DLog problem of Bauer, Fuchsbauer and Loss asks for the common exponent from its
powers in both source groups of a pairing group. The adversary receives `x ^ i • g₁` for
`i ≤ q₁` and `x ^ j • g₂` for `j ≤ q₂`, and must return `x`. The pairing is public: the
adversary needs no oracle for it. `DLog11` is the case `q₁ = q₂ = 1`.

The generic-group bounds are `PairingDLog.experiment_ofGeneric_le`, with a separate append budget
for each of the two source groups and the target group, and
`PairingDLog.experiment_ofGeneric_le_of_total`, with one budget for all group operations.

## Main definitions

* `PairingDLog.Adversary F G₁ G₂ q₁ q₂`: a solver that receives the powers in both groups and
  returns a scalar.
* `PairingDLog.experiment`: the `(q₁, q₂)`-DLog experiment.

## References

* B. Bauer, G. Fuchsbauer, J. Loss, *A classification of computational assumptions in the
  algebraic group model*, CRYPTO 2020, ePrint 2020/859.
-/

public section

open OracleComp OracleSpec

namespace PairingDLog

/-- An adversary receives the powers through `q₁` and `q₂` in the two source groups
and returns a scalar guess for their common exponent. -/
@[expose] def Adversary (F G₁ G₂ : Type) (q₁ q₂ : ℕ) :=
  (Fin (q₁ + 1) → G₁) → (Fin (q₂ + 1) → G₂) → ProbComp F

/-- The `(q₁, q₂)`-DLog experiment. It samples a uniform exponent `x : F`, gives the
adversary the powers `x ^ i • g₁` for `i ≤ q₁` and `x ^ j • g₂` for `j ≤ q₂`, and returns `true`
when the adversary's guess equals `x`. The success probability is
`Pr[experiment g₁ g₂ A = true]`. The pairing is public: the adversary needs no oracle for
it. -/
@[expose] def experiment {F G₁ G₂ : Type} [Semiring F] [SampleableType F] [DecidableEq F]
    [AddCommMonoid G₁] [Module F G₁] [AddCommMonoid G₂] [Module F G₂]
    {q₁ q₂ : ℕ} (g₁ : G₁) (g₂ : G₂) (A : Adversary F G₁ G₂ q₁ q₂) : ProbComp Bool := do
  let x ← $ᵗ F
  let c ← A (fun i => x ^ (i : ℕ) • g₁) (fun j => x ^ (j : ℕ) • g₂)
  return decide (c = x)

end PairingDLog
