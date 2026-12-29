/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.Schemes.Proximity.Adversary
public import VCVio.CryptoFoundations.HardnessAssumptions.DLog11
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.IndexedWeightedExecution

/-! # Proximity's two discrete-logarithm reductions

The good reduction programs bases as known multiples of the first generator and signs using
the first challenge point. The bad reduction samples its own signing secret and programs each
base as an independently masked affine function of the challenge. Both use the existing lazy
random-oracle cache, with no enumeration of slots. Explanations retain chronological positions,
including repeated hash and signing queries.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional

namespace Proximity.AGM

/-- The coefficient vector explaining the first signature point: the first coefficient vector of
the output in `G₁`, or empty when there is none. For a valid output, it evaluates to the first
signature point, and to zero when the output has no signature point (`Explained.evaluate_headD`). -/
@[expose] def coefficients {F Slot G₁ G₂ : Type} {dimension : ℕ}
    (out : Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂)) : List F :=
  (out.coefficients false).headD []

/-- The scalar-table program for the good reduction, before the shared cache is interpreted. -/
@[expose] def goodProgram {F Slot G₁ G₂ : Type} {dimension : ℕ} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    (A : Adversary F (Group G₁ G₂) Unit (Query F Slot dimension) Reply
      (Proximity.Message F Slot dimension)) (g X : G₁) (h Y : G₂) :
    OracleComp (unifSpec + (Index Slot dimension →ₒ F)) F :=
  (fun z =>
    let repr := evaluate (coefficients z.1) z.2.1
    repr.1 / (z.2.2 - repr.2)) <$>
  indexedWeightedExtractionProgram terms (fun out => out.value.data)
    (fun ρ : F => ρ • g) (fun _ ρ => ρ • X)
    (fun _ ρ => (ρ, (0 : F))) (fun _ ρ => ((0 : F), ρ)) [(1, 0)]
    (program A g h Y)

/-- The affine-table program for the bad reduction, using an independently chosen signing key. -/
@[expose] def badProgram {F Slot G₁ G₂ : Type} {dimension : ℕ} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    (A : Adversary F (Group G₁ G₂) Unit (Query F Slot dimension) Reply
      (Proximity.Message F Slot dimension)) (g X : G₁) (h : G₂) (κ : F) :
    OracleComp (unifSpec + (Index Slot dimension →ₒ (F × F))) F :=
  let point := fun r : F × F => r.1 • X + r.2 • g
  (fun z =>
    let repr := evaluate (coefficients z.1) z.2.1
    (repr.2 - z.2.2.2) / (z.2.2.1 - repr.1)) <$>
  indexedWeightedExtractionProgram terms (fun out => out.value.data)
    point (fun _ r => κ • point r) (fun _ _ => ((0 : F), (0 : F))) (fun _ => id) [(0, 0)]
    (program A g h (κ • h))

end Proximity.AGM

namespace Proximity

/-- Program uniform scalar bases and solve the nonzero verification-gap branch using the
first challenge point for signing. The second challenge point is the public key. -/
@[expose] def goodReduction {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) : DLog11.Adversary F G₁ G₂ :=
  fun g X h Y =>
    (simulateQ (Index Slot dimension →ₒ F).romImpl
      (AGM.goodProgram A.toAdversary g X h Y)).run' ∅

/-- Choose a signing key and independently mask every base using the first challenge point;
solve the zero-gap branch from the affine signing coefficients. -/
@[expose] def badReduction {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) : DLog11.Adversary F G₁ G₂ :=
  fun g X h _ => do
    let κ ← $ᵗ F
    (simulateQ (Index Slot dimension →ₒ (F × F)).romImpl
      (AGM.badProgram A.toAdversary g X h κ)).run' ∅

end Proximity
