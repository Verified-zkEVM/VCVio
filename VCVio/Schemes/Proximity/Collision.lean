/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.Schemes.Proximity.Reductions
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.Extraction
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.Weights
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.WeightedLabels

/-! # Collision events of proximity signatures

`AGM.FreshCollision` is the source's event: a fresh forged vector that equals the combination of
all signed vectors that its explanation uses. It compares vectors only. Slots and constant bases
do not enter it, so at dimension zero every fresh forgery is one, and with no signing replies it
means that the forged vector is zero.

`AGM.FreshAffineCollision` is the narrower event the security proof needs: the same comparison
base by base, constant bases included, so the coefficients on the forged slot sum to one and
other slots cancel. It implies `FreshCollision`, and it cannot occur when the forged slot was
signed at most once. A fresh forgery outside it has a nonzero gap vector.

Neither event requires the forgery to verify, and neither is a rejection rule. Unlike a collision
of random-oracle outputs, an adversary can choose such a relation deliberately.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional

namespace Proximity

/-- The coefficient of an optional-coordinate base in a message's hash. -/
@[expose] def coordinateWeight {F Slot : Type} [Zero F] [One F] [DecidableEq Slot]
    {dimension : ℕ} (i : Index Slot dimension) (msg : Message F Slot dimension) : F :=
  if i.2 = msg.2 then (match i.1 with | none => 1 | some k => msg.1 k) else 0

namespace AGM

/-- The vector represented by the signing-reply coefficients. The generator and hash replies
contribute zero; the coefficient at every signing occurrence stays in its original position. -/
@[expose] def signingVector {F Slot : Type} [Semiring F] {dimension : ℕ}
    (coeff : List F)
    (tr : List (Index Slot dimension ⊕ Proximity.Message F Slot dimension)) :
    Fin dimension → F :=
  evaluate coeff ([0] ++ tr.map (Sum.elim (fun _ => 0) (fun m => m.1)))

/-- A fresh vector-slot pair whose vector is the represented combination of signing replies. -/
@[expose] def FreshCollision {F Slot G₁ G₂ : Type} [Semiring F] {dimension : ℕ}
    (out : Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂))
    (tr : List (Index Slot dimension ⊕ Proximity.Message F Slot dimension)) : Prop :=
  out.value.data ∉ weightedSignedMessages tr ∧
    out.value.data.1 = signingVector (coefficients out) tr

/-- The weight of base `i` in the combination of signing replies that an explanation uses: the
generator and hash replies contribute zero, and each signing reply contributes its coefficient
times its message's weight at `i`. -/
@[expose] def signingWeight {F Slot : Type} [Semiring F] [DecidableEq Slot] {dimension : ℕ}
    (coeff : List F)
    (tr : List (Index Slot dimension ⊕ Proximity.Message F Slot dimension))
    (i : Index Slot dimension) : F :=
  evaluate coeff ([0] ++ tr.map (Sum.elim (fun _ => 0) (coordinateWeight i)))

/-- A fresh forgery whose hash is, base by base, the combination of signed messages that its
explanation uses: on the forged slot the coefficients sum to one and combine the signed vectors
into the forged one, and on every other slot they cancel. A fresh forgery of any other form that
verifies lets one of the two reductions extract the discrete logarithm, except with probability
`1/|F|`. It implies `FreshCollision`, and it cannot occur when the forged slot was signed at most
once. -/
@[expose] def FreshAffineCollision {F Slot G₁ G₂ : Type} [Semiring F] [DecidableEq Slot]
    {dimension : ℕ} (out : Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂))
    (tr : List (Index Slot dimension ⊕ Proximity.Message F Slot dimension)) :
    Prop :=
  out.value.data ∉ weightedSignedMessages tr ∧
    ∀ i, coordinateWeight i out.value.data = signingWeight (coefficients out) tr i

/-- With no signing or hash replies the represented signing vector is zero. -/
@[simp] theorem signingVector_nil {F Slot : Type} [Semiring F] {dimension : ℕ}
    (coeff : List F) : signingVector (Slot := Slot) (dimension := dimension) coeff [] = 0 := by
  simp [signingVector, evaluate, List.mapIdx_cons]

end AGM

/-- Run the algebraic adversary under the direct scheme's shared lazy oracle, with the secret key
`κ` sampled as in key generation, and test an event of its output and chronological replies. The
signing coefficient at each reply occurrence is read from the certified final output. -/
@[expose] noncomputable def eventExperiment {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (P : Explained F (Message F Slot dimension) (AGM.Group G₁ G₂) →
      List (Index Slot dimension ⊕ Proximity.Message F Slot dimension) → Prop)
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) : ProbComp Bool := by
  classical
  exact (simulateQ (Index Slot dimension →ₒ G₁).romImpl do
    let κ ← liftM ($ᵗ F)
    let (out, tr) ← (simulateQ (weightedLabelOracle terms id (fun r : G₁ => κ • r))
      (A.rawMain (κ • g₂))).run []
    return decide (P out tr)).run' ∅

/-- The source's fresh-collision event in the direct scheme's execution. -/
@[expose] noncomputable def freshCollisionExperiment {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) : ProbComp Bool :=
  eventExperiment (fun out tr => AGM.FreshCollision out tr) A

/-- The fresh affine-collision event in the direct scheme's execution. -/
@[expose] noncomputable def affineCollisionExperiment {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) : ProbComp Bool :=
  eventExperiment (fun out tr => AGM.FreshAffineCollision out tr) A

end Proximity
