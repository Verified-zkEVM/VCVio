/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.Schemes.Proximity.Basic
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.SourceExecution
public import VCVio.OracleComp.QueryTracking.QueryBound

/-! # Certified algebraic adversaries for Proximity

The initial group inputs are the first-source generator and the second-source generator and
public key. Each hash or signing reply adds one first-source input. A forgery is read as a
message and the first point in the first source group, or zero when there is none. Forgetting
explanations forwards the same requests and returns the same message and signature to
`SignatureAlg`.

Unlike `signature-security-lean`, the adversary also receives `g₂`, and an output with no or
several first-source points is read rather than rejected. Both enlarge the class of adversaries
and their wins, so the bounds here imply the source's.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional

namespace Proximity.AGM

/-- The two pairing source groups are tracked separately, even for equal carrier types. -/
abbrev Group (G₁ G₂ : Type) := GroupModel.LinearFunctional.SourceGroup G₁ G₂

/-- Requests distinguish randomness, base hashes, and signatures. -/
abbrev Query (F Slot : Type) (dimension : ℕ) :=
  SourceQuery (Index Slot dimension) (Proximity.Message F Slot dimension)

/-- Randomness is ordinary reply data; hash and signature replies carry group points. -/
abbrev Reply {F Slot : Type} {dimension : ℕ} : Query F Slot dimension → Type := SourceReply

/-- Both generators and the second-source public key are explicit received inputs. -/
@[expose] def initialInput {G₁ G₂ : Type} (g₁ : G₁) (g₂ pk : G₂) :
    GroupModel.Interaction.Message Unit (Group G₁ G₂) :=
  ⟨(), sourceInputs [g₁] [g₂, pk]⟩

/-- Forward ordinary requests, delivering hash and signature values as received group points. -/
abbrev oracle {F Slot G₁ G₂ : Type} {dimension : ℕ} :
    QueryImpl (plainSpec (Group G₁ G₂) (Query F Slot dimension) Reply)
      (OracleComp (weightedInterfaceSpec (Index Slot dimension)
        (Proximity.Message F Slot dimension) G₁)) := sourceOracle

/-- Run the algebraic program with explicitly supplied source generators and public key. -/
@[expose] def program {F Slot G₁ G₂ : Type} {dimension : ℕ} [Zero F]
    [AddMonoid G₁] [SMul F G₁] [AddMonoid G₂] [SMul F G₂]
    (A : Adversary F (Group G₁ G₂) Unit (Query F Slot dimension) Reply
      (Proximity.Message F Slot dimension)) (g₁ : G₁) (g₂ pk : G₂) :
    OracleComp (weightedInterfaceSpec (Index Slot dimension)
        (Proximity.Message F Slot dimension) G₁)
      (Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂)) :=
  simulateQ (forgetExplanations oracle) (A.main (initialInput g₁ g₂ pk))

/-- Run the algebraic program with explicitly supplied source generators and public key. -/
@[expose] def program {F Slot G₁ G₂ : Type} {dimension : ℕ} [Zero F]
    [AddMonoid G₁] [SMul F G₁] [AddMonoid G₂] [SMul F G₂]
    (A : Adversary F (Group G₁ G₂) Unit (Query F Slot dimension) Reply
      (Proximity.Message F Slot dimension)) (g₁ : G₁) (g₂ pk : G₂) :
    OracleComp (rawSpec F Slot G₁ dimension)
      (Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂)) :=
  simulateQ (forgetExplanations oracle) (A.main (initialInput g₁ g₂ pk))

/-- Decode the forged message and the first signature point. -/
@[expose] def forgery {F Slot G₁ G₂ : Type} [Zero G₁] {dimension : ℕ}
    (out : Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂)) :
    Proximity.Message F Slot dimension × G₁ :=
  (out.value.data, (out.value.groups false).headD 0)

/-- Direct adversarial base-hash requests count toward the hash budget. -/
@[expose] def isHash {F Slot : Type} {dimension : ℕ} : Query F Slot dimension → Bool
  | .inl (.inr _) => true
  | _ => false

/-- Signing requests count toward the signing budget. -/
@[expose] def isSign {F Slot : Type} {dimension : ℕ} : Query F Slot dimension → Bool
  | .inr _ => true
  | _ => false

end Proximity.AGM

namespace Proximity

/-- A certified interactive algebraic adversary for Proximity: an algebraic program over the
scheme's queries. Generators are supplied as group inputs; its output is read as a message and the
first first-source point, or zero when there is none. -/
structure AlgebraicAdversary (F Slot G₁ G₂ : Type) (dimension : ℕ) {Gₜ : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (_e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (_g₁ : G₁) (_g₂ : G₂) extends
    GroupModel.Interaction.Adversary F (AGM.Group G₁ G₂) Unit
      (AGM.Query F Slot dimension) AGM.Reply (Message F Slot dimension)

/-- Execute the certified program against the direct scheme's raw oracle interface. -/
@[expose] def AlgebraicAdversary.rawMain {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) (pk : G₂) :
    OracleComp (weightedInterfaceSpec (Index Slot dimension)
        (Proximity.Message F Slot dimension) G₁)
      (Explained F (Message F Slot dimension) (AGM.Group G₁ G₂)) :=
  AGM.program A.toAdversary g₁ g₂ pk

/-- Forget explanations by forwarding the original requests and returning the decoded forgery. -/
@[expose] def AlgebraicAdversary.toUnforgeableAdversary {F Slot G₁ G₂ Gₜ : Type}
    {dimension : ℕ} [Field F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) :
    SignatureAlg.UnforgeableAdversary (scheme (Slot := Slot) (dimension := dimension) e g₂) where
  main pk := AGM.forgery <$> A.rawMain pk

/-- Explicit pathwise bounds on the raw adversary's hash and signing requests at every key. -/
@[expose] def AlgebraicAdversary.QueryBound {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) (qh qs : ℕ) : Prop :=
  ∀ pk, IsQueryBoundP (A.rawMain pk) (fun q => AGM.isHash q = true) qh ∧
    IsQueryBoundP (A.rawMain pk) (fun q => AGM.isSign q = true) qs

end Proximity
