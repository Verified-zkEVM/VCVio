/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.SourceExecution
public import VCVio.Schemes.BLS.Basic

/-! # Algebraic BLS adversaries

A BLS adversary is an algebraic adversary of `GroupModel.Interaction.Adversary`, which tracks
the two source groups separately. Initially the adversary receives both generators and both
public-key components. Hash and signing replies each add one first-source-group input. Oracle
arguments are ordinary data. The forgery is decoded from the first first-source-group point of
the output, so no restriction on the shape of requests or outputs is needed.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional

namespace BLS.AGM

/-- Supply both generators and the public key as explicit received group inputs. -/
@[expose] def initialInput {G₁ G₂ : Type} (g₁ : G₁) (g₂ : G₂) (pk : G₁ × G₂) :
    Message Unit (SourceGroup G₁ G₂) := ⟨(), sourceInputs [g₁, pk.1] [g₂, pk.2]⟩

end BLS.AGM

namespace BLS

/-- An algebraic adversary (`GroupModel.Interaction.Adversary`) specialized to BLS. The scheme
parameters index the forgetful map; all generators and public-key points are delivered as group
inputs. -/
structure AlgebraicAdversary (F M G₁ G₂ : Type) {Gₜ : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (_e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (_g₁ : G₁) (_g₂ : G₂) extends
    GroupModel.Interaction.Adversary F (SourceGroup G₁ G₂) Unit (SourceQuery M M) SourceReply M

/-- Forget the explanations and certificates, forwarding randomness, hashes, and signing
requests to the original scheme oracles and returning the raw decoded forgery. -/
@[expose] def AlgebraicAdversary.toUnforgeableAdversary {F M G₁ G₂ Gₜ : Type}
    [Field F] [SampleableType F] [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F M G₁ G₂ e g₁ g₂) :
    SignatureAlg.UnforgeableAdversary (scheme (M := M) e g₁ g₂) where
  main pk := sourceForgery <$> simulateQ (forgetExplanations sourceOracle)
    (A.main (AGM.initialInput g₁ g₂ pk))

end BLS
