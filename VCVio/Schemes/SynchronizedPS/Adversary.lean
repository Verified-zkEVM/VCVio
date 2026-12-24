/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.SourceExecution
public import VCVio.Schemes.SynchronizedPS.Basic

/-! # Algebraic adversaries for synchronized PS

The shared algebraic interaction supplies the first generator and the second-source generator
and public-key components. The final output carries the aggregate as its first point, and the
target period and message with the certified co-signers as data. Forgetting explanations
preserves the computation and forwards the same hash and signing requests.

Each output point is explained from inputs of its own source group, even when the two carriers
coincide, as in the `ZMod 101` tests: this is the Type 3 reading, with no map between the source
groups.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional

namespace SynchronizedPS.AGM

/-- The two pairing sources tracked by an algebraic adversary for synchronized PS. -/
abbrev Group (G₁ G₂ : Type) : Bool → Type := SourceGroup G₁ G₂

/-- The data of a forgery: the target period and message, and the certified co-signers before and
after the honest key. -/
abbrev ForgeryData (F T : Type) := (T × F) × (List ((F × F) × F) × List ((F × F) × F))

/-- Randomness, base hashes, and period/scalar signing queries. -/
abbrev Query (F T : Type) := SourceQuery T (T × F)

/-- Uniform samples are plain data; hash and signing replies are source-group inputs. -/
abbrev Reply {F T : Type} : Query F T → Type := SourceReply

/-- The signature algorithm's ambient oracles together with its signing interface. -/
abbrev rawSpec (F T G₁ : Type) := weightedInterfaceSpec T (T × F) G₁

/-- Supply the generators and the second-source public key as received group inputs. -/
@[expose] def initialInput {G₁ G₂ : Type} (g₁ : G₁) (g₂ : G₂) (pk : G₂ × G₂) :
    Message Unit (Group G₁ G₂) := ⟨(), sourceInputs [g₁] [g₂, pk.1, pk.2]⟩

/-- Forward queries and mark hash and signature points as new received group inputs. -/
abbrev oracle {F T G₁ G₂ : Type} :
    QueryImpl (plainSpec (Group G₁ G₂) (Query F T) Reply)
      (OracleComp (rawSpec F T G₁)) := sourceOracle

/-- Decode the target period and message, the certified co-signers before and after the honest
key, and the first signature point. -/
@[expose] def forgery {F T G₁ G₂ : Type} [Zero G₁]
    (out : Explained F (AGM.ForgeryData F T) (Group G₁ G₂)) :
    AggregateSignatureAlg.Synchronized.Forgery T F (F × F) G₁ :=
  (out.value.data.1, out.value.data.2, (out.value.groups false).headD 0)

end SynchronizedPS.AGM

namespace SynchronizedPS

/-- A shared interactive algebraic adversary with the SynchronizedPS queries. Generators are
supplied as group inputs; the pairing parameters index the forgetful map. Its output is read as a
message, co-signers and the first first-source point, or zero when there is none. -/
structure AlgebraicAdversary (F T G₁ G₂ : Type) {Gₜ : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (_e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (_g₁ : G₁) (_g₂ : G₂) extends
    GroupModel.Interaction.Adversary F (AGM.Group G₁ G₂) Unit
      (AGM.Query F T) AGM.Reply (AGM.ForgeryData F T)

/-- Forget algebraic certificates while preserving the adversary's exact oracle computation. -/
@[expose] def AlgebraicAdversary.toUnforgeableAdversary {F T G₁ G₂ Gₜ : Type}
    [Field F] [SampleableType F] [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ] [DecidableEq T]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F T G₁ G₂ e g₁ g₂) :
    AggregateSignatureAlg.Synchronized.UnforgeableAdversary (scheme (Period := T) e g₂) where
  main pk := AGM.forgery <$> simulateQ (forgetExplanations AGM.oracle)
    (A.main (AGM.initialInput g₁ g₂ pk))

end SynchronizedPS
