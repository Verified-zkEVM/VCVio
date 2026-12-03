/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.Schemes.Proximity.Adversary
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.WeightedLabels

/-! # Finite covers for Proximity base queries

One finite set covers hashing, signing and final-target lookups for every generated key,
including when the slot type is infinite.
-/

public section

open GroupModel.LinearFunctional

namespace Proximity.AGM

/-- All generated public keys share a finite cover of every base used on every reply path,
including signing and final-target bases, even when the slot type is infinite. -/
theorem exists_base_cover {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [Finite F] [AddCommGroup G₁] [Module F G₁] [Finite G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) :
    ∃ S : Finset (Index Slot dimension), ∀ κ : F,
      WeightedInterfaceCovered S terms (fun out => out.value.data) (A.rawMain (κ • g₂)) :=
  exists_weightedInterfaceCovered terms (fun out => out.value.data)
    (fun κ : F => A.rawMain (κ • g₂))

end Proximity.AGM
