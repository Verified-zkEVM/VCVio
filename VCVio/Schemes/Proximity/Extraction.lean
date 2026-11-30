/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.Schemes.Proximity.Collision
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-! # Soundness of Proximity's chronological representations

The certified interactive execution explains the final signature over exactly the initial
generator and the chronological hash and signing replies. Applying a linear interpretation to
that basis gives the affine exponent used by the good reduction. A nonzero verification gap
therefore extracts the signing secret from every accepting execution.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional

namespace Proximity.AGM

private theorem fixedRun_valid {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) (pk : G₂)
    (hash : Index Slot dimension → G₁) (sign : Proximity.Message F Slot dimension → G₁)
    (z : Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂) ×
      Weighted.Transcript (Index Slot dimension) (Proximity.Message F Slot dimension))
    (hz : z ∈ support (weightedFixedRun hash sign (A.rawMain pk))) :
    z.1.Valid (sourceReceived (initialInput g₁ g₂ pk).groups hash sign z.2) :=
  weightedFixedRun_sourceOracle_valid A.toAdversary _ hash sign z hz

private theorem valid_head {F Slot G₁ G₂ : Type} [Semiring F] {dimension : ℕ}
    [AddCommMonoid G₁] [Module F G₁] [AddCommMonoid G₂] [Module F G₂]
    (out : Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂))
    (inputs : Groups (Group G₁ G₂)) (h : out.Valid inputs) :
    evaluate (coefficients out) (inputs false) = (forgery out).2 := by
  have hv := h false
  cases hg : out.value.groups false with
  | nil => simp [coefficients, forgery, hg, evaluate, List.mapIdx_eq_ofFn]
  | cons σ rest =>
      cases hc : out.coefficients false with
      | nil => simp [hg, hc] at hv
      | cons c cs =>
          rw [hg, hc] at hv
          have he := (List.forall₂_cons.mp hv).1.2
          simpa [coefficients, forgery, hg, hc] using he

/-- The affine representation obtained by interpreting a scalar-programmed transcript. -/
@[expose] def goodRepresentation {F Slot G₁ G₂ : Type} [Semiring F] {dimension : ℕ}
    (ρ : Index Slot dimension → F)
    (out : Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂))
    (tr : Weighted.Transcript (Index Slot dimension) (Proximity.Message F Slot dimension)) :
    AffineForm F :=
  let r := evaluate (coefficients out) ([(1, 0)] ++ tr.map
    (Sum.elim (fun i => (ρ i, (0 : F))) (fun m => ((0 : F), Weighted.value ρ (terms m)))))
  ⟨r.1, r.2⟩

/-- Algebraicity makes the chronological affine representation equal the actual forged signature. -/
theorem fixedRun_good_sound {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) (κ : F)
    (ρ : Index Slot dimension → F)
    (z : Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂) ×
      Weighted.Transcript (Index Slot dimension) (Proximity.Message F Slot dimension))
    (hz : z ∈ support (weightedFixedRun (fun i => ρ i • g₁)
      (fun m => Weighted.value ρ (terms m) • (κ • g₁)) (A.rawMain (κ • g₂)))) :
    (forgery z.1).2 = (goodRepresentation ρ z.1 z.2).eval κ • g₁ := by
  let f : (F × F) →ₗ[F] G₁ :=
    (LinearMap.fst F F F).smulRight g₁ + (LinearMap.snd F F F).smulRight (κ • g₁)
  have hv := valid_head z.1 _ (fixedRun_valid A (κ • g₂) _ _ z hz)
  let basis : List (F × F) := [(1, 0)] ++ z.2.map
    (Sum.elim (fun i => (ρ i, (0 : F))) (fun m => ((0 : F), Weighted.value ρ (terms m))))
  have hb : (sourceReceived (initialInput g₁ g₂ (κ • g₂)).groups
      (fun i => ρ i • g₁) (fun m => Weighted.value ρ (terms m) • (κ • g₁)) z.2) false =
      basis.map f := by
    simp only [sourceReceived, initialInput, sourceInputs, basis, List.map_append, List.map_cons,
      List.map_nil, List.map_map]
    congr 1
    · simp [f]
    · apply List.map_congr_left
      intro q _
      cases q <;> simp [f]
  rw [hb, evaluate_map] at hv
  rw [← hv]
  simp [f, basis, goodRepresentation, AffineForm.eval, add_smul, mul_smul]

/-- Every accepting fixed-table execution with nonzero gap yields the secret returned by
Proximity's good reduction. No noncollision or freshness assumption is needed for this branch. -/
theorem goodRepresentation_extract {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) (κ : F)
    (ρ : Index Slot dimension → F)
    (z : Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂) ×
      Weighted.Transcript (Index Slot dimension) (Proximity.Message F Slot dimension))
    (hz : z ∈ support (weightedFixedRun (fun i => ρ i • g₁)
      (fun m => Weighted.value ρ (terms m) • (κ • g₁)) (A.rawMain (κ • g₂))))
    (he : e g₁ g₂ ≠ 0)
    (hv : e (forgery z.1).2 g₂ = e (Weighted.value ρ (terms z.1.value.data) • g₁) (κ • g₂))
    (hgap : (goodRepresentation ρ z.1 z.2).lin ≠ Weighted.value ρ (terms z.1.value.data)) :
    (goodRepresentation ρ z.1 z.2).const /
      (Weighted.value ρ (terms z.1.value.data) - (goodRepresentation ρ z.1 z.2).lin) = κ := by
  exact (AffineForm.extract_secret
    (eval_eq_of_pairing_eq e g₁ g₂ he (fixedRun_good_sound A κ ρ z hz) hv) hgap).symm

end Proximity.AGM
