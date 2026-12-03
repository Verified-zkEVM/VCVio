/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.Schemes.OOPS.AGM.Reductions
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.WeightedTrace
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.Interaction
import all VCVio.Schemes.OOPS.AGM.Reductions

/-! # Algebraic soundness of chronological OOPS executions

The public transcript records only replies received by the adversary. Fixed base tables
interpret the lazy reductions and their explanation vectors in this same chronological order.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional

namespace OOPS.AGM

/-- The explained adversary computation with its protocol queries forwarded to the signature
algorithm's ambient and signing interfaces. -/
@[expose] def rawMain {F T G₁ G₂ Gₜ : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂} {degree : ℕ}
    (A : AlgebraicAdversary F T G₁ G₂ e g₁ g₂ degree) (pk : G₂) :=
  simulateQ (forgetExplanations oracle) (A.main (initialInput g₁ g₂ pk))

private theorem weightedFixedRun_valid {F T G₁ G₂ Gₜ : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂} {degree : ℕ}
    (A : AlgebraicAdversary F T G₁ G₂ e g₁ g₂ degree) (pk : G₂)
    (hash : T × Fin (degree + 1) → G₁) (sign : F × T → G₁)
    (z : Explained F (F × T) (SourceGroup G₁ G₂) ×
      List ((T × Fin (degree + 1)) ⊕ (F × T)))
    (hz : z ∈ support (weightedFixedRun hash sign (rawMain A pk))) :
    z.1.Valid (sourceReceived (initialInput g₁ g₂ pk).groups hash sign z.2) :=
  weightedFixedRun_sourceOracle_valid A.toAdversary _ hash sign z hz

/-- Algebraic validity gives the scalar affine representation on every supported fixed-table
run, with a single generator position before the chronological replies. -/
theorem fixedRun_good_sound {F T G₁ G₂ Gₜ : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂} {degree : ℕ}
    (A : AlgebraicAdversary F T G₁ G₂ e g₁ g₂ degree) (κ : F)
    (ρ : T × Fin (degree + 1) → F)
    (z : Explained F (F × T) (SourceGroup G₁ G₂) ×
      List ((T × Fin (degree + 1)) ⊕ (F × T)))
    (hz : z ∈ support (weightedFixedRun (fun i => ρ i • g₁)
      (fun m => κ • ((((terms degree m).map fun p => p.2 * ρ p.1).sum) • g₁))
      (rawMain A (κ • g₂)))) :
    let repr := evaluate ((z.1.coefficients false).headD []) ([(1, 0)] ++
      z.2.map (Sum.elim (fun i => (ρ i, (0 : F)))
        (fun m => (0, ((terms degree m).map fun p => p.2 * ρ p.1).sum))))
    (forgery z.1).2 = (repr.1 + repr.2 * κ) • g₁ := by
  let f : (F × F) →ₗ[F] G₁ :=
    (LinearMap.fst F F F).smulRight g₁ + (LinearMap.snd F F F).smulRight (κ • g₁)
  have hv := z.1.evaluate_headD
    (sourceReceived (initialInput g₁ g₂ (κ • g₂)).groups
      (fun i => ρ i • g₁)
      (fun m => κ • ((((terms degree m).map fun p => p.2 * ρ p.1).sum) • g₁)) z.2)
    (weightedFixedRun_valid A (κ • g₂) _ _ z hz) false
  let basis : List (F × F) := [(1, 0)] ++
    z.2.map (Sum.elim (fun i => (ρ i, 0))
      (fun m => (0, ((terms degree m).map fun p => p.2 * ρ p.1).sum)))
  have hb : (sourceReceived (initialInput g₁ g₂ (κ • g₂)).groups
      (fun i => ρ i • g₁)
      (fun m => κ • ((((terms degree m).map fun p => p.2 * ρ p.1).sum) • g₁)) z.2) false =
      basis.map f := by
    simp only [sourceReceived, initialInput, sourceInputs, basis, List.map_append, List.map_cons,
      List.map_nil, List.map_map]
    congr 1
    · simp [f]
    · apply List.map_congr_left
      intro q _
      cases q <;> simp [f, smul_smul, mul_comm]
  rw [hb, evaluate_map] at hv
  dsimp only
  change (z.1.value.groups false).headD 0 = _
  rw [← hv]
  simp [f, basis, add_smul, mul_smul]

private theorem reductionRun_eq_table {F T G₁ G₂ Gₜ R V : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [AddMonoid R] [SMul F R]
    [DecidableEq T] [SampleableType R]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂} {degree : ℕ}
    (A : AlgebraicAdversary F T G₁ G₂ e g₁ g₂ degree) (pk : G₂)
    (hash sign : R → G₁) (hashRep signRep : R → V) (initial : List V)
    (S : Finset (T × Fin (degree + 1)))
    (hS : WeightedInterfaceCovered S (terms degree) (fun out => out.value.data) (rawMain A pk))
    (fallback : R) :
    OOPS.reductionRun A.toAdversary g₁ g₂ pk hash sign hashRep signRep initial =ᵈ
      (do
        let table ← $ᵗ (S → R)
        let H := extendTable S fallback table
        let value := fun m : F × T =>
          ((terms degree m).map fun p : (T × Fin (degree + 1)) × F => p.2 • H p.1).sum
        let z ← weightedFixedRun (fun i => hash (H i)) (fun m => sign (value m)) (rawMain A pk)
        return (z.1, initial ++ z.2.map
          (Sum.elim (fun i => hashRep (H i)) (fun m => signRep (value m))),
          value z.1.value.data)) := by
  have h := indexedWeightedExtractionProgram_evalDistEq_finite_table (terms degree)
    (fun out => out.value.data) hash (fun _ => sign) (fun _ => hashRep) (fun _ => signRep)
    initial (rawMain A pk) S fallback
    (indexedWeightedExtractionProgram_covered S (terms degree) (fun out => out.value.data)
      hash (fun _ => sign) (fun _ => hashRep) (fun _ => signRep) initial (rawMain A pk) hS)
  simpa only [OOPS.reductionRun, rawMain, indexedWeightedTableOracle_run_eq,
    Functor.map_map, bind_pure_comp, Function.comp_def] using h

end OOPS.AGM
