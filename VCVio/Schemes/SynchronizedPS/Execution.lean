/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.Schemes.SynchronizedPS.Reductions
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.WeightedTrace
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.Interaction
import all VCVio.Schemes.SynchronizedPS.Reductions

/-! # Algebraic soundness of chronological SynchronizedPS executions

The public transcript records only replies received by the adversary. Fixed base tables
interpret the lazy reductions and their explanation vectors in this same chronological order.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional

namespace SynchronizedPS.AGM

/-- The explained adversary computation with its protocol queries forwarded to the signature
algorithm's ambient and signing interfaces. -/
@[expose] def rawMain {F T G₁ G₂ Gₜ : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F T G₁ G₂ e g₁ g₂) (pk : G₂ × G₂) :=
  simulateQ (forgetExplanations oracle) (A.main (initialInput g₁ g₂ pk))

private theorem weightedFixedRun_valid {F T G₁ G₂ Gₜ : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F T G₁ G₂ e g₁ g₂) (pk : G₂ × G₂)
    (hash : T → G₁) (sign : T × F → G₁)
    (z : Explained F (AGM.ForgeryData F T) (SourceGroup G₁ G₂) ×
      List (T ⊕ (T × F)))
    (hz : z ∈ support (weightedFixedRun hash sign (rawMain A pk))) :
    z.1.Valid (sourceReceived (initialInput g₁ g₂ pk).groups hash sign z.2) :=
  weightedFixedRun_sourceOracle_valid A.toAdversary _ hash sign z hz

/-- The public view under a fixed period-exponent table and two signing secrets. -/
@[expose] def fixedView {F T G₁ G₂ Gₜ : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F T G₁ G₂ e g₁ g₂) (ρ : T → F) (x y : F) :=
  weightedFixedRun (fun t => ρ t • g₁) (fun tm => (x + y * tm.2) • (ρ tm.1 • g₁))
    (rawMain A (publicKeyOf g₂ (x, y)))

/-- The constant, first-secret, and second-secret coefficients of an explained aggregate. -/
@[expose] def representation {F T : Type} [Semiring F]
    (coeff : List F) (tr : List (T ⊕ (T × F))) (ρ : T → F) : F × F × F :=
  evaluate coeff ((1, 0, 0) :: tr.map (Sum.elim (fun t => (ρ t, 0, 0))
    (fun tm => (0, ρ tm.1, ρ tm.1 * tm.2))))

/-- Every supported fixed-table execution has the explained two-secret scalar representation. -/
theorem fixedView_sound {F T G₁ G₂ Gₜ : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F T G₁ G₂ e g₁ g₂) (ρ : T → F) (x y : F)
    (z : Explained F (AGM.ForgeryData F T) (SourceGroup G₁ G₂) ×
      List (T ⊕ (T × F))) (hz : z ∈ support (fixedView A ρ x y)) :
    let r := representation ((z.1.coefficients false).headD []) z.2 ρ
    (forgery z.1).2.2 = (r.1 + r.2.1 * x + r.2.2 * y) • g₁ := by
  let f : (F × F × F) →ₗ[F] G₁ :=
    (LinearMap.fst F F (F × F)).smulRight g₁ +
      ((LinearMap.fst F F F).comp (LinearMap.snd F F (F × F))).smulRight (x • g₁) +
      ((LinearMap.snd F F F).comp (LinearMap.snd F F (F × F))).smulRight (y • g₁)
  have hv := z.1.evaluate_headD
    (sourceReceived (initialInput g₁ g₂ (publicKeyOf g₂ (x, y))).groups
      (fun t => ρ t • g₁) (fun tm => (x + y * tm.2) • (ρ tm.1 • g₁)) z.2)
    (weightedFixedRun_valid A (publicKeyOf g₂ (x, y)) (fun t => ρ t • g₁)
      (fun tm => (x + y * tm.2) • (ρ tm.1 • g₁)) z hz) false
  let basis : List (F × F × F) := (1, 0, 0) :: z.2.map
    (Sum.elim (fun t => (ρ t, 0, 0)) (fun tm => (0, ρ tm.1, ρ tm.1 * tm.2)))
  have hb : (sourceReceived (initialInput g₁ g₂ (publicKeyOf g₂ (x, y))).groups
      (fun t => ρ t • g₁) (fun tm => (x + y * tm.2) • (ρ tm.1 • g₁)) z.2) false =
      basis.map f := by
    simp only [sourceReceived, initialInput, sourceInputs, basis, List.singleton_append,
      List.map_cons, List.map_map]
    congr 1
    · simp [f]
    · apply List.map_congr_left
      intro q _
      cases q with
      | inl t => simp [f]
      | inr tm =>
        simp only [Function.comp_apply, Sum.elim_inr, f, LinearMap.add_apply,
          LinearMap.smulRight_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          LinearMap.comp_apply, zero_smul, zero_add, smul_smul, ← add_smul]
        congr 1
        ring
  rw [hb, evaluate_map] at hv
  dsimp only
  change (z.1.value.groups false).headD 0 = _
  rw [← hv]
  simp [f, basis, representation, add_smul, mul_smul]

/-- The lazy extraction runner is distributed as a uniform finite table on any public cover.
The label type itself is unrestricted and all repeated accesses use the same table. -/
private theorem reductionRun_eq_table {F T G₁ G₂ Gₜ R V : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [AddCommMonoid R] [Module F R]
    [DecidableEq T] [SampleableType R]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F T G₁ G₂ e g₁ g₂) (pk : G₂ × G₂)
    (hash : R → G₁) (sign : (T × F) → R → G₁)
    (hashRep : R → V) (signRep : (T × F) → R → V) (initial : List V)
    (S : Finset T)
    (hS : WeightedInterfaceCovered S terms (fun out => out.value.data.1) (rawMain A pk))
    (fallback : R) :
    SynchronizedPS.reductionRun A.toAdversary g₁ g₂ pk hash sign hashRep signRep initial =ᵈ
      (do
        let table ← $ᵗ (S → R)
        let H := extendTable S fallback table
        let z ← weightedFixedRun (fun i => hash (H i)) (fun m => sign m (H m.1)) (rawMain A pk)
        return (z.1, initial ++ z.2.map
          (Sum.elim (fun i => hashRep (H i)) (fun m => signRep m (H m.1))),
          H z.1.value.data.1.1)) := by
  have hc := indexedWeightedExtractionProgram_covered S (terms (F := F) (T := T))
    (fun out => out.value.data.1) hash sign (fun _ => hashRep) signRep initial (rawMain A pk) hS
  have h := indexedWeightedExtractionProgram_evalDistEq_finite_table (F := F) (I := T)
    (M := T × F) (R := R) (G := G₁) (V := V)
    (α := Explained F (AGM.ForgeryData F T) (SourceGroup G₁ G₂))
    (terms (F := F) (T := T)) (fun out => out.value.data.1) hash sign
    (fun _ => hashRep) signRep initial (rawMain A pk) S fallback hc
  simpa only [SynchronizedPS.reductionRun, rawMain, indexedWeightedTableOracle_run_eq,
    Functor.map_map, bind_pure_comp, Function.comp_def, terms, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, one_smul] using h

end SynchronizedPS.AGM
