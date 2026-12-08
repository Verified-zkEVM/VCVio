/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.Schemes.Proximity.Game
public import VCVio.Schemes.Proximity.Tables

/-! # Joint finite-table laws for Proximity

The real execution and its fresh-collision observation use the same chronological table
semantics. Scalar programming is justified by a bijection onto the first source group.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional

namespace Proximity.AGM

/-- The success probability of a winning-test experiment is the probability of its final test in
the joint scalar-table execution, with verification the original pairing equation. -/
theorem winExperiment_eq_table {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (win : Message F Slot dimension → List (Message F Slot dimension) → Bool → Bool)
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂)
    (hg₁ : Function.Bijective (· • g₁ : F → G₁))
    (S : Finset (Index Slot dimension))
    (hS : ∀ κ : F, WeightedInterfaceCovered S terms (fun out => out.value.data)
      (A.rawMain (κ • g₂))) :
    (ProbCompRuntime.rom (Index Slot dimension →ₒ G₁)).evalDist
        (winExperiment e g₂ win A.toUnforgeableAdversary) {true} =
    Pr{let κ ← ($ᵗ F : ProbComp F); let ρ ← $ᵗ (S → F)
       let z ← weightedFixedRun (fun i => extendTable S 0 ρ i • g₁)
         (fun m => weightedValue (extendTable S 0 ρ) (terms m) • (κ • g₁))
         (A.rawMain (κ • g₂))}[
      win z.1.value.data (weightedSignedMessages z.2)
        (decide (e (forgery z.1).2 g₂ =
          e (weightedValue (extendTable S 0 ρ) (terms z.1.value.data) • g₁) (κ • g₂))) =
        true] := by
  classical
  rw [ProbCompRuntime.rom_evalDist]
  have hx : winExperiment e g₂ win A.toUnforgeableAdversary = (do
      let κ ← (liftM ($ᵗ F) : OracleComp (unifSpec + (Index Slot dimension →ₒ G₁)) F)
      (fun z => win z.1.value.data (weightedSignedMessages z.2.1)
        (decide (e (forgery z.1).2 g₂ = e z.2.2 (κ • g₂)))) <$>
        weightedLabelTargetProgram terms (fun out => out.value.data) id (fun r : G₁ => κ • r)
          (A.rawMain (κ • g₂))) := by
    rw [winExperiment_eq]
    simp only [weightedLabelTargetProgram, indexedWeightedExtractionProgram, map_bind, hash,
      bind_pure_comp, Functor.map_map]
  rw [hx]
  rw [← prEvent_eq_evalDist_singleton]
  simp only [simulateQ_bind, romImpl]
  rw [roSim.run'_liftM_bind]
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, prEvent_norm]
  let : MeasurableSpace F := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  apply MeasureTheory.lintegral_congr
  intro κ
  simpa only [StateT.run'_eq, prEvent_norm] using
    (weightedLabelTargetProgram_scalar_table terms (fun out => out.value.data) g₁ hg₁ κ
      (A.rawMain (κ • g₂)) S (hS κ)).prEvent_eq
      (fun z => win z.1.value.data (weightedSignedMessages z.2.1)
        (decide (e (forgery z.1).2 g₂ = e z.2.2 (κ • g₂))) = true)

/-- The EUF-CMA advantage is the probability of a fresh verifying forgery in the joint
scalar-table execution. -/
theorem signatureAlg_unforgeableAdvantage_eq_table {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂)
    (hg₁ : Function.Bijective (· • g₁ : F → G₁))
    (S : Finset (Index Slot dimension))
    (hS : ∀ κ : F, WeightedInterfaceCovered S terms (fun out => out.value.data)
      (A.rawMain (κ • g₂))) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (Index Slot dimension →ₒ G₁))
      A.toUnforgeableAdversary =
    Pr{let κ ← ($ᵗ F : ProbComp F); let ρ ← $ᵗ (S → F)
       let z ← weightedFixedRun (fun i => extendTable S 0 ρ i • g₁)
         (fun m => weightedValue (extendTable S 0 ρ) (terms m) • (κ • g₁))
         (A.rawMain (κ • g₂))}[
      z.1.value.data ∉ weightedSignedMessages z.2 ∧
      e (forgery z.1).2 g₂ =
        e (weightedValue (extendTable S 0 ρ) (terms z.1.value.data) • g₁) (κ • g₂)] := by
  classical
  rw [SignatureAlg.unforgeableAdvantage, unforgeableExperiment_eq_winExperiment,
    winExperiment_eq_table _ A hg₁ S hS]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]

/-- The many-slot advantage is the probability of a fresh verifying forgery on a slot signed at
most once, in the joint scalar-table execution. -/
theorem unforgeableAdvantage_eq_table {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂)
    (hg₁ : Function.Bijective (· • g₁ : F → G₁))
    (S : Finset (Index Slot dimension))
    (hS : ∀ κ : F, WeightedInterfaceCovered S terms (fun out => out.value.data)
      (A.rawMain (κ • g₂))) :
    Proximity.unforgeableAdvantage (ProbCompRuntime.rom (Index Slot dimension →ₒ G₁))
      A.toUnforgeableAdversary =
    Pr{let κ ← ($ᵗ F : ProbComp F); let ρ ← $ᵗ (S → F)
       let z ← weightedFixedRun (fun i => extendTable S 0 ρ i • g₁)
         (fun m => weightedValue (extendTable S 0 ρ) (terms m) • (κ • g₁))
         (A.rawMain (κ • g₂))}[
      z.1.value.data ∉ weightedSignedMessages z.2 ∧
      Admissible z.1.value.data (weightedSignedMessages z.2) ∧
      e (forgery z.1).2 g₂ =
        e (weightedValue (extendTable S 0 ρ) (terms z.1.value.data) • g₁) (κ • g₂)] := by
  rw [Proximity.unforgeableAdvantage, proximityExperiment_eq_winExperiment,
    winExperiment_eq_table _ A hg₁ S hS]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    and_assoc]

/-- An event of the adversary's output and replies has the same probability in the finite
scalar-table execution. -/
theorem eventExperiment_eq_table {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (P : Explained F (Message F Slot dimension) (Group G₁ G₂) →
      List (Index Slot dimension ⊕ Proximity.Message F Slot dimension) → Prop)
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂)
    (hg₁ : Function.Bijective (· • g₁ : F → G₁))
    (S : Finset (Index Slot dimension))
    (hS : ∀ κ : F, WeightedInterfaceCovered S terms (fun out => out.value.data)
      (A.rawMain (κ • g₂))) :
    Pr{let b ← eventExperiment P A}[b = true] =
    Pr{let κ ← ($ᵗ F : ProbComp F); let ρ ← $ᵗ (S → F)
       let z ← weightedFixedRun (fun i => extendTable S 0 ρ i • g₁)
         (fun m => weightedValue (extendTable S 0 ρ) (terms m) • (κ • g₁))
         (A.rawMain (κ • g₂))}[P z.1 z.2] := by
  classical
  simp only [eventExperiment, bind_pure_comp, simulateQ_bind, romImpl]
  rw [roSim.run'_liftM_bind]
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, prEvent_norm, decide_eq_true_eq]
  let : MeasurableSpace F := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  apply MeasureTheory.lintegral_congr
  intro κ
  simpa only [StateT.run'_eq, prEvent_norm] using
    (weightedLabelOracle_scalar_table terms (fun out => out.value.data) g₁ hg₁ κ
    (A.rawMain (κ • g₂)) S (hS κ)).prEvent_eq (fun z => P z.1 z.2)

end Proximity.AGM
