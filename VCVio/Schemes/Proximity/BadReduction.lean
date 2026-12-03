/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.Schemes.Proximity.Functional

/-! # Affine-table interpretation of Proximity's bad reduction

The challenge and the independently chosen signing secret are kept distinct. Two independent
uniform scalar tables supply the hidden slopes and masks used by affine extraction.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional

namespace Proximity.AGM

/-- The named bad reduction extracts the affine gap from two independent finite tables. -/
theorem badReduction_table {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) (α : F)
    (S : Finset (Index Slot dimension))
    (hS : ∀ κ : F, WeightedInterfaceCovered S terms (fun out => out.value.data)
      (A.rawMain (κ • g₂))) :
    badReduction A g₁ (α • g₁) g₂ (α • g₂) =ᵈ (do
      let κ ← $ᵗ F
      let a ← $ᵗ (S → F); let b ← $ᵗ (S → F)
      let ρ := extendTable S 0 (fun i => a i * α + b i)
      let z ← weightedFixedRun (fun i => ρ i • g₁)
        (fun m => weightedValue ρ (terms m) • (κ • g₁)) (A.rawMain (κ • g₂))
      return (0 - ∑ i, gap S z i * b i) / (∑ i, gap S z i * a i)) := by
  unfold badReduction
  apply _root_.EvalDistEq.bind_right
  intro κ
  refine (badProgram_rom_table A α κ S (hS κ)).trans ?_
  have ht := (SampleableType.evalDistEq_uniformSample_pi_prod (α := F) (ι := S)).bind_left
    (fun ab => do
    let table := extendTable S (0, 0) ab
    let point := fun r : F × F => r.1 • (α • g₁) + r.2 • g₁
    let z ← weightedFixedRun (point ∘ table)
      (fun m => κ • point (weightedValue table (terms m))) (A.rawMain (κ • g₂))
    let repr := evaluate (coefficients z.1) ([(0, 0)] ++ z.2.map
      (Sum.elim (fun _ => ((0 : F), (0 : F))) (fun m => weightedValue table (terms m))))
    let target := weightedValue table (terms z.1.value.data)
    return (repr.2 - target.2) / (target.1 - repr.1))
  simp only [bind_assoc, pure_bind] at ht
  refine ht.symm.trans ?_
  apply _root_.EvalDistEq.bind_right
  intro a
  apply _root_.EvalDistEq.bind_right
  intro b
  have hp : extendTable S (0, 0) (fun i => (a i, b i)) =
      fun i => (extendTable S 0 a i, extendTable S 0 b i) := by
    funext i
    exact extendTable_pair S a b i
  have ha : extendTable S 0 (fun i => a i * α + b i) =
      fun i => extendTable S 0 a i * α + extendTable S 0 b i := by
    funext i
    exact extendTable_mul_add S a b α i
  rw [hp, ha]
  simp only [weightedValue_pair, weightedValue_affine, Function.comp_def]
  have hs (m : Proximity.Message F Slot dimension) :
      κ • (weightedValue (extendTable S 0 a) (terms m) • α • g₁ +
        weightedValue (extendTable S 0 b) (terms m) • g₁) =
      (weightedValue (extendTable S 0 a) (terms m) * α +
        weightedValue (extendTable S 0 b) (terms m)) • κ • g₁ := by
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  simp only [hs, add_smul, mul_smul, bind_pure_comp]
  convert _root_.EvalDistEq.refl _ using 1
  congr 1
  funext z
  rw [functional_bad]
  simp only [gap, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp only [← smul_eq_mul, ← Fintype.linearCombination_apply, linearCombination_weights]
  congr 1
  ring

end Proximity.AGM
