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
  refine _root_.EvalDistEq.bind_right _ fun κ => (badProgram_rom_table A α κ S (hS κ)).trans <|
    ((SampleableType.evalDistEq_uniformSample_pi_prod (α := F) (ι := S)).symm.bind_left _).trans ?_
  simp only [bind_assoc, pure_bind]
  refine _root_.EvalDistEq.bind_right _ fun a => _root_.EvalDistEq.bind_right _ fun b => ?_
  have hs (m : Proximity.Message F Slot dimension) :
      κ • (weightedValue (extendTable S 0 a) (terms m) • α • g₁ +
        weightedValue (extendTable S 0 b) (terms m) • g₁) =
      (weightedValue (extendTable S 0 a) (terms m) * α +
        weightedValue (extendTable S 0 b) (terms m)) • κ • g₁ := by
    module
  rw [funext (extendTable_pair S a b), funext (extendTable_mul_add S a b α)]
  simp only [weightedValue_pair, weightedValue_affine, Function.comp_def, hs, add_smul, mul_smul]
  refine _root_.EvalDistEq.bind_right _ fun z => ?_
  rw [functional_bad, ← gap_eq, ← gap_eq, functional_good, functional_good, zero_sub, neg_sub]

end Proximity.AGM
