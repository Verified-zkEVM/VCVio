/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceTransfer
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo

/-!
# Parallel strong forgery on the canonical graph with a framed patch

The fixed-table execution uses a raw table on the program domain. An
independent tape supplies the framed randomizer slice. Both comparisons
apply to one joint verifier event. Exceptional public prefixes are paid
before comparing signing instruments.
-/

public section
open Quantum Matrix OracleComp OracleSpec
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage

local notation "Draw" => (Digest × Digest) × (Cells × Padding)
variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)
    (outside : Bytes → HashOutput)

/-- The canonical verifier's fresh acceptance mass with a shared patched table.
The nonce tape is read through the signing oracle's actual PRF inputs. -/
@[expose] noncomputable def patchedForgery : ℝ≥0∞ :=
  expectMass ($ᵗ Draw) fun z =>
    let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
    let prog := p setup.pk
    let S := frames prog
    expectMass ($ᵗ (S → HashOutput)) fun t =>
      let tape := fun f => if hf : f ∈ S then t ⟨f, hf⟩ else outside f
      expectMass ($ᵗ Digest) fun key =>
        expectMass ($ᵗ (domain setup.pk prog → DigestBits)) fun F =>
          stockRun {setup with prf := key}
            (framedPatch tape key setup.publicSeed (rawBase _ F)) prog []
              (initial.prod (SubState.basis ())).matrix

/-- The common event charges all verifier causes on a single table. -/
@[expose] noncomputable def jointTest (setup : Setup) (D : Finset Bytes) : Terminal D :=
  rowTest (jointEvent setup D)

private theorem mono {α : Type} (a : ProbComp α) {f g : α → ℝ≥0∞} (b : ∀ x, f x ≤ g x) :
    expectMass a f ≤ expectMass a g :=
  tsum_le_tsum fun x => mul_le_mul_right (b x) _

private theorem const_le {α : Type} (a : ProbComp α) {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (b : ∀ x, f x ≤ c) : expectMass a f ≤ c :=
  (mono a (g := fun _ => c) b).trans_eq (tsum_prEvent_mul_of_const_on_support a (fun _ _ => rfl))

/-- Signing log tracking, readout and all three alias exits are discharged
before the comparisons on the joint event. -/
theorem patchedForgery_le_meanSlice :
    patchedForgery p initial outside ≤ meanSlice p initial outside jointTest + 1 / 2 ^ 165 := by
  classical
  let bad (z : Draw) := HashSeparation.Possible (z.1.2, z.2.1 (.structural topRoot))
  have charge : Pr{let z ← $ᵗ Draw}[bad z] ≤ 1 / 2 ^ 165 := by
    refine (public_pair_law HashSeparation.Possible).le.trans ?_
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using HashSeparation.prob_possible_le
  refine le_trans ?_ (add_le_add le_rfl charge)
  unfold patchedForgery meanSlice
  rw [expectMass_def, expectMass_def, prEvent_eq_tsum_ite, ← tsum_add]
  refine tsum_le_tsum fun z => ?_
  let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
  let prog := p setup.pk
  let S := frames prog
  let D := domain setup.pk prog
  let start := initial.prod (SubState.basis ())
  have cap := ENNReal.ofReal_le_one.2 start.trace_re_le_one
  by_cases sep : bad z
  · rw [ite_eq_left sep]
    refine le_trans ?_ le_add_self
    refine mul_le_of_le_one_right zero_le (const_le _ fun t => const_le _ fun key =>
      const_le _ fun F => ?_)
    exact (stockRun_le_trace _ _ _ _ start.posSemidef).trans cap
  rw [ite_eq_right sep, add_zero]
  refine mul_le_mul_right (mono _ fun t => ?_) _
  let tape := fun f => if hf : f ∈ S then t ⟨f, hf⟩ else outside f
  rw [expectMass_def, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun key => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton,
    show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _, Nat.cast_pow, Nat.cast_ofNat]
  refine mul_le_mul_right ?_ _
  split
  · refine const_le _ fun F => ?_
    refine (stockRun_le_trace _ _ _ _ start.posSemidef).trans_eq ?_
    simp only [start, SubState.matrix_prod, Matrix.trace_kronecker, SubState.trace_basis, mul_one]
  · rename_i diff
    erw [sliceRun_uniform (inside setup.pk prog) setup tape (signingTapeMemo S t) key
      (jointEvent setup D) (jointTest setup D) (rowTest_readsRows _) prog initial]
    refine mono _ fun F => ?_
    exact stockRun_le_fixedSlice (inside setup.pk prog) setup tape key t F sep diff
      (fun f hf => dite_eq_left hf) prog (Finset.Subset.refl _) [] []
      (signingLogTracks_empty _ _ _) start.posSemidef

/-- A single projected price controls the canonical patched forgery experiment.
The graph and secret-slice comparisons are each charged once. -/
theorem patchedForgery_le_of_projected {α : Type} (draw : ProbComp α)
    (decode : α → Bytes → HashOutput) {d Q s : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s)
    {price : ℝ≥0∞} (bound : meanGraph p initial .projected jointTest ≤ price) :
    expectMass draw (fun x => patchedForgery p initial (decode x)) ≤
      (((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) +
        (price ^ (2⁻¹ : ℝ) + graphCharge d Q ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ) +
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ)) ^ 2 + 1 / 2 ^ 165 := by
  refine (mono draw (fun x => patchedForgery_le_meanSlice p initial (decode x))).trans ?_
  simp_rw [add_comm _ (1 / 2 ^ 165 : ℝ≥0∞)]
  rw [← add_expectMass]
  refine add_le_add le_rfl ?_
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)]
  exact meanSlice_le_of_projected p initial jointTest (fun _ _ => rowTest_stable _)
    (fun _ _ => rowTest_comparison _) draw decode depth work sign bound

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
