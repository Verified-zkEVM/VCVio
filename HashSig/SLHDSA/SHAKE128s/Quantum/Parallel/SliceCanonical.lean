/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceSplit
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceRaw
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsAdaptiveCertificate
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceMean
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceForgery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo

/-!
# Strong forgery with one uniform raw table on the canonical graph

A public program fixes a closed domain once its public key is known.
The signing key and the uniform table are sampled independently. The
proof averages over the entire signing tape before the setup average.
-/

public section
open Quantum Matrix OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage

local notation "extend" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)
local notation "Draw" => (Digest × Digest) × (Cells × Padding)
variable {A : QReg} {B : ℕ} (prog : Program B A) (initial : SubState A)
    (setup : Setup)
local notation "Frames" => frames prog
local notation "Inputs" => rawInputs setup.pk prog
local notation "Domain" => domain setup.pk prog
local notation "Outside" => (framedSuffixes Inputs → HashOutput)
local notation "start" => (initial.prod (SubState.basis ()))

/-- At a fixed graph, sample a fresh PRF key and one raw table shared by
the signer, the parallel direct gates and the terminal verifier. -/
@[expose] noncomputable def rawStock : ℝ≥0∞ :=
  expectMass ($ᵗ Digest) fun key =>
    expectMass ($ᵗ (Domain → HashOutput)) fun raw =>
      stockRun {setup with prf := key} (extend Domain raw) prog [] (start).matrix

private noncomputable def fixedTapeMass (t : Frames → HashOutput) (u : Outside) : ℝ≥0∞ :=
  let tape := fun f => if hf : f ∈ Frames then t ⟨f, hf⟩ else extend (framedSuffixes Inputs) u f
  expectMass ($ᵗ Digest) fun key =>
    expectMass ($ᵗ (Domain → DigestBits)) fun F =>
      stockRun {setup with prf := key}
        (framedPatch tape key setup.publicSeed (rawBase Domain F)) prog [] (start).matrix

private theorem rawStock_eq :
    rawStock prog initial setup = expectMass ($ᵗ (Frames → HashOutput)) fun t =>
      expectMass ($ᵗ Outside) fun u => fixedTapeMass prog initial setup t u := by
  unfold rawStock
  refine Eq.trans (congrArg (expectMass ($ᵗ Digest)) (funext fun key =>
    rawTable_mass Inputs key setup.publicSeed (frames_subset_suffixes setup.pk prog)
      (fun base => stockRun {setup with prf := key} base prog [] (start).matrix))) ?_
  rw [expectMass_swap]
  apply congrArg (expectMass _)
  funext t
  rw [expectMass_swap]
  rfl

private theorem fixedTape_bound (t : Frames → HashOutput) (u : Outside)
    (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {d Q s : ℕ} (depth : prog.IsQueryChargeBound rounds d)
    (work : prog.IsQueryChargeBound points Q) (sign : prog.IsQueryChargeBound requests s) :
    fixedTapeMass prog initial setup t u ^ (2⁻¹ : ℝ) ≤
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) +
        graphRun (inside setup.pk prog) setup Frames .canonical (jointTest setup Domain) prog
          (NonceCache.ofMemo (signingTapeMemo Frames t)) [] []
          (initial.prod (SubState.basis Database.empty)).matrix) ^ (2⁻¹ : ℝ) +
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ) := by
  let tape := fun f => if hf : f ∈ Frames then t ⟨f, hf⟩ else extend (framedSuffixes Inputs) u f
  let input := initial.prod (SubState.basis (Database.empty : Database Domain DigestBits))
  have b := sliceRun_bound (inside setup.pk prog) setup tape (signingTapeMemo Frames t)
    (jointTest setup Domain) Frames (rowTest_comparison _) prog
    depth work sign [] [] input.posSemidef
  refine le_trans (ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 2⁻¹))
    ((SliceBound.sign (s := s + 1) (some setup.publicSeed) (by omega) b).normalize
      (ENNReal.ofReal_le_one.2 input.trace_re_le_one))
  unfold fixedTapeMass
  rw [expectMass_def, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun key => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton,
    show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _, Nat.cast_pow, Nat.cast_ofNat]
  refine mul_le_mul_right ?_ _
  split
  · refine const_le _ fun F => ?_
    refine (stockRun_le_trace _ _ _ _ (start).posSemidef).trans_eq ?_
    simp only [input, SubState.matrix_prod, Matrix.trace_kronecker, SubState.trace_basis, mul_one]
  · rename_i diff
    erw [sliceRun_uniform (inside setup.pk prog) setup tape (signingTapeMemo Frames t) key
      (jointEvent setup Domain) (jointTest setup Domain) (rowTest_readsRows _) prog initial]
    refine mono _ fun F => ?_
    exact stockRun_le_fixedSlice (inside setup.pk prog) setup tape key t F sep diff
      (fun f hf => dite_eq_left hf) prog (Finset.Subset.refl _) [] []
      (signingLogTracks_empty _ _ _) (start).posSemidef

/-- Strong forgery on a sampled graph with an independent raw table. -/
@[expose] noncomputable def canonicalForgery (p : PublicKey → Program B A)
    (ρ : SubState A) : ℝ≥0∞ :=
  expectMass ($ᵗ Draw) fun z =>
    let env : Setup := ⟨z.1.1, z.1.2, z.2⟩
    rawStock (p env.pk) ρ env

open Classical in
private noncomputable def separatedStock (p : PublicKey → Program B A)
    (ρ : SubState A) : ℝ≥0∞ :=
  expectMass ($ᵗ Draw) fun z =>
    let env : Setup := ⟨z.1.1, z.1.2, z.2⟩
    if HashSeparation.Possible (env.publicSeed, env.pk.root) then 0 else rawStock (p env.pk) ρ env

variable (p : PublicKey → Program B A)

private theorem canonicalForgery_le_separated :
    canonicalForgery p initial ≤ separatedStock p initial + 1 / 2 ^ 165 := by
  classical
  let bad (z : Draw) := HashSeparation.Possible (z.1.2, z.2.1 (.structural topRoot))
  have charge : Pr{let z ← $ᵗ Draw}[bad z] ≤ 1 / 2 ^ 165 := by
    refine (public_pair_law HashSeparation.Possible).le.trans ?_
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using HashSeparation.prob_possible_le
  refine le_trans ?_ (add_le_add le_rfl charge)
  unfold canonicalForgery separatedStock
  rw [expectMass_def, expectMass_def, prEvent_eq_tsum_ite, ← tsum_add]
  refine tsum_le_tsum fun z => ?_
  by_cases sep : bad z
  · rw [ite_eq_left sep]
    refine le_trans ?_ le_add_self
    refine mul_le_of_le_one_right zero_le (const_le _ fun key => const_le _ fun F => ?_)
    exact (stockRun_le_trace _ _ _ _ (start).posSemidef).trans
      (ENNReal.ofReal_le_one.2 (start).trace_re_le_one)
  rw [ite_eq_right sep, add_zero]
  dsimp only
  split
  · exact False.elim (sep ‹_›)
  exact le_rfl

private theorem average_fixed {α : Type} (oa : ProbComp α) (f : α → ℝ≥0∞) {a b c : ℝ≥0∞}
    (h : ∀ x, f x ^ (2⁻¹ : ℝ) ≤ (a + c) ^ (2⁻¹ : ℝ) + b ^ (2⁻¹ : ℝ)) :
    expectMass oa f ^ (2⁻¹ : ℝ) ≤ (a + c) ^ (2⁻¹ : ℝ) + b ^ (2⁻¹ : ℝ) := by
  have hc : expectMass oa (fun _ => c) = c :=
    tsum_prEvent_mul_of_const_on_support oa (fun _ _ => rfl)
  rw [← hc]
  exact average oa f _ h

private theorem separatedStock_root_le {d Q s : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s) :
    separatedStock p initial ^ (2⁻¹ : ℝ) ≤
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) +
        meanGraph p initial .canonical jointTest) ^ (2⁻¹ : ℝ) +
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ) := by
  let : MeasurableSpace Draw := ⊤
  unfold separatedStock meanGraph
  simp only [lintegral_evalDist_eq_tsum]
  refine average ($ᵗ Draw) _ _ fun z => ?_
  let env : Setup := ⟨z.1.1, z.1.2, z.2⟩
  let pr := p env.pk
  split
  · rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    exact zero_le
  rename_i sep
  rw [rawStock_eq, graphRun_eq_completed_of_ignoresCache _ _
    (jointTest env (domain env.pk pr)) (rowTest_stable _)]
  refine average ($ᵗ (frames pr → HashOutput)) _ _ fun t => ?_
  rw [NonceCache.complete_empty]
  refine average_fixed _ _ fun u => ?_
  exact fixedTape_bound pr initial env t u sep (depth _) (work _) (sign _)

/-- The joint test pays each work-depth comparison once. The residual projected
mass counts verifier exceptions only on histories without fresh coverage. -/
theorem canonicalForgery_le (program : PublicKey → Program B A) (ρ : SubState A)
    {d Q s : ℕ}
    (depth : ∀ pk, (program pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (program pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (program pk).IsQueryChargeBound requests s)
    (cap : s ≤ 2 ^ 64) {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1)
    (m : ℕ) (hm : m + d ≤ 5183219916972321704) :
    canonicalForgery program ρ ≤
      (((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) +
        ((adaptivePrice κ m d Q + meanGraph program ρ .projected uncoveredTest) ^ (2⁻¹ : ℝ) +
          graphCharge d Q ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ) +
        ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ)) ^ 2 + 1 / 2 ^ 165 := by
  refine (canonicalForgery_le_separated ρ program).trans (add_le_add ?_ le_rfl)
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)]
  refine (separatedStock_root_le ρ program depth work sign).trans
    (add_le_add (ENNReal.rpow_le_rpow (add_le_add le_rfl ?_) (by norm_num)) le_rfl)
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)]
  have h := meanGraph_le program ρ jointTest (fun _ _ => rowTest_comparison _) depth work
  rw [meanGraph_joint_split] at h
  exact h.trans (add_le_add (ENNReal.rpow_le_rpow
    (add_le_add (meanMass_le_adaptivePrice program ρ depth work sign cap hκ m hm) le_rfl)
    (by norm_num)) le_rfl)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
