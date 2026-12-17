/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceTape
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo

/-!
# Terminal tests with a secret randomizer slice

The uniform key is shared by every coherent batch, signing alias check
and terminal nonce check. The comparison allows arbitrary fixed outputs
on suffixes outside the signing frames.
-/

public section
open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage

/-- For incoming trace at most one, the root of the mean mass over keys is at most
√(ref + (s + 1)/2^128) + √(4dQ/2^128). -/
theorem SliceBound.normalize {d Q s : ℕ} {mass : Digest → ℝ≥0∞} {ref tr : ℝ≥0∞}
    (b : SliceBound d Q s mass ref tr) (ht : tr ≤ 1) :
    ((2 ^ 128 : ℝ≥0∞)⁻¹ * ∑' key, mass key) ^ (2⁻¹ : ℝ) ≤
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * (s + 1) + ref) ^ (2⁻¹ : ℝ) +
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ) := by
  have h : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  unfold SliceBound at b
  rw [ENNReal.mul_rpow_of_nonneg _ _ h]
  refine (mul_le_mul_right b _).trans ?_
  rw [mul_add, ← ENNReal.mul_rpow_of_nonneg _ _ h, ← ENNReal.mul_rpow_of_nonneg _ _ h]
  refine add_le_add (ENNReal.rpow_le_rpow ?_ h) (ENNReal.rpow_le_rpow ?_ h)
  · rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness),
      one_mul, add_comm]
    exact add_le_add (mul_le_mul_right (mul_le_of_le_one_right zero_le ht) _) le_rfl
  · exact mul_le_mul_right (mul_le_mul_right (mul_le_of_le_one_right zero_le ht) _) _

private theorem average {α : Type} (oa : ProbComp α) (f g : α → ℝ≥0∞) {a b : ℝ≥0∞}
    (h : ∀ x, f x ^ (2⁻¹ : ℝ) ≤ (a + g x) ^ (2⁻¹ : ℝ) + b ^ (2⁻¹ : ℝ)) :
    expectMass oa f ^ (2⁻¹ : ℝ) ≤
      (a + expectMass oa g) ^ (2⁻¹ : ℝ) + b ^ (2⁻¹ : ℝ) := by
  rw [add_expectMass]
  have H := rpow_inv_two_tsum_mul_le_of_le_add (fun x => Pr{let y ← oa}[y = x])
    f (fun x => a + g x) (fun _ => b) h
  have hc : expectMass oa (fun _ => b) = b :=
    tsum_prEvent_mul_of_const_on_support oa (fun _ _ => rfl)
  unfold expectMass at hc
  rw [hc] at H
  exact H

local notation "Draw" => (Digest × Digest) × (Cells × Padding)
variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)
    (outside : Bytes → HashOutput)

/-- Mean terminal mass with early acceptance on a public seed, signing or submission alias. -/
@[expose] noncomputable def meanSlice (test : Setup → ∀ D, Terminal D) : ℝ≥0∞ :=
  expectMass ($ᵗ Draw) fun z =>
    let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
    let prog := p setup.pk
    let S := frames prog
    expectMass ($ᵗ (S → HashOutput)) fun t =>
      let tape := fun f => if hf : f ∈ S then t ⟨f, hf⟩ else outside f
      (2 ^ 128 : ℝ≥0∞)⁻¹ * ∑' key,
        if some setup.publicSeed = some key then
          ENNReal.ofReal (initial.prod (SubState.basis
            (Database.empty : Database (domain setup.pk prog) DigestBits))).matrix.trace.re
        else sliceRun (inside setup.pk prog) setup tape (signingTapeMemo S t) key
          (test setup _) prog [] [] (initial.prod (SubState.basis Database.empty)).matrix

/-- The slice costs four per direct point times depth, with one alias
allowance per request, one for the public seed and one for the submission. -/
theorem meanSlice_root_le (test : Setup → ∀ D, Terminal D)
    (stable : ∀ setup D, Terminal.IgnoresCache (test setup D))
    (valid : ∀ setup D U y c h log, RootComparison (test setup D U y c h log))
    {d Q s : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s) :
    meanSlice p initial outside test ^ (2⁻¹ : ℝ) ≤
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) +
        meanGraph p initial .canonical test) ^ (2⁻¹ : ℝ) +
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ) := by
  let : MeasurableSpace Draw := ⊤
  unfold meanSlice meanGraph
  simp only [lintegral_evalDist_eq_tsum]
  refine average ($ᵗ Draw) _ _ fun z => ?_
  let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
  let prog := p setup.pk
  let S := frames prog
  rw [graphRun_eq_completed_of_ignoresCache _ _ _ (stable setup _)]
  refine average ($ᵗ (S → HashOutput)) _ _ fun t => ?_
  rw [NonceCache.complete_empty]
  let tape := fun f => if hf : f ∈ S then t ⟨f, hf⟩ else outside f
  let start := initial.prod (SubState.basis (Database.empty : Database (domain setup.pk prog)
    DigestBits))
  have b := sliceRun_bound (inside setup.pk prog) setup tape (signingTapeMemo S t)
    (test setup _) S (valid setup _) prog (depth _) (work _) (sign _)
    [] [] start.posSemidef
  exact (SliceBound.sign (s := s + 1) (some setup.publicSeed) (by omega) b).normalize
    (ENNReal.ofReal_le_one.2 start.trace_re_le_one)

/-- Suffixes outside the signing frames may be supplied by an independently
sampled table of any finite size, with an arbitrary decoding function. -/
theorem meanSlice_sampled_root_le (test : Setup → ∀ D, Terminal D)
    (stable : ∀ setup D, Terminal.IgnoresCache (test setup D))
    (valid : ∀ setup D U y c h log, RootComparison (test setup D U y c h log))
    {α : Type} (draw : ProbComp α)
    (decode : α → Bytes → HashOutput) {d Q s : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s) :
    expectMass draw (fun x => meanSlice p initial (decode x) test) ^ (2⁻¹ : ℝ) ≤
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) +
        meanGraph p initial .canonical test) ^ (2⁻¹ : ℝ) +
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ) := by
  have hc : expectMass draw (fun _ => meanGraph p initial .canonical test) =
      meanGraph p initial .canonical test :=
    tsum_prEvent_mul_of_const_on_support draw (fun _ _ => rfl)
  rw [← hc]
  exact average draw _ _ fun x =>
    meanSlice_root_le p initial (decode x) test stable valid depth work sign

/-- One common terminal test pays the graph and secret-slice comparisons once each.
The projected mean may bound a joint event. The two alias checks and all signing
requests share a single allowance inside the reference square root. -/
theorem meanSlice_le_of_projected (test : Setup → ∀ D, Terminal D)
    (stable : ∀ setup D, Terminal.IgnoresCache (test setup D))
    (valid : ∀ setup D U y c h log, RootComparison (test setup D U y c h log))
    {α : Type} (draw : ProbComp α) (decode : α → Bytes → HashOutput) {d Q s : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s)
    {price : ℝ≥0∞} (bound : meanGraph p initial .projected test ≤ price) :
    expectMass draw (fun x => meanSlice p initial (decode x) test) ^ (2⁻¹ : ℝ) ≤
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) +
        (price ^ (2⁻¹ : ℝ) + graphCharge d Q ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ) +
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ) := by
  refine (meanSlice_sampled_root_le p initial test stable valid draw decode depth work sign).trans
    (add_le_add (ENNReal.rpow_le_rpow (add_le_add le_rfl ?_) (by norm_num)) le_rfl)
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)]
  exact (meanGraph_le p initial test valid depth work).trans
    (add_le_add (ENNReal.rpow_le_rpow bound (by norm_num)) le_rfl)

/-- Coverage or early acceptance on a public seed, signing or submission alias. -/
@[expose] noncomputable def sliceCoverage : ℝ≥0∞ :=
  meanSlice p initial outside coverageTest

/-- The slice costs four per direct point times depth, with one alias
allowance per request, one for the public seed and one for the submission. -/
theorem sliceCoverage_root_le {d Q s : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s) :
    sliceCoverage p initial outside ^ (2⁻¹ : ℝ) ≤
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) +
        canonicalCoverage p initial) ^ (2⁻¹ : ℝ) +
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ) :=
  meanSlice_root_le p initial outside coverageTest (fun _ _ _ _ _ _ _ _ => rfl)
    (fun setup D => coverageTest_comparison (D := D) setup) depth work sign

/-- Suffixes outside the signing frames may be supplied by an independently
sampled table of any finite size, with an arbitrary decoding function. -/
theorem sliceCoverage_sampled_root_le {α : Type} (draw : ProbComp α)
    (decode : α → Bytes → HashOutput) {d Q s : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s) :
    expectMass draw (fun x => sliceCoverage p initial (decode x)) ^ (2⁻¹ : ℝ) ≤
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) +
        canonicalCoverage p initial) ^ (2⁻¹ : ℝ) +
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ) :=
  meanSlice_sampled_root_le p initial coverageTest (fun _ _ _ _ _ _ _ _ => rfl)
    (fun setup D => coverageTest_comparison (D := D) setup) draw decode depth work sign

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
