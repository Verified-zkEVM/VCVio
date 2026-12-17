/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TerminalHybrid
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TerminalCoverage
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsAdaptiveCertificate

/-!
# Mean terminal mass in the canonical graph experiment

The terminal test may depend on the setup. Both experiments start from
the same public program and the empty compressed database. The comparison
uses separate limits on total evaluations and on sequential batch calls.
-/

public section
open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage

local notation "Draw" => (Digest × Digest) × (Cells × Padding)
variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)

/-- Mean mass of a terminal test with the chosen direct-call semantics. -/
@[expose] noncomputable def meanGraph (view : GraphView) (test : Setup → ∀ D, Terminal D) : ℝ≥0∞ :=
  letI : MeasurableSpace Draw := ⊤
  ∫⁻ z, let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
        let prog := p setup.pk
        graphRun (inside setup.pk prog) setup (frames prog) view (test setup _) prog
          (fun _ => none) [] [] (initial.prod (SubState.basis Database.empty)).matrix ∂𝒟[$ᵗ Draw]

/-- Canonical setup averaging preserves the depth comparison for a shared test. -/
theorem meanGraph_root_le (test : Setup → ∀ D, Terminal D)
    (valid : ∀ setup D U y c h log, RootComparison (test setup D U y c h log))
    {d : ℕ} (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d) :
    meanGraph p initial .canonical test ^ (2⁻¹ : ℝ) ≤
      meanGraph p initial .projected test ^ (2⁻¹ : ℝ) +
        (d * meanBatchError p initial) ^ (2⁻¹ : ℝ) := by
  let : MeasurableSpace Draw := ⊤
  unfold meanGraph meanBatchError
  rw [← lintegral_const_mul _ measurable_from_top]
  simp only [lintegral_evalDist_eq_tsum]
  refine rpow_inv_two_tsum_mul_le_of_le_add _ _ _ _ fun z => ?_
  let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
  let prog := p setup.pk
  exact graphRun_root_le (inside setup.pk prog) setup (frames prog)
    (test setup _) (valid setup _) prog (depth _) (fun _ => none) [] []
      (initial.prod (SubState.basis Database.empty))

/-- Squared comparison cost for d sequential batches and Q direct evaluations. -/
@[expose] noncomputable def graphCharge (d Q : ℕ) : ℝ≥0∞ :=
  d * (6000000000000000001 / 10 ^ 18 / 2 ^ 128 * Q + 1 / 2 ^ 165)

/-- The depth and work comparison allows arbitrary adaptive signing. -/
theorem meanGraph_le (test : Setup → ∀ D, Terminal D)
    (valid : ∀ setup D U y c h log, RootComparison (test setup D U y c h log))
    {d Q : ℕ} (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q) :
    meanGraph p initial .canonical test ^ (2⁻¹ : ℝ) ≤
      meanGraph p initial .projected test ^ (2⁻¹ : ℝ) + graphCharge d Q ^ (2⁻¹ : ℝ) :=
  (meanGraph_root_le p initial test valid depth).trans (add_le_add le_rfl
    (ENNReal.rpow_le_rpow (mul_le_mul_right (meanBatchError_le p initial work) _) (by norm_num)))

/-- Fresh coverage in the full canonical graph with the deferred signing service. -/
@[expose] noncomputable def canonicalCoverage : ℝ≥0∞ := meanGraph p initial .canonical coverageTest

/-- The reference side of the terminal comparison is exactly the projected mean. -/
theorem meanGraph_projected_coverage :
    meanGraph p initial .projected coverageTest = meanMass p initial := by
  unfold meanGraph meanMass
  refine lintegral_congr fun z => ?_
  let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
  let prog := p setup.pk
  exact graphRun_projected_eq (inside setup.pk prog) setup (frames prog) prog 0
    (fun _ => none) [] [] (initial.prod (SubState.basis Database.empty))

/-- Transfer any projected coverage estimate through the common signing service. -/
theorem canonicalCoverage_root_le {d Q : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q) :
    canonicalCoverage p initial ^ (2⁻¹ : ℝ) ≤
      meanMass p initial ^ (2⁻¹ : ℝ) + graphCharge d Q ^ (2⁻¹ : ℝ) := by
  rw [← meanGraph_projected_coverage]
  exact meanGraph_le p initial coverageTest
    (fun setup D => coverageTest_comparison (D := D) setup) depth work

/-- A closed coverage bound including guard crossings and exceptional public prefixes. -/
theorem canonicalCoverage_le {d Q s : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s)
    (cap : s ≤ 2 ^ 64) {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1)
    (m : ℕ) (hm : m + d ≤ 5183219916972321704) :
    canonicalCoverage p initial ≤
      (adaptivePrice κ m d Q ^ (2⁻¹ : ℝ) + graphCharge d Q ^ (2⁻¹ : ℝ)) ^ 2 := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)]
  exact (canonicalCoverage_root_le p initial depth work).trans (add_le_add (ENNReal.rpow_le_rpow
    (meanMass_le_adaptivePrice p initial depth work sign cap hκ m hm) (by norm_num)) le_rfl)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
