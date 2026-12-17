/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TerminalCertificate

/-!
# Parallel terminal comparison regressions

The work and depth comparison uses the public program alone. Signing
budgets enter only when instantiating the coverage certificate.

Requiring a signing cap in the comparison itself would invalidate the first check.
-/

public section
open Quantum SLHDSA.SHAKE128s
open CanonicalOverlay CanonicalOverlay.Wire
open scoped ENNReal

variable {B : ℕ} {A : QReg} (p : PublicKey → Program B A) (initial : SubState A)

example (depth : ∀ pk, (p pk).IsQueryChargeBound rounds 0) :
    canonicalCoverage p initial = meanMass p initial := by
  rw [← meanGraph_projected_coverage]
  unfold canonicalCoverage meanGraph
  refine MeasureTheory.lintegral_congr fun z => ?_
  let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
  let prog := p setup.pk
  exact graphRun_eq_of_no_rounds (inside setup.pk prog) setup (frames prog)
    (coverageTest setup _) prog (depth _) (fun _ => none) [] []
    (initial.prod (SubState.basis Database.empty)).matrix

example (d Q : ℕ) (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q) :
    canonicalCoverage p initial ^ (2⁻¹ : ℝ) ≤ meanMass p initial ^ (2⁻¹ : ℝ) +
      (d * (6000000000000000001 / 10 ^ 18 / 2 ^ 128 * Q + 1 / 2 ^ 165)) ^ (2⁻¹ : ℝ) :=
  canonicalCoverage_root_le p initial depth work

example (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    canonicalCoverage p initial < 462624 / 10 ^ 12 :=
  canonicalCoverage_work64_depth40 p initial depth work sign

example (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 80))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    canonicalCoverage p initial < 307799 / 10 ^ 7 :=
  canonicalCoverage_work80_depth40 p initial depth work sign
