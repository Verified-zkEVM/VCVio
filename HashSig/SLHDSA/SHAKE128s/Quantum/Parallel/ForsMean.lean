/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsCertificate

/-!
# Averaging parallel coverage over the canonical setup

The top root and public seed form a uniform pair. Charging the exceptional
prefixes suffices even when the randomizer seed equals the public seed.
-/

public section
open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage

local notation "Draw" => (Digest × Digest) × (Cells × Padding)

/-- The public pair is uniform under the canonical seed and graph draw. -/
theorem public_pair_law (p : Digest × Digest → Prop) :
    Pr{let z ← $ᵗ Draw}[p (z.1.2, z.2.1 (.structural topRoot))] =
      Pr{let z ← $ᵗ (Digest × Digest)}[p z] := by
  classical
  let split := Equiv.funSplitAt (Node.structural topRoot) Digest
  let e := (Equiv.prodCongr (Equiv.prodComm Digest Digest)
    ((Equiv.prodCongr split (Equiv.refl Padding)).trans (Equiv.prodAssoc _ _ _))).trans
      (Equiv.prodProdProdComm _ _ _ _)
  exact (SampleableType.prEvent_uniformSample_equiv e (fun z => p z.1)).trans
    (SampleableType.prEvent_uniformSample_fst p)

variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)

/-- Unstopped coverage in the projected deferred experiment on uniform canonical setups. -/
@[expose] noncomputable def meanMass : ℝ≥0∞ :=
  letI : MeasurableSpace Draw := ⊤
  ∫⁻ z, let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
        fullMass setup (p setup.pk) initial ∂𝒟[$ᵗ Draw]

/-- A uniform estimate on separated setups extends to the entire canonical draw. -/
theorem meanMass_le_add_prefix {b : ℝ≥0∞}
    (good : ∀ setup : Setup, ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root) →
      fullMass setup (p setup.pk) initial ≤ b) :
    meanMass p initial ≤ b + 1 / 2 ^ 165 := by
  classical
  let : MeasurableSpace Draw := ⊤
  let bad (z : Draw) := HashSeparation.Possible (z.1.2, z.2.1 (.structural topRoot))
  have charge : Pr{let z ← $ᵗ Draw}[bad z] ≤ 1 / 2 ^ 165 := by
    refine (public_pair_law HashSeparation.Possible).le.trans ?_
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using HashSeparation.prob_possible_le
  rw [prEvent_eq_evalDist_of_discrete] at charge
  calc
    _ ≤ ∫⁻ z, b + {z | bad z}.indicator (fun _ => (1 : ℝ≥0∞)) z ∂𝒟[$ᵗ Draw] := by
      apply lintegral_mono
      intro z
      dsimp only
      let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
      by_cases h : bad z
      · rw [Set.indicator_of_mem (show z ∈ {z | bad z} from h)]
        refine le_trans ?_ le_add_self
        exact (full_le_trace (inside setup.pk (p setup.pk)) setup (frames (p setup.pk))
          (p setup.pk) 0 (fun _ => none) [] [] (initial.prod (SubState.basis Database.empty))).trans
            (ENNReal.ofReal_le_one.mpr (SubState.trace_re_le_one _))
      · exact (good setup h).trans le_self_add
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
      exact add_le_add (mul_le_of_le_one_right (by positivity) (measure_le_one _ _)) charge

/-- Parallel coverage on a random canonical setup under three independent pathwise limits. -/
theorem meanMass_le {q Q s : ℕ} (depth : ∀ pk, (p pk).IsQueryChargeBound rounds q)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s)
    (cap : s ≤ 2 ^ 64) {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) :
    meanMass p initial ≤ ((q : ℝ≥0∞) + 1) *
      ENNReal.ofReal (kappaGuardRate κ * harmonic q + liveScale) + Q * forsPointPrice κ q +
        (2 / 2 ^ 60 + 5 * Q / 2 ^ 128) + 1 / 2 ^ 165 :=
  meanMass_le_add_prefix p initial fun setup sep =>
    fullMass_le setup _ initial sep (work _) (sign _) cap (depth _) hκ

/-- Uniformly sampled setups, including prefix collisions, at the full signing horizon. -/
theorem meanMass_work40_depth16
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 16))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 40))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    meanMass p initial < 1747962 / 10 ^ 16 := by
  refine lt_of_le_of_lt (meanMass_le_add_prefix p initial fun setup sep =>
    (fullMass_work40_depth16 setup _ initial sep (depth _) (work _) (sign _)).le) ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
