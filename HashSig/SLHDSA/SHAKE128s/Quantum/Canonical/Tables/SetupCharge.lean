/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Setup
import HashSig.SLHDSA.SHAKE128s.Proof.SecretGuessCharge

/-!
# The probability of excluded canonical setups

A canonical setup is good when the PRF seed differs from the public seed and
the public key separates the digest and graph inputs. The public root is a
coordinate of an independent uniform graph. Its joint law with the public seed
gives the separation bound.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open SLHDSA.SHAKE128s.CanonicalGraph

private theorem prEvent_uniform_snd {A B : Type} [SampleableType A] [SampleableType B]
    (p : B → Prop) :
    Pr{let z ← $ᵗ (A × B)}[p z.2] = Pr{let b ← $ᵗ B}[p b] :=
  (SampleableType.prEvent_uniformSample_equiv (Equiv.prodComm A B)
    (fun z => p z.1)).trans (SampleableType.prEvent_uniformSample_fst p)

private theorem prEvent_canonical_root (D : Finset Bytes) (p : Digest → Prop) :
    Pr{let data ← $ᵗ ((D → HashOutput) × (Cells × Padding))}[
      p (data.2.1 (.structural topRoot))] = Pr{let root ← $ᵗ Digest}[p root] := by
  rw [prEvent_uniform_snd (fun z : Cells × Padding => p (z.1 (.structural topRoot))),
    SampleableType.prEvent_uniformSample_fst (fun cells : Cells => p (cells (.structural topRoot)))]
  calc
    _ = Pr{let z ← $ᵗ (Digest × ({i : Node // i ≠ .structural topRoot} → Digest))}[p z.1] :=
      SampleableType.prEvent_uniformSample_equiv
        (Equiv.funSplitAt (Node.structural topRoot) Digest) (fun z => p z.1)
    _ = _ := SampleableType.prEvent_uniformSample_fst p

private theorem prEvent_seed_eq :
    Pr{let s ← $ᵗ (Digest × Digest)}[s.1 = s.2] ≤ 1 / ((2 ^ 128 : Nat) : ℝ≥0∞) := by
  refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst
    (fun s : Digest × Digest => s.1 = s.2) fun seed => ?_
  simpa only [eq_comm] using (SecretGuessCharge.prob_single_guess seed).le

open Classical in
/-- Under the canonical sampler, the probability of a setup outside the good event
is at most the sum of the seed-coincidence and address-prefix probabilities. -/
theorem lintegral_not_good_le (D : Finset Bytes) :
    letI : MeasurableSpace (Digest × Digest) := ⊤
    letI : MeasurableSpace ((D → HashOutput) × (Cells × Padding)) := ⊤
    ∫⁻ seeds, ∫⁻ data, (if (⟨seeds.1, seeds.2, data.2⟩ : Setup).Good then 0 else 1 : ℝ≥0∞)
      ∂𝒟[$ᵗ ((D → HashOutput) × (Cells × Padding))]
      ∂𝒟[$ᵗ (Digest × Digest)] ≤
      1 / ((2 ^ 128 : Nat) : ℝ≥0∞) + 1 / ((2 ^ 165 : Nat) : ℝ≥0∞) := by
  classical
  let Data := (D → HashOutput) × (Cells × Padding)
  let : MeasurableSpace (Digest × Digest) := ⊤
  let : MeasurableSpace Data := ⊤
  let bad (z : (Digest × Digest) × Data) := ¬ (⟨z.1.1, z.1.2, z.2.2⟩ : Setup).Good
  have event :
      (∫⁻ seeds, ∫⁻ data, (if bad (seeds, data) then 1 else 0 : ℝ≥0∞)
        ∂𝒟[$ᵗ Data] ∂𝒟[$ᵗ (Digest × Digest)]) =
      Pr{let z ← $ᵗ ((Digest × Digest) × Data)}[bad z] := by
    rw [SampleableType.prEvent_uniformSample_prod, prEvent_bind_of_discrete]
    apply lintegral_congr
    intro seeds
    rw [prEvent_eq_evalDist_of_discrete]
    simpa only [Set.indicator, Set.mem_ofPred_eq, one_mul] using
      (lintegral_indicator_const (μ := 𝒟[$ᵗ Data])
        (s := {data | bad (seeds, data)}) MeasurableSet.of_discrete 1)
  have seedEq :
      Pr{let z ← $ᵗ ((Digest × Digest) × Data)}[z.1.1 = z.1.2] ≤
        1 / ((2 ^ 128 : Nat) : ℝ≥0∞) :=
    (SampleableType.prEvent_uniformSample_fst (fun s : Digest × Digest => s.1 = s.2)
    ).le.trans prEvent_seed_eq
  have possible :
      Pr{let z ← $ᵗ ((Digest × Digest) × Data)}[
        HashSeparation.Possible (z.1.2, z.2.2.1 (.structural topRoot))] ≤
      1 / ((2 ^ 165 : Nat) : ℝ≥0∞) := by
    refine le_trans (le_of_eq ?_) HashSeparation.prob_possible_le
    rw [SampleableType.prEvent_uniformSample_prod (α := Digest × Digest) (β := Data),
      SampleableType.prEvent_uniformSample_prod (α := Digest) (β := Digest)]
    have root (seed : Digest) :
        ((fun data : Data => (seed, data.2.1 (.structural topRoot))) <$> ($ᵗ Data)) =ᵈ
          ((fun digest : Digest => (seed, digest)) <$> ($ᵗ Digest)) := by
      apply EvalDistEq.of_forall_prEvent_eq
      intro e
      simp only [prEvent_map]
      exact prEvent_canonical_root D (fun digest => e (seed, digest))
    have pub : (Prod.snd <$> ($ᵗ (Digest × Digest) : ProbComp _)) =ᵈ
        ($ᵗ Digest : ProbComp _) := by
      apply EvalDistEq.of_forall_prEvent_eq
      intro e
      rw [prEvent_map, prEvent_uniform_snd]
    have law : (do let seeds ← $ᵗ (Digest × Digest)
                   (fun data : Data => (seeds.2, data.2.1 (.structural topRoot))) <$> ($ᵗ Data)
                   : ProbComp _) =ᵈ
        (do let seed ← $ᵗ Digest
            (fun digest : Digest => (seed, digest)) <$> ($ᵗ Digest) : ProbComp _) := by
      refine (EvalDistEq.bind_right ($ᵗ (Digest × Digest) : ProbComp _)
        (fun seeds => root seeds.2)).trans ?_
      simpa only [bind_map_left] using pub.bind_left
        (fun seed => (fun digest : Digest => (seed, digest)) <$> ($ᵗ Digest))
    simpa only [prEvent_norm] using law.prEvent_eq HashSeparation.Possible
  simp only [show ∀ (seeds : Digest × Digest) (data : Data),
      (if (⟨seeds.1, seeds.2, data.2⟩ : Setup).Good then 0 else 1 : ℝ≥0∞) =
      (if bad (seeds, data) then 1 else 0) from fun seeds data => by
        simp only [bad, ite_not]]
  rw [event]
  refine (prEvent_mono _ bad
    (fun z => z.1.1 = z.1.2 ∨ HashSeparation.Possible (z.1.2, z.2.2.1 (.structural topRoot)))
    (fun z h => by simpa only [bad, Setup.Good, Setup.pk, not_and_or, not_not] using h)).trans ?_
  exact (prEvent_or_le _ _ _).trans (add_le_add seedEq possible)

open Classical in
/-- A unit-bounded weight over the canonical sampler is bounded by its good-setup
contribution plus the probability of the excluded setups. -/
theorem lintegral_le_good_add_charge (D : Finset Bytes)
    (weight : Setup → (D → HashOutput) → ℝ≥0∞)
    (weight_le_one : ∀ setup base, weight setup base ≤ 1) :
    letI : MeasurableSpace (Digest × Digest) := ⊤
    letI : MeasurableSpace ((D → HashOutput) × (Cells × Padding)) := ⊤
    (∫⁻ seeds, ∫⁻ data, weight ⟨seeds.1, seeds.2, data.2⟩ data.1
      ∂𝒟[$ᵗ ((D → HashOutput) × (Cells × Padding))]
      ∂𝒟[$ᵗ (Digest × Digest)]) ≤
    (∫⁻ seeds, ∫⁻ data, if (⟨seeds.1, seeds.2, data.2⟩ : Setup).Good then
        weight ⟨seeds.1, seeds.2, data.2⟩ data.1 else 0
      ∂𝒟[$ᵗ ((D → HashOutput) × (Cells × Padding))]
      ∂𝒟[$ᵗ (Digest × Digest)]) +
      (1 / ((2 ^ 128 : Nat) : ℝ≥0∞) + 1 / ((2 ^ 165 : Nat) : ℝ≥0∞)) := by
  classical
  let Data := (D → HashOutput) × (Cells × Padding)
  let : MeasurableSpace (Digest × Digest) := ⊤
  let : MeasurableSpace Data := ⊤
  let setup (seeds : Digest × Digest) (data : Data) : Setup := ⟨seeds.1, seeds.2, data.2⟩
  let keep seeds data := if (setup seeds data).Good then weight (setup seeds data) data.1 else 0
  let charge seeds data : ℝ≥0∞ := if (setup seeds data).Good then 0 else 1
  calc
    _ ≤ ∫⁻ seeds, ∫⁻ data, keep seeds data + charge seeds data
        ∂𝒟[$ᵗ Data] ∂𝒟[$ᵗ (Digest × Digest)] := by
      refine lintegral_mono fun seeds => lintegral_mono fun data => ?_
      by_cases h : (setup seeds data).Good
      · simp only [keep, charge, h, ite_true, add_zero, setup, le_refl]
      · simpa only [keep, charge, h, ite_false, zero_add] using
          weight_le_one (setup seeds data) data.1
    _ = (∫⁻ seeds, ∫⁻ data, keep seeds data ∂𝒟[$ᵗ Data] ∂𝒟[$ᵗ (Digest × Digest)]) +
        (∫⁻ seeds, ∫⁻ data, charge seeds data ∂𝒟[$ᵗ Data] ∂𝒟[$ᵗ (Digest × Digest)]) := by
      simp_rw [lintegral_add_left Measurable.of_discrete]
    _ ≤ _ := add_le_add le_rfl (lintegral_not_good_le D)

end SLHDSA.SHAKE128s.CanonicalOverlay
