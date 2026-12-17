/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TableHybrid
public import HashSig.SLHDSA.SHAKE128s.Quantum.Structural.TargetSearch

/-!
# Parallel structural search in the SHAKE-128s canonical experiment

The history runtime keeps the signing ledger across all batches. The
verifier reads from the full overlay, including after the last batch.
-/

public section
open Quantum OracleComp MeasureTheory
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Parallel
open CanonicalTarget HiddenVerifier QuantumRuntime

variable {X : Type} [Fintype X] [DecidableEq X]
  {L : LocalSig} {Z : QReg → Type} {A : QReg}

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-- Parallel verifier target search with either depth and work caps or a width schedule. -/
theorem sum_uniformVerifierTargetHit_le (I : L.Interp) (address : X → Bytes)
    (setup : Setup) (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (D : Finset Bytes) (domain : canonicalDomain ⊆ D) (memo : Bytes → Digest)
    (x : QuantumComp L (spec X) Z A) (served : List HashOutput)
    (initial : SubState (A × Unit)) (forge : (Σ B, Z B) → Game.Forgery)
    {budget : ℝ≥0∞} (bound : WorkBound (direct X) (width X) x budget) :
    let : MeasurableSpace (List HashOutput × (Σ B, Z B)) := ⊤
    (∑ table : D → HashOutput, (Fintype.card (D → HashOutput) : ℝ≥0∞)⁻¹ *
      (terminal address setup memo (extendHashTable D table) I x served
        ).outcomeMeasure initial {b | VerifierTargetHit setup (extendHashTable D table)
          (forge b.2)}) ≤
      (((Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
        2 * budget / 2 ^ 64) ^ (2 : ℕ) := by
  refine sum_uniformVerifierTargetHit_le_of_patch setup separated D domain memo
    (fun b => terminal address setup memo b I x served) initial forge budget ?_
  intro base patched marked weight finite agree incidence sign events
  exact patched_root_le address setup memo I base patched marked weight _ finite (by finiteness)
    agree incidence sign events x served initial bound

open QuantumGame RandomizerGate

variable (I : L.Interp) (address : X → Bytes)
  (x : PublicKey → QuantumComp L (spec X) Z A)
  (initial : SubState (A × Unit)) (forge : (Σ B, Z B) → Game.Forgery) (D : Finset Bytes)

open Classical in
/-- Joint mass of prefix separation and a verifier target hit on the independent memo draw. -/
@[expose] noncomputable def targetMass : ℝ≥0∞ :=
  let : MeasurableSpace (List HashOutput × (Σ B, Z B)) := ⊤
  meanIndependentMemoMass D fun setup base memo =>
    if ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root) then
      (terminal address setup memo base I (x setup.pk) []).outcomeMeasure initial
        {b | VerifierTargetHit setup base (forge b.2)}
    else 0

/-- The common work bound survives averaging over the public seed, labels and memo. -/
theorem targetMass_le (domain : canonicalDomain ⊆ D) {budget : ℝ≥0∞}
    (cap : ∀ pk, WorkBound (direct X) (width X) (x pk) budget) :
    targetMass I address x initial forge D ≤
      (((Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
        2 * budget / 2 ^ 64) ^ (2 : ℕ) := by
  classical
  unfold targetMass
  apply meanIndependentMemoMass_le_of_tables
  intro seed labels memo
  let setup : Setup := ⟨seed, seed, labels⟩
  by_cases separated : ¬ HashSeparation.Possible (seed, (⟨seed, seed, labels⟩ : Setup).pk.root)
  · simp only [ite_eq_left separated]
    exact sum_uniformVerifierTargetHit_le I address setup separated (closeRandomizerDomain D)
      (domain.trans (subset_closeRandomizerDomain D)) memo (x setup.pk) [] initial forge (cap _)
  · simp only [ite_eq_right separated, mul_zero, Finset.sum_const_zero, zero_le]

private theorem root_le {u w : ℝ≥0∞} (h : u ≤ w ^ 2) : u ^ (2⁻¹ : ℝ) ≤ w := by
  rwa [ENNReal.rpow_inv_le_iff (by norm_num), ENNReal.rpow_two]

/-- Rational structural certificate with a natural upper bound on the geometric mean. -/
theorem targetMass_le_of_work_depth (domain : canonicalDomain ⊆ D) {d Q b : ℕ}
    (depth : ∀ pk, (x pk).IsQueryChargeBound (fun i => (direct X i).toNat) d)
    (work : ∀ pk, (x pk).IsQueryChargeBound (width X) Q) (h : d * Q ≤ b ^ 2) :
    targetMass I address x initial forge D ≤
      ((63 : ℝ≥0∞) / 2 ^ 64 + 2 * b / 2 ^ 64) ^ (2 : ℕ) := by
  refine (targetMass_le I address x initial forge D domain
    (fun pk => .points (depth pk) (work pk))).trans ?_
  have hroot : ((d : ℝ≥0∞) * Q) ^ (2⁻¹ : ℝ) ≤ b := root_le (by exact_mod_cast h)
  have hv : ((Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) ≤ 63 / 2 ^ 64 := by
    apply root_le
    rw [Bridge.verifierCap_eq]
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  gcongr

end SLHDSA.SHAKE128s.CanonicalOverlay.Parallel
