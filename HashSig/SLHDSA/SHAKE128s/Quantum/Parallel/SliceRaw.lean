/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceDomain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Domain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo

/-!
# Uniform raw tables on closed program domains

The patch is an identity in distribution for arbitrary mass observations of
the total byte function. The fallback agrees even outside the finite domain.
-/

public section
open Quantum MeasureTheory OracleSpec OracleComp
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open RandomizerGate ForsCoverage

local notation "extend" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-- Each program frame occurs among the framed suffixes of the raw input set. -/
theorem frames_subset_suffixes {B : ℕ} {A : QReg} (pk : PublicKey) (p : Program B A) :
    frames p ⊆ framedSuffixes (rawInputs pk p) := by
  intro f hf
  refine Finset.mem_filter.mpr ⟨?_, head_of_mem_frames p hf⟩
  have h : Hashing.randomizerInput 0 0 f ∈ rawInputs pk p :=
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)))
  simpa only [suffixDomain, prfSuffix_randomizerInput] using Finset.mem_image_of_mem prfSuffix h

/-- Exchange independent finite or countable samples before the observation. -/
theorem expectMass_swap {α β : Type} (a : ProbComp α) (b : ProbComp β) (f : α → β → ℝ≥0∞) :
    expectMass a (fun x => expectMass b (f x)) =
      expectMass b (fun y => expectMass a (fun x => f x y)) := by
  unfold expectMass
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

variable (R : Finset Bytes) {S : Finset Bytes} (key seed : Digest)
local notation "Closed" => closeRandomizerDomain R
local notation "Suffix" => framedSuffixes R

private theorem patch_extend (cover : S ⊆ Suffix) (t : S → HashOutput)
    (outside : Suffix → HashOutput) (base : Closed → HashOutput) :
    let tape := fun f => if hf : f ∈ S then t ⟨f, hf⟩ else extend Suffix outside f
    extend Closed (fun x => framedPatch tape key seed (extend Closed base) x.val) =
      framedPatch tape key seed (extend Closed base) := by
  classical
  intro tape
  funext x
  by_cases hx : x ∈ Closed
  · exact extendTable_subtype _ _ (⟨x, hx⟩ : Closed)
  have fallback : extend Closed base x = Classical.arbitrary HashOutput := by
    simp [OracleComp.extendTable, hx]
  rw [show extend Closed (fun y => framedPatch tape key seed (extend Closed base) y.val) x =
    Classical.arbitrary HashOutput by simp [OracleComp.extendTable, hx]]
  by_cases frame : framedKeyInput key seed x
  · obtain ⟨f, rfl, zero⟩ := frame
    have miss : f ∉ Suffix := fun hf => hx
      (randomizerInput_mem_closeRandomizerDomain R key seed (Finset.mem_filter.mp hf).1)
    rw [framedPatch_randomizerInput _ _ _ _ zero]
    simp [tape, show f ∉ S from fun h => miss (cover h), OracleComp.extendTable, miss]
  rw [framedPatch_of_not_framedKeyInput _ _ _ _ frame, fallback]

/-- A single uniform byte function can be generated from the signing tape,
independent outside answers and the additive raw table. -/
theorem rawTable_mass (cover : S ⊆ Suffix) (observe : (Bytes → HashOutput) → ℝ≥0∞) :
    expectMass ($ᵗ (Closed → HashOutput)) (fun raw => observe (extend Closed raw)) =
    expectMass ($ᵗ (S → HashOutput)) fun t =>
      expectMass ($ᵗ (Suffix → HashOutput)) fun outside =>
        let tape := fun f => if hf : f ∈ S then t ⟨f, hf⟩ else extend Suffix outside f
        expectMass ($ᵗ (Closed → DigestBits)) fun F =>
          observe (framedPatch tape key seed (rawBase Closed F)) := by
  classical
  let : MeasurableSpace ℝ≥0∞ := ⊤
  have law := evalDist_signingTape R key seed cover
    (fun _ raw => pure (observe (extend Closed raw)))
  have eq := congrArg (fun μ : Measure ℝ≥0∞ => ∫⁻ z, z ∂μ) law
  simp only [lintegral_evalDist_eq_tsum] at eq
  simp_rw [tsum_prEvent_bind_mul, tsum_prEvent_pure_mul] at eq
  refine eq.symm.trans ?_
  apply congrArg (expectMass _)
  funext t
  apply congrArg (expectMass _)
  funext outside
  let e := Equiv.arrowCongr (Equiv.refl (↥Closed)) bitsEquiv
  refine (e.tsum_eq _).symm.trans ?_ |>.symm
  refine tsum_congr fun raw => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton,
    SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_congr e]
  have same : rawBase Closed (e raw) = extend Closed raw := by
    unfold rawBase
    congr 1
    funext x
    exact bitsEquiv.symm_apply_apply (raw x)
  dsimp only
  rw [same, patch_extend R key seed cover t outside raw]

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
