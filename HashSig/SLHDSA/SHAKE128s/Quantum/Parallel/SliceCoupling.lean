/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceMean
public import HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Domain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Domain

/-!
# Joint law of the signing tape and framed oracle answers

A uniform raw table determines both the signing memo and the answers on
the secret slice. Equivalently, draw the signing frames first, complete
the other framed suffixes independently, then patch a fresh raw table.
The equality holds for any observation of the memo and the entire table.
-/

public section
open Quantum OracleComp OracleSpec
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open RandomizerGate
local notation "extend" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

variable (D : Finset Bytes) (key seed : Digest)

/-- Suffixes that the framed overlay can replace on the closed raw domain. -/
@[expose] def framedSuffixes : Finset Bytes :=
  (suffixDomain D).filter fun f => f.head? = some 0

private def inclusion {S F : Finset Bytes} (h : S ⊆ F) : S ↪ F :=
  ⟨fun f => ⟨f.val, h f.property⟩, fun _ _ e => Subtype.ext (congrArg (fun x : F => x.val) e)⟩

/-- Every framed suffix selects one distinct raw address for the fixed key and seed. -/
noncomputable def framedAddress : framedSuffixes D ↪ closeRandomizerDomain D :=
  (inclusion (show framedSuffixes D ⊆ suffixDomain D from Finset.filter_subset _ _)).trans
    (suffixEmbedding D key seed)

/-- The address at each framed suffix uses the same key and public seed. -/
theorem framedAddress_val (f : framedSuffixes D) :
    (framedAddress D key seed f).val = Hashing.randomizerInput key seed f.val := by rfl

private theorem framedPatch_eq_replace (t : framedSuffixes D → HashOutput)
    (base : closeRandomizerDomain D → HashOutput) :
    (fun x : closeRandomizerDomain D =>
      framedPatch (extend (framedSuffixes D) t) key seed
        (extend (closeRandomizerDomain D) base) x.val) =
    replaceTableSlice (framedAddress D key seed) t base := by
  classical
  funext x
  by_cases hx : x ∈ Set.range (framedAddress D key seed)
  · obtain ⟨f, rfl⟩ := hx
    rw [replaceTableSlice_apply]
    change framedPatch _ _ _ _ (Hashing.randomizerInput key seed f.val) = _
    rw [framedPatch_randomizerInput _ _ _ _ (Finset.mem_filter.mp f.property).2]
    simp [OracleComp.extendTable, f.property]
  · rw [replaceTableSlice_of_not_mem _ _ _ hx, framedPatch_of_not_framedKeyInput]
    · simp [OracleComp.extendTable, x.property]
    rintro ⟨f, hf, hzero⟩
    have hs : prfSuffix x.val ∈ suffixDomain D := by
      rw [← suffixDomain_closeRandomizerDomain D]
      exact Finset.mem_image_of_mem prfSuffix x.property
    rw [hf, prfSuffix_randomizerInput] at hs
    exact hx ⟨⟨f, Finset.mem_filter.mpr ⟨hs, hzero⟩⟩, Subtype.ext hf.symm⟩

/-- The signing tape and the patched raw oracle have the law of a uniform
oracle paired with its own framed entries. The observation may use both. -/
theorem evalDist_framedPatch {α : Type} [MeasurableSpace α]
    (observe : (framedSuffixes D → HashOutput) → (closeRandomizerDomain D → HashOutput) →
      ProbComp α) :
    𝒟[do
      let t ← $ᵗ (framedSuffixes D → HashOutput)
      let base ← $ᵗ (closeRandomizerDomain D → HashOutput)
      observe t (fun x => framedPatch (extend (framedSuffixes D) t) key seed
        (extend (closeRandomizerDomain D) base) x.val)] =
    𝒟[do
      let raw ← $ᵗ (closeRandomizerDomain D → HashOutput)
      observe (fun f => raw (framedAddress D key seed f)) raw] := by
  simp_rw [framedPatch_eq_replace]
  exact evalDist_replaceTableSlice (framedAddress D key seed) observe

private theorem extend_replace {S F : Finset Bytes} (h : S ⊆ F)
    (t : S → HashOutput) (outside : F → HashOutput) :
    extend F (replaceTableSlice (inclusion h) t outside) =
      fun f => if hf : f ∈ S then t ⟨f, hf⟩ else extend F outside f := by
  classical
  funext f
  by_cases hs : f ∈ S
  · simp only [OracleComp.extendTable, hs, h hs, dite_true]
    exact replaceTableSlice_apply (inclusion h) t outside ⟨f, hs⟩
  · simp only [OracleComp.extendTable, hs, dite_false]
    split
    · apply replaceTableSlice_of_not_mem
      rintro ⟨g, eq⟩
      have e : g.val = f := congrArg (fun x : F => x.val) eq
      exact hs (e ▸ g.property)
    · rfl

/-- Draw the signing tape on `S` and fill other suffixes independently. The resulting
memo and raw oracle have exactly the law obtained by reading both from one uniform table.
Each signing frame keeps the same raw answer across repeated requests and direct queries. -/
theorem evalDist_signingTape {α : Type} [MeasurableSpace α] {S : Finset Bytes}
    (cover : S ⊆ framedSuffixes D)
    (observe : (Bytes → Digest) → (closeRandomizerDomain D → HashOutput) → ProbComp α) :
    𝒟[do
      let t ← $ᵗ (S → HashOutput)
      let outside ← $ᵗ (framedSuffixes D → HashOutput)
      let base ← $ᵗ (closeRandomizerDomain D → HashOutput)
      let tape := fun f => if hf : f ∈ S then t ⟨f, hf⟩ else extend (framedSuffixes D) outside f
      observe (signingTapeMemo S t) fun x =>
        framedPatch tape key seed (extend (closeRandomizerDomain D) base) x.val] =
    𝒟[do
      let raw ← $ᵗ (closeRandomizerDomain D → HashOutput)
      observe (signingTapeMemo S fun f =>
        raw (framedAddress D key seed ⟨f.val, cover f.property⟩))
        raw] := by
  refine Eq.trans ?_ (evalDist_framedPatch D key seed fun allFrames raw =>
    observe (signingTapeMemo S fun f => allFrames (inclusion cover f)) raw)
  have e := evalDist_replaceTableSlice (R := HashOutput) (inclusion cover)
    (fun t allFrames => do
      let base ← $ᵗ (closeRandomizerDomain D → HashOutput)
      observe (signingTapeMemo S t) fun x =>
        framedPatch (extend (framedSuffixes D) allFrames) key seed
          (extend (closeRandomizerDomain D) base) x.val)
  simp_rw [extend_replace] at e
  exact e

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
