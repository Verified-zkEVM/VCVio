/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceCoupling
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.WireTarget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Domain

/-!
# A common raw address domain for parallel programs

One finite set contains every canonical input, every direct address and
the digest reads of every reachable frame. Each such frame indexes the
same suffix tape for all public keys and secret randomizer keys.
-/

public section
open Quantum
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp RandomizerGate

variable {B : ℕ} {A : QReg}

private theorem framed {m : Message} {f : Bytes} (h : f ∈ m.frame.toList.toFinset) :
    f.head? = some 0 :=
  head?_eq_of_frame_eq_some (request := m) (by simpa using h)

/-- The frame set contains only pure-mode encodings, including the submitted message. -/
theorem head_of_mem_frames (p : Program B A) {f : Bytes} (hf : f ∈ frames p) :
    f.head? = some 0 := by
  induction p using QuantumComp.inductionOn with
  | pure A y => exact framed (m := y.message) hf
  | primBind A o next ih =>
    let : Finite (operations.Outcome o) := o.property
    let := Fintype.ofFinite (operations.Outcome o)
    change f ∈ Finset.univ.biUnion (fun z : operations.Outcome o => frames (next z)) at hf
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hf
    exact ih z hz
  | queryBind A i E e next ih =>
    cases i with
    | inl k => exact ih () hf
    | inr m =>
      rw [frames_sign m E e next] at hf
      rcases Finset.mem_union.mp hf with h | h
      · exact framed (m := m) h
      obtain ⟨sig, _, hs⟩ := Finset.mem_biUnion.mp h
      exact ih (sig.map Signature.toBytes) hs

variable (p : PublicKey → Program B A)

private noncomputable def inputs (z : Digest × Digest) : Finset Bytes :=
  let pk : PublicKey := ⟨z.1, z.2⟩
  domain pk (p pk) ∪ (frames (p pk)).image (Hashing.randomizerInput 0 0)

/-- One raw domain before closure under the choice of randomizer key and public seed.
The zero prefixes supply a representative for each signing suffix. -/
noncomputable def jointDomain : Finset Bytes :=
  canonicalDomain ∪ Finset.univ.biUnion (inputs p)

/-- The closed domain contains every structural address. -/
theorem canonical_subset_joint : canonicalDomain ⊆ closeRandomizerDomain (jointDomain p) :=
  Finset.subset_union_left.trans (subset_closeRandomizerDomain _)

private theorem local_subset (pk : PublicKey) :
    domain pk (p pk) ∪ (frames (p pk)).image (Hashing.randomizerInput 0 0) ⊆ jointDomain p := by
  have h := Finset.subset_biUnion_of_mem (inputs p) (Finset.mem_univ (pk.seed, pk.root))
  exact h.trans Finset.subset_union_right

/-- Direct inputs and all the program's message digest addresses are in the closed domain. -/
theorem domain_subset_joint (pk : PublicKey) :
    domain pk (p pk) ⊆ closeRandomizerDomain (jointDomain p) :=
  (Finset.subset_union_left.trans (local_subset p pk)).trans (subset_closeRandomizerDomain _)

/-- Every public program uses signing frames covered by the common framed tape. -/
theorem frames_subset_joint (pk : PublicKey) :
    frames (p pk) ⊆ framedSuffixes (jointDomain p) := by
  intro f hf
  have h := local_subset p pk (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
  refine Finset.mem_filter.mpr ⟨?_, head_of_mem_frames _ hf⟩
  simpa only [suffixDomain, prfSuffix_randomizerInput] using Finset.mem_image_of_mem prfSuffix h

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
