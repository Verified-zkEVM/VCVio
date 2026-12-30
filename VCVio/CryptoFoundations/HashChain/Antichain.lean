/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.CryptoFoundations.HashChain.Extraction
public import Mathlib.Order.Antichain

/-!
# Structural extraction from antichain chain payloads

Accepted digit functions are incomparable in the pointwise order.
A payload reaching the honest terminals either matches the revealed payload, first merges
with an honest chain, or supplies an earlier canonical coordinate.
The earlier coordinate alone carries no claim of secrecy or unpredictability.
-/

public section

namespace HashChain

universe u v

variable {n : Nat} {I : Type u} {D : Type v}

/-- A first merge on one actual candidate suffix, including every earlier unequal prefix.

The relation is exposed so ordinary consumers can inspect its full same-address witness.
-/
@[expose] def FirstMerge (height : Fin n → Nat) (address : Fin n → Nat → I)
    (step : I → D → Option D) (honest : Fin n → Nat → D)
    (digits : Fin n → Nat) (values : Fin n → D) : Prop :=
  ∃ i, let labels := (List.range' (digits i) (height i - digits i)).map (address i)
    ∃ (k : Nat) (_hk : k < labels.length) (value : D),
      (labels.take k).foldlM (fun value label => step label value) (values i) = some value ∧
      value ≠ honest i (digits i + k) ∧
      step (address i (digits i + k)) value = some (honest i (digits i + k + 1)) ∧
      step (address i (digits i + k)) (honest i (digits i + k)) =
        some (honest i (digits i + k + 1)) ∧
      ∀ j, j ≤ k → ∃ earlierValue : D,
        (labels.take j).foldlM (fun value label => step label value) (values i) =
          some earlierValue ∧ earlierValue ≠ honest i (digits i + j)

-- Shift the existing chain theorem to the candidate digit, retaining its literal suffix fold.
private theorem same_or_merge_at (height : Fin n → Nat) (address : Fin n → Nat → I)
    (step : I → D → Option D) (honest : Fin n → Nat → D)
    (settled : ∀ i k, k < height i →
      step (address i k) (honest i k) = some (honest i (k + 1)))
    (digits : Fin n → Nat) (values : Fin n → D) (i : Fin n)
    (bound : digits i ≤ height i)
    (reaches : ((List.range' (digits i) (height i - digits i)).map (address i)).foldlM
      (fun value label => step label value) (values i) = some (honest i (height i))) :
    values i = honest i (digits i) ∨ FirstMerge height address step honest digits values := by
  refine (foldlM_eq_some_same_or_first_merge step
    ((List.range' (digits i) (height i - digits i)).map (address i))
    (fun k => honest i (digits i + k)) (fun k hk => ?_) (values i)
    (by simpa [Nat.add_sub_of_le bound] using reaches)).imp (by simp) ?_
  · simpa [Nat.add_assoc] using
      settled i (digits i + k) (Nat.add_lt_of_lt_sub' (by simpa using hk))
  · rintro ⟨k, hk, value, prefixRun, different, merged, honestStep, prior⟩
    exact ⟨i, k, hk, value, prefixRun, different, by simpa [Nat.add_assoc] using merged,
      by simpa [Nat.add_assoc] using honestStep, prior⟩

/-- A successful antichain payload is exact, first-merging, or canonical at a decreased digit.

Equality here covers the abstract digit and chain-value functions, not a message or nonce.
-/
theorem same_payload_or_first_merge_or_earlier
    (height : Fin n → Nat) (address : Fin n → Nat → I) (step : I → D → Option D)
    (honest : Fin n → Nat → D)
    (settled : ∀ i k, k < height i →
      step (address i k) (honest i k) = some (honest i (k + 1)))
    (accepted : Set (Fin n → Nat))
    (bounded : ∀ digits ∈ accepted, ∀ i, digits i ≤ height i)
    (antichain : IsAntichain (· ≤ ·) accepted)
    (signed digits : Fin n → Nat) (signedAccepted : signed ∈ accepted)
    (candidateAccepted : digits ∈ accepted) (values : Fin n → D)
    (reaches : ∀ i,
      ((List.range' (digits i) (height i - digits i)).map (address i)).foldlM
        (fun value label => step label value) (values i) = some (honest i (height i))) :
    (digits = signed ∧ values = fun i => honest i (signed i)) ∨
      FirstMerge height address step honest digits values ∨
      ∃ i, digits i < signed i ∧ values i = honest i (digits i) := by
  by_cases sameDigits : digits = signed
  · subst sameDigits
    by_cases sameValues : values = fun i => honest i (digits i)
    · exact Or.inl ⟨rfl, sameValues⟩
    · obtain ⟨i, different⟩ := Function.ne_iff.mp sameValues
      exact Or.inr (Or.inl ((same_or_merge_at height address step honest settled digits values i
        (bounded digits candidateAccepted i) (reaches i)).resolve_left different))
  · obtain ⟨i, notLe⟩ := not_forall.mp fun h : ∀ i, signed i ≤ digits i =>
      sameDigits (antichain.eq signedAccepted candidateAccepted h).symm
    exact Or.inr ((same_or_merge_at height address step honest settled digits values i
      (bounded digits candidateAccepted i) (reaches i)).symm.imp_right
        fun canonical => ⟨i, not_le.mp notLe, canonical⟩)

/-- Without a prior payload, an explicit interior digit yields a merge or a preterminal value.

Antichain acceptedness alone does not supply an interior digit: an all-terminal singleton
is an antichain too.
The extracted coordinate alone is not a non-exposure or probability conclusion.
-/
theorem first_merge_or_before_public_terminal
    (height : Fin n → Nat) (address : Fin n → Nat → I) (step : I → D → Option D)
    (honest : Fin n → Nat → D)
    (settled : ∀ i k, k < height i →
      step (address i k) (honest i k) = some (honest i (k + 1)))
    (digits : Fin n → Nat) (values : Fin n → D)
    (interior : ∃ i, digits i < height i)
    (reaches : ∀ i,
      ((List.range' (digits i) (height i - digits i)).map (address i)).foldlM
        (fun value label => step label value) (values i) = some (honest i (height i))) :
    FirstMerge height address step honest digits values ∨
      ∃ i, digits i < height i ∧ values i = honest i (digits i) := by
  obtain ⟨i, before⟩ := interior
  exact (same_or_merge_at height address step honest settled digits values i before.le
    (reaches i)).symm.imp_right fun canonical => ⟨i, before, canonical⟩

end HashChain
