/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Data.List.Basic

/-!
# First merges of finite addressed chains

A candidate reaching the honest endpoint starts at the honest value or first merges.
The merge uses distinct inputs at the same addressed step.
The witness records the candidate's actual prefix and every earlier unequal prefix.
The steps may fail, the labels may repeat, and neither carrier needs an equality instance.
The chain is the public `List.foldlM` over arbitrary partial steps.
-/

public section

namespace HashChain

universe u v

/-- A successful candidate meets the honest chain first at an actual same-address merge.

Both inputs at that step are retained, and the earlier candidate prefixes remain unequal.
An empty chain can only return its initial value.
-/
theorem foldlM_eq_some_same_or_first_merge
    {I : Type u} {D : Type v} (step : I → D → Option D)
    (labels : List I) (honest : Nat → D)
    (settled : ∀ (k : Nat) (hk : k < labels.length),
      step labels[k] (honest k) = some (honest (k + 1)))
    (candidate : D)
    (reaches : labels.foldlM (fun value label => step label value) candidate =
      some (honest labels.length)) :
    candidate = honest 0 ∨
      ∃ (k : Nat) (hk : k < labels.length) (value : D),
        (labels.take k).foldlM (fun value label => step label value) candidate = some value ∧
        value ≠ honest k ∧
        step labels[k] value = some (honest (k + 1)) ∧
        step labels[k] (honest k) = some (honest (k + 1)) ∧
        (∀ j, j ≤ k → ∃ earlierValue : D,
          (labels.take j).foldlM (fun value label => step label value) candidate =
            some earlierValue ∧
          earlierValue ≠ honest j) := by
  induction labels generalizing honest candidate with
  | nil => exact Or.inl (by simpa using reaches)
  | cons label labels ih =>
    refine or_iff_not_imp_left.mpr fun same => ?_
    -- A failed first step cannot have a successful terminal result.
    obtain ⟨next, first, rest⟩ : ∃ next, step label candidate = some next ∧
        labels.foldlM (fun value label => step label value) next =
          some (honest (labels.length + 1)) := by
      simpa [List.foldlM_cons, Option.bind_eq_some_iff] using reaches
    by_cases meets : next = honest 1
    · refine ⟨0, by simp, candidate, rfl, same, first.trans (congrArg some meets),
        settled 0 (by simp), fun j hj => ?_⟩
      obtain rfl := Nat.eq_zero_of_le_zero hj
      exact ⟨candidate, rfl, same⟩
    · -- Shift the settled trajectory by exactly the head already executed.
      obtain equal | ⟨k, hk, value, prefixRun, different, merged, honestStep, prior⟩ :=
        ih (fun k => honest (k + 1)) (fun k hk => settled (k + 1) (Nat.succ_lt_succ hk)) next rest
      · exact absurd equal meets
      · refine ⟨k + 1, Nat.succ_lt_succ hk, value, by simpa [first] using prefixRun, different,
          merged, honestStep, ?_⟩
        rintro (_ | j) hj
        · exact ⟨candidate, rfl, same⟩
        · obtain ⟨earlier, hearlier⟩ := prior j (Nat.le_of_succ_le_succ hj)
          exact ⟨earlier, by simpa [first] using hearlier⟩

end HashChain
