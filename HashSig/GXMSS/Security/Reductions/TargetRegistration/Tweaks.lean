/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module

public import HashSig.GXMSS.HashInstance

/-!
# The tree tweaks of a subtree

`merkleTweaks P z t` lists the tree tweaks of the nodes of the complete subtree of height `z` at
index `t` that belong to the tree, in left, right, parent order. Each is the tweak of an address
inside the subtree (`mem_merkleTweaks_bounds`), and they are distinct (`merkleTweaks_nodup`).
-/

public section

namespace GXMSS.Reductions

variable {PP T X H : Type} {h w v : ℕ}

/-- The tree tweaks of the nodes of the complete subtree of height `z` at index `t` that belong to
the tree, in left, right, parent order. A node belongs to the tree when its leaves are leaves of
the tree. -/
@[expose] def merkleTweaks (hash : HashInstance PP T X H h w v) :
    (z t : ℕ) → List T
  | 0, t =>
      if ht : t < 2 ^ h then [hash.treeTweak (0, ⟨t, ht⟩)] else []
  | z + 1, t =>
      merkleTweaks hash z (2 * t) ++ merkleTweaks hash z (2 * t + 1) ++
        if hl : z + 1 ≤ h ∧ (t + 1) * 2 ^ (z + 1) ≤ 2 ^ h then
          [hash.treeTweak (⟨z + 1, Nat.lt_succ_of_le hl.1⟩, ⟨t, Nat.lt_of_lt_of_le
            (Nat.lt_succ_self t) ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hl.2)⟩)]
        else []

/-- Membership in the tree tweaks of a subtree above the leaves: a tweak of one of the two
subtrees, or the tweak of the node itself when it belongs to the tree. -/
theorem mem_merkleTweaks_succ (hash : HashInstance PP T X H h w v) (z t : ℕ) {q : T} :
    q ∈ merkleTweaks hash (z + 1) t ↔
      (q ∈ merkleTweaks hash z (2 * t) ∨ q ∈ merkleTweaks hash z (2 * t + 1)) ∨
        ∃ (hz : z + 1 < h + 1) (ht : t < 2 ^ h), (t + 1) * 2 ^ (z + 1) ≤ 2 ^ h ∧
          q = hash.treeTweak (⟨z + 1, hz⟩, ⟨t, ht⟩) := by
  rw [merkleTweaks]
  split_ifs with hl
  · have hz : z + 1 < h + 1 := Nat.lt_succ_of_le hl.1
    have ht : t < 2 ^ h := Nat.lt_of_lt_of_le (Nat.lt_succ_self t)
      ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hl.2)
    simp [hz, ht, hl.2, or_assoc]
  · have hno : ¬ ∃ (hz : z + 1 < h + 1) (ht : t < 2 ^ h), (t + 1) * 2 ^ (z + 1) ≤ 2 ^ h ∧
        q = hash.treeTweak (⟨z + 1, hz⟩, ⟨t, ht⟩) :=
      fun ⟨hz, _, hlt, _⟩ => hl ⟨by omega, hlt⟩
    simp only [List.append_nil, List.mem_append, hno, or_false]

/-- A tweak of `merkleTweaks hash z t` is the tree tweak of an address at a level at most `z`
whose leaves lie among those of the subtree. -/
theorem mem_merkleTweaks_bounds (hash : HashInstance PP T X H h w v) (z t : ℕ) {q : T}
    (hq : q ∈ merkleTweaks hash z t) :
    ∃ (level : Fin (h + 1)) (index : Fin (2 ^ h)),
      q = hash.treeTweak (level, index) ∧ level.val ≤ z ∧
      t * 2 ^ z ≤ index.val * 2 ^ level.val ∧
      (index.val + 1) * 2 ^ level.val ≤ (t + 1) * 2 ^ z := by
  induction z generalizing t with
  | zero =>
    rw [merkleTweaks] at hq
    split at hq
    · simp only [List.mem_singleton] at hq
      subst q
      exact ⟨0, ⟨t, ‹_›⟩, rfl, by simp, by simp, by simp⟩
    · simp at hq
  | succ z ih =>
    have hpow : 2 ^ (z + 1) = 2 ^ z * 2 := Nat.pow_succ _ _
    have hp : 0 < 2 ^ z := by positivity
    rcases (mem_merkleTweaks_succ hash z t).mp hq with (hq | hq) | ⟨hz, ht, -, rfl⟩
    · obtain ⟨level, index, rfl, hl, hlo, hup⟩ := ih (2 * t) hq
      exact ⟨level, index, rfl, by omega, by rw [hpow]; nlinarith, by rw [hpow]; nlinarith⟩
    · obtain ⟨level, index, rfl, hl, hlo, hup⟩ := ih (2 * t + 1) hq
      exact ⟨level, index, rfl, by omega, by rw [hpow]; nlinarith, by rw [hpow]; nlinarith⟩
    · exact ⟨⟨z + 1, hz⟩, ⟨t, ht⟩, rfl, by simp, by simp, by simp⟩

/-- The tree tweaks of a subtree are distinct. -/
theorem merkleTweaks_nodup (hash : HashInstance PP T X H h w v) (z t : ℕ) :
    (merkleTweaks hash z t).Nodup := by
  induction z generalizing t with
  | zero => rw [merkleTweaks]; split <;> simp
  | succ z ih =>
    have hchildren : (merkleTweaks hash z (2 * t) ++ merkleTweaks hash z (2 * t + 1)).Nodup := by
      rw [List.nodup_append]
      refine ⟨ih (2 * t), ih (2 * t + 1), ?_⟩
      intro a ha b hb hab
      obtain ⟨levelA, indexA, haEq, _, _, haUpper⟩ := mem_merkleTweaks_bounds hash z (2 * t) ha
      obtain ⟨levelB, indexB, hbEq, _, hbLower, _⟩ :=
        mem_merkleTweaks_bounds hash z (2 * t + 1) hb
      rw [haEq, hbEq] at hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hash.treeTweak.injective hab)
      have hpLevel : 0 < 2 ^ levelA.val := by positivity
      nlinarith
    rw [merkleTweaks]
    split_ifs with hl
    · rw [List.nodup_append]
      refine ⟨hchildren, by simp, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton.mp hb] at hab
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨level, index, haEq, hlevelBound, _, _⟩ :=
          mem_merkleTweaks_bounds hash z (2 * t) ha
        rw [haEq] at hab
        have := congrArg (fun address => address.1.val) (hash.treeTweak.injective hab)
        simp only at this
        omega
      · obtain ⟨level, index, haEq, hlevelBound, _, _⟩ :=
          mem_merkleTweaks_bounds hash z (2 * t + 1) ha
        rw [haEq] at hab
        have := congrArg (fun address => address.1.val) (hash.treeTweak.injective hab)
        simp only at this
        omega
    · rwa [List.append_nil]

/-- A subtree of height `z` has at most `2 ^ (z + 1) - 1` tree tweaks. -/
theorem length_merkleTweaks_le (hash : HashInstance PP T X H h w v) (z t : ℕ) :
    (merkleTweaks hash z t).length ≤ 2 ^ (z + 1) - 1 := by
  induction z generalizing t with
  | zero => rw [merkleTweaks]; split <;> simp
  | succ z ih =>
    have hl := ih (2 * t)
    have hr := ih (2 * t + 1)
    have hp : 0 < 2 ^ (z + 1) := by positivity
    have hpow : 2 ^ (z + 1 + 1) = 2 ^ (z + 1) * 2 := pow_succ 2 (z + 1)
    rw [merkleTweaks]
    split_ifs <;> simp only [List.length_append, List.length_singleton, List.length_nil] <;> omega

end GXMSS.Reductions
