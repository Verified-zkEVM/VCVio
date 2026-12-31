/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.Merkle.Basic

/-!
# Counting and listing inactive frontier nodes

Distinct frontier nodes have distinct least epochs, and those epochs are inactive, so there are at
most `2 ^ h - activeEpochCount I` frontier nodes (`frontier_card_le_inactive`).

A frontier node is the sibling of the first or the last node at its height whose subtree contains
an active epoch, so there are also at most `2 * h` frontier nodes (`frontier_card_le_two_mul`).
The sparse tree of the leanSig implementation (`leanEthereum/leanSig`,
`src/symmetric/tweak_hash_tree.rs`) likewise pads each layer of the active range with at most one
random node on either side. Neither bound is always the smaller: `2 ^ h - activeEpochCount I` is
smaller exactly when the interval has more than `2 ^ h - 2 * h` epochs.

The second bound counts a list of the frontier. At each height `k`, `Subtree.frontierNodes I` tests
the indices `I.fst / 2 ^ k - 1` and `I.snd / 2 ^ k + 1` (natural subtraction) and keeps the
frontier nodes among them. It contains every frontier node exactly once
(`Subtree.mem_frontierNodes`, `Subtree.nodup_frontierNodes`), so its length is their number
(`Subtree.length_frontierNodes`) and it enumerates the frontier (`Subtree.FrontierNode.finEnum`).
`Subtree.frontierNodes` and `Subtree.mem_frontierNodes` are adapted from the frontier enumeration of
Matthias Meijers and Devon Tuma's prototype in dtumad/VCVio, commit `78ea4325`.
-/

public section

namespace GXMSS.IntervalMerkle

variable {h : ℕ}

private def frontierLeastEpoch (I : NonemptyInterval (Fin (2 ^ h)))
    (node : Subtree.FrontierNode I) : Fin (2 ^ h) :=
  match node with
  | ⟨(height, index), hf⟩ =>
    ⟨index.val * 2 ^ height.val, by
      have hp : 0 < 2 ^ height.val := by positivity
      have hs := hf.span_le
      nlinarith⟩

private theorem frontierLeastEpoch_covers (I : NonemptyInterval (Fin (2 ^ h)))
    (node : Subtree.FrontierNode I) :
    let (height, index) := node.val
    Subtree.CoversEpoch height.val index.val (frontierLeastEpoch I node).val := by
  obtain ⟨⟨height, index⟩, hf⟩ := node
  exact (Subtree.coversEpoch_iff _ _ _).2 (Nat.mul_div_cancel _ (by positivity))

private theorem frontierLeastEpoch_inactive (I : NonemptyInterval (Fin (2 ^ h)))
    (node : Subtree.FrontierNode I) :
    frontierLeastEpoch I node ∉ I := by
  obtain ⟨⟨height, index⟩, hf⟩ := node
  exact Epoch.not_isActive_of_isInactiveFrontier_coversEpoch I _ _ _ hf
    (frontierLeastEpoch_covers I ⟨(height, index), hf⟩)

private theorem frontierLeastEpoch_injective (I : NonemptyInterval (Fin (2 ^ h))) :
    Function.Injective (frontierLeastEpoch I) := by
  intro x y hxy
  have hx := frontierLeastEpoch_inactive I x
  have hy : let (height, index) := y.val
      Subtree.CoversEpoch height.val index.val (frontierLeastEpoch I x).val := by
    rw [hxy]
    exact frontierLeastEpoch_covers I y
  exact (Subtree.frontierNode_unique I _ hx x (frontierLeastEpoch_covers I x)).trans
    (Subtree.frontierNode_unique I _ hx y hy).symm

open GXMSS.Interval (activeEpoch activeEpoch_isActive activeEpoch_injective)

private def frontierAndActiveEpoch (I : NonemptyInterval (Fin (2 ^ h))) :
    Subtree.FrontierNode I ⊕ Fin (activeEpochCount I) → Fin (2 ^ h) :=
  Sum.elim (frontierLeastEpoch I) (activeEpoch I)

private theorem frontierAndActiveEpoch_injective (I : NonemptyInterval (Fin (2 ^ h))) :
    Function.Injective (frontierAndActiveEpoch I) := by
  intro x y hxy
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (frontierLeastEpoch_injective I hxy)
    | inr y =>
      change frontierLeastEpoch I x = activeEpoch I y at hxy
      exact False.elim (frontierLeastEpoch_inactive I x
        (hxy.symm ▸ activeEpoch_isActive I y))
  | inr x =>
    cases y with
    | inl y =>
      change activeEpoch I x = frontierLeastEpoch I y at hxy
      exact False.elim (frontierLeastEpoch_inactive I y
        (hxy ▸ activeEpoch_isActive I x))
    | inr y =>
      exact congrArg Sum.inr (activeEpoch_injective I hxy)

/-- There are at most as many frontier nodes as inactive epochs: distinct frontier nodes have
distinct least epochs, and those are inactive. -/
theorem frontier_card_le_inactive (I : NonemptyInterval (Fin (2 ^ h))) :
    Fintype.card (Subtree.FrontierNode I) ≤ 2 ^ h - activeEpochCount I := by
  have hc := Fintype.card_le_of_injective _ (frontierAndActiveEpoch_injective I)
  simp only [Fintype.card_sum, Fintype.card_fin] at hc
  omega

private theorem parent_bounds_of_isInactiveFrontier {I : NonemptyInterval (Fin (2 ^ h))}
    {height index : ℕ}
    (hf : Subtree.IsInactiveFrontier I height index) :
    I.fst.val < (2 * (index / 2) + 2) * 2 ^ height ∧
      2 * (index / 2) * 2 ^ height ≤ I.snd.val := by
  have hp := hf.parent_not_disjoint
  simp only [Subtree.DisjointFromInterval, not_or, not_le, not_lt, pow_succ] at hp
  generalize index / 2 = parent at hp ⊢
  constructor
  · calc I.fst.val < (parent + 1) * (2 ^ height * 2) := hp.1
      _ = (2 * parent + 2) * 2 ^ height := by ring
  · calc 2 * parent * 2 ^ height = parent * (2 ^ height * 2) := by ring
      _ ≤ I.snd.val := hp.2

/-- The frontier nodes of `I`, by increasing height. At height `k` the list tests the indices
`I.fst / 2 ^ k - 1` (natural subtraction) and `I.snd / 2 ^ k + 1` and keeps those that are
frontier nodes. -/
@[expose] def Subtree.frontierNodes (I : NonemptyInterval (Fin (2 ^ h))) : List
    (Subtree.FrontierNode I) :=
  (List.finRange h).flatMap fun height =>
    [I.fst.val / 2 ^ height.val - 1, I.snd.val / 2 ^ height.val + 1].filterMap fun index =>
      if hindex : index < 2 ^ h then
        if hf : Subtree.IsInactiveFrontier I height.val index then
          some ⟨(height.castSucc, ⟨index, hindex⟩), hf⟩
        else none
      else none

/-- A frontier node at height `height` has the index `I.fst / 2 ^ height - 1` or
`I.snd / 2 ^ height + 1`. -/
private theorem index_eq_of_isInactiveFrontier {I : NonemptyInterval (Fin (2 ^ h))}
    {height index : ℕ}
    (hf : Subtree.IsInactiveFrontier I height index) :
    index = I.fst.val / 2 ^ height - 1 ∨ index = I.snd.val / 2 ^ height + 1 := by
  have hb := parent_bounds_of_isInactiveFrontier hf
  rcases hf.disjoint with hleft | hright
  · rw [Nat.div_eq_of_lt_le hleft (hb.1.trans_le (Nat.mul_le_mul_right _ (by omega)))]
    exact .inl rfl
  · obtain _ | index := index
    · simp at hright
    · rw [Nat.div_eq_of_lt_le ((Nat.mul_le_mul_right _ (by omega)).trans hb.2) hright]
      exact .inr rfl

/-- Every frontier node of `I` is in `Subtree.frontierNodes I`. -/
@[simp] theorem Subtree.mem_frontierNodes {I : NonemptyInterval (Fin (2 ^ h))}
    (node : Subtree.FrontierNode I) :
    node ∈ Subtree.frontierNodes I := by
  obtain ⟨⟨height, index⟩, hf⟩ := node
  rw [Subtree.frontierNodes, List.mem_flatMap]
  refine ⟨⟨height.val, hf.height_lt⟩, List.mem_finRange _,
    List.mem_filterMap.mpr ⟨index.val, ?_, ?_⟩⟩
  · simpa using index_eq_of_isInactiveFrontier hf
  · simp [index.isLt, hf]

/-- `Subtree.frontierNodes I` lists no frontier node twice. -/
theorem Subtree.nodup_frontierNodes (I : NonemptyInterval (Fin (2 ^ h))) :
    (Subtree.frontierNodes I).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun height _ => .filterMap ?_ ?_,
    (List.nodup_finRange h).imp fun hne => ?_⟩
  · grind
  · have := Nat.div_le_div_right (c := 2 ^ height.val) I.fst_le_snd
    simp
    omega
  · simp only [Function.onFun, List.disjoint_left, List.mem_filterMap]
    grind

/-- `Subtree.frontierNodes I` has one entry for each frontier node. -/
theorem Subtree.length_frontierNodes (I : NonemptyInterval (Fin (2 ^ h))) :
    (Subtree.frontierNodes I).length = Fintype.card (Subtree.FrontierNode I) := by
  classical
  simpa using Fintype.card_congr
    ((Subtree.nodup_frontierNodes I).getEquivOfForallMemList _ Subtree.mem_frontierNodes)

/-- There are at most `2 * h` frontier nodes: `Subtree.frontierNodes I` tests two indices at each
height below the root. -/
theorem frontier_card_le_two_mul (I : NonemptyInterval (Fin (2 ^ h))) :
    Fintype.card (Subtree.FrontierNode I) ≤ 2 * h := by
  rw [← Subtree.length_frontierNodes, Subtree.frontierNodes, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ 2 ?_).trans (by simp [mul_comm])
  simp only [List.mem_map]
  rintro _ ⟨height, -, rfl⟩
  exact List.length_filterMap_le _ _

/-- The frontier nodes of `I` in the order of `Subtree.frontierNodes I`. It is a definition, not an
instance: the `FinEnum` instance of the subtype enumerates the frontier by testing every address. -/
@[expose, instance_reducible] def Subtree.FrontierNode.finEnum
    (I : NonemptyInterval (Fin (2 ^ h))) :
    FinEnum (Subtree.FrontierNode I) :=
  FinEnum.ofNodupList (Subtree.frontierNodes I) Subtree.mem_frontierNodes
    (Subtree.nodup_frontierNodes I)

end GXMSS.IntervalMerkle
