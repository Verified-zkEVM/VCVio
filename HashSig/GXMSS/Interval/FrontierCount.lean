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
most `2 ^ h - I.length` frontier nodes (`frontier_card_le_inactive`).

A frontier node is the sibling of the first or the last node at its height whose subtree contains
an active epoch, so there are also at most `2 * h` frontier nodes (`frontier_card_le_two_mul`).
The sparse tree of the leanSig implementation (`leanEthereum/leanSig`,
`src/symmetric/tweak_hash_tree.rs`) likewise pads each layer of the active range with at most one
random node on either side. Neither bound is always the smaller: `2 ^ h - I.length` is smaller
exactly when the interval has more than `2 ^ h - 2 * h` epochs.

The same fact gives a list of the frontier. At each height `k`, `Subtree.frontierNodes I` tests the
indices `I.first / 2 ^ k - 1` and `I.last / 2 ^ k + 1` (natural subtraction) and keeps the frontier
nodes among them. It contains every frontier node exactly once (`Subtree.mem_frontierNodes`,
`Subtree.nodup_frontierNodes`), so it enumerates the frontier (`Subtree.FrontierNode.finEnum`).
`Subtree.frontierNodes` and `Subtree.mem_frontierNodes` are adapted from the frontier enumeration of
Matthias Meijers and Devon Tuma's prototype in dtumad/VCVio, commit `78ea4325`.
-/

public section

namespace GXMSS.IntervalMerkle

variable {h : ℕ}

private def frontierLeastEpoch (I : Interval h) (node : Subtree.FrontierNode I) : Fin (2 ^ h) :=
  match node with
  | ⟨(height, index), hf⟩ =>
    ⟨index.val * 2 ^ height.val, by
      have hp : 0 < 2 ^ height.val := by positivity
      have hs := hf.span_le
      nlinarith⟩

private theorem frontierLeastEpoch_covers (I : Interval h) (node : Subtree.FrontierNode I) :
    let (height, index) := node.val
    Subtree.CoversEpoch height.val index.val (frontierLeastEpoch I node).val := by
  obtain ⟨⟨height, index⟩, hf⟩ := node
  exact (Subtree.coversEpoch_iff _ _ _).2 (Nat.mul_div_cancel _ (by positivity))

private theorem frontierLeastEpoch_inactive (I : Interval h) (node : Subtree.FrontierNode I) :
    ¬ Epoch.IsActive I (frontierLeastEpoch I node) := by
  obtain ⟨⟨height, index⟩, hf⟩ := node
  exact Epoch.not_isActive_of_isInactiveFrontier_coversEpoch I _ _ _ hf
    (frontierLeastEpoch_covers I ⟨(height, index), hf⟩)

private theorem frontierLeastEpoch_injective (I : Interval h) :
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

private def frontierAndActiveEpoch (I : Interval h) :
    Subtree.FrontierNode I ⊕ Fin I.length → Fin (2 ^ h) :=
  Sum.elim (frontierLeastEpoch I) (activeEpoch I)

private theorem frontierAndActiveEpoch_injective (I : Interval h) :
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
theorem frontier_card_le_inactive (I : Interval h) :
    Fintype.card (Subtree.FrontierNode I) ≤ 2 ^ h - I.length := by
  have hc := Fintype.card_le_of_injective _ (frontierAndActiveEpoch_injective I)
  simp only [Fintype.card_sum, Fintype.card_fin] at hc
  omega

private theorem parent_bounds_of_isInactiveFrontier {I : Interval h} {height index : ℕ}
    (hf : Subtree.IsInactiveFrontier I height index) :
    I.first.val < (2 * (index / 2) + 2) * 2 ^ height ∧
      2 * (index / 2) * 2 ^ height ≤ I.last.val := by
  have hp := hf.parent_not_disjoint
  simp only [Subtree.DisjointFromInterval, not_or, not_le, not_lt, pow_succ] at hp
  generalize index / 2 = parent at hp ⊢
  constructor
  · calc I.first.val < (parent + 1) * (2 ^ height * 2) := hp.1
      _ = (2 * parent + 2) * 2 ^ height := by ring
  · calc 2 * parent * 2 ^ height = parent * (2 ^ height * 2) := by ring
      _ ≤ I.last.val := hp.2

private def frontierSide (I : Interval h) (node : Subtree.FrontierNode I) : Fin h × Bool :=
  match node with
  | ⟨(height, index), hf⟩ =>
    (⟨height.val, hf.height_lt⟩, decide ((index.val + 1) * 2 ^ height.val ≤ I.first.val))

private theorem frontierSide_injective (I : Interval h) :
    Function.Injective (frontierSide I) := by
  rintro ⟨⟨height, index⟩, hf⟩ ⟨⟨height', index'⟩, hf'⟩ hside
  simp only [frontierSide, Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at hside
  obtain ⟨hheight, hside⟩ := hside
  obtain rfl : height = height' := Fin.ext hheight
  have hb := parent_bounds_of_isInactiveFrontier hf
  have hb' := parent_bounds_of_isInactiveFrontier hf'
  have hindex : index.val = index'.val := by
    by_cases hleft : (index.val + 1) * 2 ^ height.val ≤ I.first.val
    · have h₁ := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hleft hb'.1)
      have h₂ := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (hside.mp hleft) hb.1)
      omega
    · have hright := hf.disjoint.resolve_left hleft
      have hright' := hf'.disjoint.resolve_left (mt hside.mpr hleft)
      have h₁ := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hb'.2 hright)
      have h₂ := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hb.2 hright')
      omega
  exact Subtype.ext (Prod.ext rfl (Fin.ext hindex))

/-- There are at most `2 * h` frontier nodes: at each height below the root, at most one frontier
node lies before the interval and at most one lies after it. -/
theorem frontier_card_le_two_mul (I : Interval h) :
    Fintype.card (Subtree.FrontierNode I) ≤ 2 * h := by
  have hc := Fintype.card_le_of_injective _ (frontierSide_injective I)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
  omega

/-- The frontier nodes of `I`, by increasing height. At height `k` the list tests the indices
`I.first / 2 ^ k - 1` (natural subtraction) and `I.last / 2 ^ k + 1` and keeps those that are
frontier nodes. -/
@[expose] def Subtree.frontierNodes (I : Interval h) : List (Subtree.FrontierNode I) :=
  ((List.finRange h).flatMap fun height =>
    [I.first.val / 2 ^ height.val - 1, I.last.val / 2 ^ height.val + 1].filterMap fun index =>
      if hindex : index < 2 ^ h then
        if hf : Subtree.IsInactiveFrontier I height.val index then
          some ⟨(height.castSucc, ⟨index, hindex⟩), hf⟩
        else none
      else none).dedup

/-- A frontier node at height `height` has the index `I.first / 2 ^ height - 1` or
`I.last / 2 ^ height + 1`. -/
private theorem index_eq_of_isInactiveFrontier {I : Interval h} {height index : ℕ}
    (hf : Subtree.IsInactiveFrontier I height index) :
    index = I.first.val / 2 ^ height - 1 ∨ index = I.last.val / 2 ^ height + 1 := by
  have hb := parent_bounds_of_isInactiveFrontier hf
  rcases hf.disjoint with hleft | hright
  · have hupper : I.first.val < (index + 1 + 1) * 2 ^ height :=
      hb.1.trans_le (Nat.mul_le_mul_right _ (by omega))
    have he : I.first.val / 2 ^ height = index + 1 := Nat.div_eq_of_lt_le hleft hupper
    omega
  · have hpos : 0 < index := by
      by_contra hzero
      rw [show index = 0 by omega, zero_mul] at hright
      omega
    have hlower : (index - 1) * 2 ^ height ≤ I.last.val :=
      (Nat.mul_le_mul_right _ (by omega)).trans hb.2
    have he : I.last.val / 2 ^ height = index - 1 :=
      Nat.div_eq_of_lt_le hlower (by rwa [Nat.sub_add_cancel hpos])
    omega

/-- Every frontier node of `I` is in `Subtree.frontierNodes I`. -/
theorem Subtree.mem_frontierNodes {I : Interval h} (node : Subtree.FrontierNode I) :
    node ∈ Subtree.frontierNodes I := by
  obtain ⟨⟨height, index⟩, hf⟩ := node
  rw [Subtree.frontierNodes, List.mem_dedup, List.mem_flatMap]
  refine ⟨⟨height.val, hf.height_lt⟩, List.mem_finRange _,
    List.mem_filterMap.mpr ⟨index.val, ?_, ?_⟩⟩
  · simpa using index_eq_of_isInactiveFrontier hf
  · simp [index.isLt, hf]

/-- `Subtree.frontierNodes I` lists no frontier node twice. -/
theorem Subtree.nodup_frontierNodes (I : Interval h) : (Subtree.frontierNodes I).Nodup :=
  List.nodup_dedup _

/-- The frontier nodes of `I` in the order of `Subtree.frontierNodes I`. It is a definition, not an
instance: the `FinEnum` instance of the subtype enumerates the frontier by testing every address. -/
@[expose, instance_reducible] def Subtree.FrontierNode.finEnum (I : Interval h) :
    FinEnum (Subtree.FrontierNode I) :=
  FinEnum.ofNodupList (Subtree.frontierNodes I) Subtree.mem_frontierNodes
    (Subtree.nodup_frontierNodes I)

end GXMSS.IntervalMerkle
