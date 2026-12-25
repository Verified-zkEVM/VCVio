/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.FrontierCount

/-!
# Frontier node counts

Counts of frontier nodes for small intervals, including intervals that touch either end of the
tree, one where `frontier_card_le_inactive` holds with equality, and one where
`frontier_card_le_two_mul` is the smaller bound. The last test evaluates the list
`Subtree.frontierNodes`.
-/

public section

namespace GXMSS.IntervalFrontierCountProbe

open GXMSS.IntervalMerkle

/-- The height-zero full interval contains its single epoch. -/
theorem full_zero_length : activeEpochCount (⊤ : NonemptyInterval (Fin (2 ^ 0))) = 1 := by decide

/-- `simp` counts the full interval of height three; this fails if `activeEpochCount_full` stops
matching after `simp` normalises the `2 ^ 3` in the type of `⊤`. -/
example : activeEpochCount (⊤ : NonemptyInterval (Fin (2 ^ 3))) = 8 := by simp

/-- The height-zero full interval needs no inactive filler. -/
theorem full_zero_frontier_card :
    Fintype.card (Subtree.FrontierNode (⊤ : NonemptyInterval (Fin (2 ^ 0)))) = 0 := by decide

/-- The height-three interior interval [3,4] has four maximal inactive roots. -/
theorem interior34_frontier_card : Fintype.card (Subtree.FrontierNode
    (⟨(3, 4), of_decide_eq_true rfl⟩ : NonemptyInterval (Fin (2 ^ 3)))) = 4 := by decide

/-- The height-three singleton interval [3,3] has three maximal inactive roots. -/
theorem singleton3_frontier_card : Fintype.card (Subtree.FrontierNode
    (⟨(3, 3), of_decide_eq_true rfl⟩ : NonemptyInterval (Fin (2 ^ 3)))) = 3 := by decide

/-- The inclusive height-three range [2,4] has maximal inactive roots (1,0), (0,5), (1,3). -/
theorem interior24_frontier_card : Fintype.card (Subtree.FrontierNode
    (⟨(2, 4), by decide⟩ : NonemptyInterval (Fin (2 ^ 3)))) = 3 := by decide

/-- The left half `[0, 3]` has the single frontier node `(2, 1)`. -/
theorem left_half_frontier_card : Fintype.card (Subtree.FrontierNode
    (⟨(0, 3), by decide⟩ : NonemptyInterval (Fin (2 ^ 3)))) = 1 := by decide

/-- The last epoch alone, `[7, 7]`, has one frontier node at each height. -/
theorem last_epoch_frontier_card : Fintype.card (Subtree.FrontierNode
    (⟨(7, 7), by decide⟩ : NonemptyInterval (Fin (2 ^ 3)))) = 3 := by decide

/-- For `[1, 6]` the two inactive epochs are the two frontier nodes, so
`frontier_card_le_inactive` holds with equality. -/
theorem interior16_frontier_card_eq :
    Fintype.card (Subtree.FrontierNode (⟨(1, 6), by decide⟩ : NonemptyInterval (Fin (2 ^ 3)))) =
      2 ^ 3 - activeEpochCount (⟨(1, 6), by decide⟩ : NonemptyInterval (Fin (2 ^ 3))) := by decide

/-- The height-four interval `[7, 8]` around the middle of the tree has six frontier nodes: on
either side, one at each of the heights 0, 1 and 2, below the two children of the root. -/
theorem interior78_frontier_card : Fintype.card (Subtree.FrontierNode
    (⟨(7, 8), by decide⟩ : NonemptyInterval (Fin (2 ^ 4)))) = 6 := by decide

/-- For `[7, 8]`, `frontier_card_le_two_mul` bounds the frontier by `2 * 4`, below the bound
`2 ^ 4 - 2 = 14` of `frontier_card_le_inactive`. -/
theorem interior78_frontier_card_le_two_mul_lt_inactive :
    Fintype.card
    (Subtree.FrontierNode (⟨(7, 8), by decide⟩ : NonemptyInterval (Fin (2 ^ 4)))) ≤ 2 * 4 ∧
      2 * 4 < 2 ^ 4 - activeEpochCount (⟨(7, 8), by decide⟩ : NonemptyInterval (Fin (2 ^ 4))) :=
  ⟨frontier_card_le_two_mul _, by decide⟩

/-! ## The list of frontier nodes

This test evaluates `Subtree.frontierNodes` with `decide`, as pairs of height and index. It fails if
the order of the list changes or if it stops reducing in the kernel. -/

/-- For `[2, 4]` the list holds `(0, 5)`, then `(1, 0)` and `(1, 3)`: at height one, both
candidate siblings are frontier nodes. -/
theorem interior24_frontierNodes :
    (Subtree.frontierNodes (⟨(2, 4), by decide⟩ : NonemptyInterval (Fin (2 ^ 3)))).map
        (fun node => (node.val.1.val, node.val.2.val)) = [(0, 5), (1, 0), (1, 3)] := by
  decide

end GXMSS.IntervalFrontierCountProbe
