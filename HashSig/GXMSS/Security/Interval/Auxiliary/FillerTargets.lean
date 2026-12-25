/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.Filler.Basic
import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The order in which a family's frontier nodes are registered

`targetList f I` lists the frontier nodes of one family by increasing height and, at one height,
by increasing index. A reduction registers their tweaks as game targets in this order, so the
tweak at position `targetIndex n` of the game's history is that of `n`.
-/

public section

namespace GXMSS.Interval.Filler

open GXMSS.IntervalMerkle

variable {PP T X H : Type} {h w v : ℕ}

/-- The targets ordered by height and then by index. -/
private instance (f : Family) (I : NonemptyInterval (Fin (2 ^ h))) : LinearOrder (Target f I) :=
  LinearOrder.lift' (fun n => toLex (address n)) (toLex.injective.comp (address_injective f I))

/-- The targets of a family by increasing height, and by increasing index at one height. -/
def targetList (f : Family) (I : NonemptyInterval (Fin (2 ^ h))) : List (Target f I) :=
  Finset.univ.sort (· ≤ ·)

theorem targetList_nodup (f : Family) (I : NonemptyInterval (Fin (2 ^ h))) :
    (targetList f I).Nodup :=
  Finset.sort_nodup _ _

@[simp] theorem mem_targetList (f : Family) (I : NonemptyInterval (Fin (2 ^ h))) (n : Target f I) :
    n ∈ targetList f I := by
  simp [targetList]

@[simp] theorem length_targetList (f : Family) (I : NonemptyInterval (Fin (2 ^ h))) :
    (targetList f I).length = targetCapacity f I := by
  simp [targetList, targetCapacity]

/-- The list is sorted by address, heights first. -/
theorem targetList_pairwise (f : Family) (I : NonemptyInterval (Fin (2 ^ h))) :
    (targetList f I).Pairwise fun a b => toLex (address a) ≤ toLex (address b) :=
  Finset.pairwise_sort (Finset.univ : Finset (Target f I)) (· ≤ ·)

/-- A list of all the targets with strictly increasing addresses, heights first, is
`targetList`. -/
theorem targetList_eq_of_pairwise_lt (f : Family) (I : NonemptyInterval (Fin (2 ^ h)))
    (l : List (Target f I))
    (hl : l.Pairwise fun a b => toLex (address a) < toLex (address b)) (hmem : ∀ n, n ∈ l) :
    targetList f I = l := by
  have hnd : l.Nodup := hl.imp fun hab heq => (heq ▸ hab).false
  exact List.Perm.eq_of_pairwise (le := fun a b => toLex (address a) ≤ toLex (address b))
    (fun a b _ _ hab hba => address_injective f I (toLex.injective (le_antisymm hab hba)))
    (targetList_pairwise f I) (hl.imp le_of_lt)
    ((List.perm_ext_iff_of_nodup (targetList_nodup f I) hnd).mpr fun n => by simp [hmem n])

/-- The full interval has no target. -/
@[simp] theorem targetList_full (f : Family) (h : ℕ) :
    targetList f (no_index (⊤ : NonemptyInterval (Fin (2 ^ h)))) = [] :=
  List.eq_nil_iff_length_eq_zero.mpr (by simp)

/-- The tree tweaks of the targets, in the order of `targetList`, are distinct. -/
theorem nodup_map_tweak_targetList (P : HashInstance PP T X H h w v) (f : Family)
    (I : NonemptyInterval (Fin (2 ^ h))) : ((targetList f I).map (tweak P)).Nodup :=
  (targetList_nodup f I).map (tweak_injective P f I)

/-- The position of a target in `targetList`. -/
@[expose] def targetIndex {f : Family} {I : NonemptyInterval (Fin (2 ^ h))} (n : Target f I) : ℕ :=
  (targetList f I).idxOf n

theorem targetIndex_lt {f : Family} {I : NonemptyInterval (Fin (2 ^ h))} (n : Target f I) :
    targetIndex n < targetCapacity f I := by
  simpa [targetIndex] using List.idxOf_lt_length_of_mem (mem_targetList f I n)

/-- The target at position `targetIndex n` of `targetList` is `n`. -/
@[simp] theorem getElem?_targetList_targetIndex {f : Family} {I : NonemptyInterval (Fin (2 ^ h))}
    (n : Target f I) :
    (targetList f I)[targetIndex n]? = some n := by
  simp [targetIndex]

end GXMSS.Interval.Filler
