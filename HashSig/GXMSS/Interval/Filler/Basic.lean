/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.FrontierCount
public import HashSig.GXMSS.Interval.Merkle.Construction

/-!
# The two families of inactive frontier nodes

A node on the inactive frontier of an interval stands for a leaf, which the full tree computes by
hashing an endpoint vector, or for an internal node, computed by hashing an ordered pair of
children. The interval tree samples its digest instead, so an opening of it is a preimage of that
kind. `Target f I` is the type of
frontier nodes of family `f`, with its address, its tree tweak and the embedding of its hash input.
The two families partition the frontier, so together they have at most one node for each inactive
epoch, and at most `2 * h` nodes.
-/

public section

namespace GXMSS.Interval.Filler

open GXMSS.IntervalMerkle

variable {PP T X H : Type} {h w v : ℕ}

/-- The two kinds of hash input that a digest at an inactive frontier node can be opened to. -/
inductive Family
  /-- A leaf hashes its endpoint vector. -/
  | endpointVector
  /-- An internal node hashes its ordered left and right children. -/
  | childPair
  deriving DecidableEq, Repr

/-- The other family. -/
@[expose] def Family.other : Family → Family
  | .endpointVector => .childPair
  | .childPair => .endpointVector

/-- The hash input of a frontier node of the given family. -/
@[expose] def Input (f : Family) (H : Type) (v : ℕ) : Type :=
  match f with
  | .endpointVector => Fin v → H
  | .childPair => H × H

instance (f : Family) [SampleableType H] : SampleableType (Input f H v) := by
  cases f <;> unfold Input <;> infer_instance

/-- A frontier node belongs to the endpoint-vector family at height zero and to the child-pair
family above it. -/
@[expose] def HasFamily (f : Family) {I : NonemptyInterval (Fin (2 ^ h))}
    (node : Subtree.FrontierNode I) : Prop :=
  match f with
  | .endpointVector => node.val.1.val = 0
  | .childPair => 0 < node.val.1.val

instance (f : Family) (I : NonemptyInterval (Fin (2 ^ h))) (node : Subtree.FrontierNode I) :
    Decidable (HasFamily f node) := by
  cases f <;> unfold HasFamily <;> infer_instance

/-- A frontier node belongs to exactly one family. -/
@[simp] theorem hasFamily_other_iff (f : Family) {I : NonemptyInterval (Fin (2 ^ h))}
    (node : Subtree.FrontierNode I) :
    HasFamily f.other node ↔ ¬ HasFamily f node := by
  cases f <;> simp [HasFamily, Family.other, Nat.pos_iff_ne_zero]

/-- The frontier nodes of one family. -/
@[expose] def Target (f : Family) (I : NonemptyInterval (Fin (2 ^ h))) :=
  { node : Subtree.FrontierNode I // HasFamily f node }

instance (f : Family) (I : NonemptyInterval (Fin (2 ^ h))) : Fintype (Target f I) :=
  inferInstanceAs (Fintype { node : Subtree.FrontierNode I // HasFamily f node })

instance (f : Family) (I : NonemptyInterval (Fin (2 ^ h))) : DecidableEq (Target f I) :=
  inferInstanceAs (DecidableEq { node : Subtree.FrontierNode I // HasFamily f node })

instance (f : Family) (h : ℕ) : IsEmpty (Target f (⊤ : NonemptyInterval (Fin (2 ^ h)))) where
  false n := isEmptyElim n.val

/-- The Merkle address of a target: its height and its index at that height. -/
@[expose] def address {f : Family} {I : NonemptyInterval (Fin (2 ^ h))} (n : Target f I) :
    Fin (h + 1) × Fin (2 ^ h) :=
  n.val.val

/-- Distinct targets have distinct addresses. -/
theorem address_injective (f : Family) (I : NonemptyInterval (Fin (2 ^ h))) :
    Function.Injective (address (f := f) (I := I)) :=
  fun _ _ hab => Subtype.ext (Subtype.ext hab)

/-- The tree tweak at a target's address. -/
@[expose] def tweak (P : HashInstance PP T X H h w v) {f : Family}
    {I : NonemptyInterval (Fin (2 ^ h))}
    (n : Target f I) : T := P.treeTweak (address n)

/-- Distinct targets have distinct tree tweaks. -/
theorem tweak_injective (P : HashInstance PP T X H h w v) (f : Family)
    (I : NonemptyInterval (Fin (2 ^ h))) :
    Function.Injective (tweak P (f := f) (I := I)) :=
  P.treeTweak.injective.comp (address_injective f I)

/-- The embedding of a family's hash inputs into the hash domain. -/
@[expose] def embed (P : HashInstance PP T X H h w v) (f : Family) : Input f H v ↪ X :=
  match f with
  | .endpointVector => P.vectorInput
  | .childPair => P.pairInput

/-- The number of frontier nodes of one family. -/
@[expose] def targetCapacity (f : Family) (I : NonemptyInterval (Fin (2 ^ h))) : ℕ := Fintype.card
    (Target f I)

/-- The full interval has no target of either family. -/
@[simp] theorem targetCapacity_full (f : Family) (h : ℕ) :
    targetCapacity f (no_index (⊤ : NonemptyInterval (Fin (2 ^ h)))) = 0 := Fintype.card_eq_zero

/-- The two families partition the inactive frontier. -/
theorem targetCapacity_endpointVector_add_childPair (I : NonemptyInterval (Fin (2 ^ h))) :
    targetCapacity .endpointVector I + targetCapacity .childPair I =
      Fintype.card (Subtree.FrontierNode I) := by
  rw [targetCapacity, targetCapacity, ← Fintype.card_sum]
  exact Fintype.card_congr <| (Equiv.sumCongr (Equiv.refl _)
    (Equiv.subtypeEquivRight (hasFamily_other_iff .endpointVector))).trans (Equiv.sumCompl _)

/-- The two families together have at most one target for each inactive epoch. -/
theorem targetCapacity_endpointVector_add_childPair_le (I : NonemptyInterval (Fin (2 ^ h))) :
    targetCapacity .endpointVector I + targetCapacity .childPair I ≤ 2 ^ h - activeEpochCount I :=
  (targetCapacity_endpointVector_add_childPair I).trans_le (frontier_card_le_inactive I)

/-- The two families together have at most `2 * h` targets, at most two at each height below the
root. -/
theorem targetCapacity_endpointVector_add_childPair_le_two_mul
    (I : NonemptyInterval (Fin (2 ^ h))) :
    targetCapacity .endpointVector I + targetCapacity .childPair I ≤ 2 * h :=
  (targetCapacity_endpointVector_add_childPair I).trans_le (frontier_card_le_two_mul I)

end GXMSS.Interval.Filler
