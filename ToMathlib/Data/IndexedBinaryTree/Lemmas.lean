/-
Copyright (c) 2024 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import ToMathlib.Data.IndexedBinaryTree.Basic


/-!
# Lemmas about Indexed Binary Trees

## TODOs

- More relationships between tree navigations
  - Which navigation sequences are equivalent to each other?
  - How do these navigations affect depth?
- API for flattening a tree to a list
- Define `Lattice` structure on trees
  - a subset relation on trees, mappings of indices to indices of supertrees


-/

@[expose] public section

namespace BinaryTree

section Navigation

/-- Below the root of a left subtree, `parent` commutes with `ofLeft`. -/
private theorem SkeletonNodeIndex.parent_ofLeft {left right : Skeleton}
    {idx p : SkeletonNodeIndex left} (h : idx.parent = some p) :
    (ofLeft (right := right) idx).parent = some (.ofLeft p) := by
  cases idx <;> simp_all [parent]

/-- Below the root of a right subtree, `parent` commutes with `ofRight`. -/
private theorem SkeletonNodeIndex.parent_ofRight {left right : Skeleton}
    {idx p : SkeletonNodeIndex right} (h : idx.parent = some p) :
    (ofRight (left := left) idx).parent = some (.ofRight p) := by
  cases idx <;> simp_all [parent]

/-- The parent of a left child, when it exists, is the node itself. -/
theorem SkeletonNodeIndex.leftChild_bind_parent {s : Skeleton}
    (idx : SkeletonNodeIndex s) :
    idx.leftChild >>= parent = idx.leftChild.map (fun _ => idx) := by
  induction idx with
  | ofLeaf => rfl
  | @ofInternal left _ => cases left <;> rfl
  | ofLeft idx ih => cases h : idx.leftChild <;> simp_all [leftChild, parent_ofLeft]
  | ofRight idx ih => cases h : idx.leftChild <;> simp_all [leftChild, parent_ofRight]

/-- The parent of a right child, when it exists, is the node itself. -/
theorem SkeletonNodeIndex.rightChild_bind_parent {s : Skeleton}
    (idx : SkeletonNodeIndex s) :
    idx.rightChild >>= parent = idx.rightChild.map (fun _ => idx) := by
  induction idx with
  | ofLeaf => rfl
  | @ofInternal _ right => cases right <;> rfl
  | ofLeft idx ih => cases h : idx.rightChild <;> simp_all [rightChild, parent_ofLeft]
  | ofRight idx ih => cases h : idx.rightChild <;> simp_all [rightChild, parent_ofRight]

/-- The parent of a node of depth zero is none. -/
theorem SkeletonNodeIndex.parent_of_depth_zero {s : Skeleton}
    (idx : SkeletonNodeIndex s) (h : idx.depth = 0) :
    parent idx = none := by
  cases idx <;> simp_all [depth, parent]

-- TODO?: reorder the arguments to `LeafData` etc. so that the skeleton comes first?

instance {s} : Functor (fun α => LeafData α s) where
  map f x := x.map f

instance {s} : Functor (fun α => InternalData α s) where
  map f x := x.map f

instance {s} : Functor (fun α => FullData α s) where
  map f x := x.map f


instance {s} : LawfulFunctor (fun α => LeafData α s) where
  map_const := rfl
  id_map x := by induction x <;> simp_all [Functor.map, LeafData.map]
  comp_map g h x := by induction x <;> simp_all [Functor.map, LeafData.map]

instance {s} : LawfulFunctor (fun α => InternalData α s) where
  map_const := rfl
  id_map x := by induction x <;> simp_all [Functor.map, InternalData.map]
  comp_map g h x := by induction x <;> simp_all [Functor.map, InternalData.map]

instance {s} : LawfulFunctor (fun α => FullData α s) where
  map_const := rfl
  id_map x := by induction x <;> simp_all [Functor.map, FullData.map]
  comp_map g h x := by induction x <;> simp_all [Functor.map, FullData.map]

end Navigation

/-! ## Skeleton size: depth and leafCount -/

section Size

@[simp]
theorem Skeleton.depth_leaf : Skeleton.leaf.depth = 0 := rfl

@[simp]
theorem Skeleton.depth_internal (left right : Skeleton) :
    (Skeleton.internal left right).depth = max left.depth right.depth + 1 := rfl

@[simp]
theorem Skeleton.leafCount_leaf : Skeleton.leaf.leafCount = 1 := rfl

@[simp]
theorem Skeleton.leafCount_internal (left right : Skeleton) :
    (Skeleton.internal left right).leafCount = left.leafCount + right.leafCount := rfl

/-- Every skeleton has at least one leaf. -/
theorem Skeleton.leafCount_pos : ∀ s : Skeleton, 0 < s.leafCount
  | Skeleton.leaf => Nat.zero_lt_one
  | Skeleton.internal left _ =>
    Nat.add_pos_left (Skeleton.leafCount_pos left) _

/-- The depth of any leaf index is bounded by the depth of its skeleton. -/
theorem SkeletonLeafIndex.depth_le_skeleton_depth :
    ∀ {s : Skeleton} (idx : SkeletonLeafIndex s), idx.depth ≤ s.depth
  | _, .ofLeaf => Nat.le_refl 0
  | _, .ofLeft idx =>
    Nat.succ_le_succ (idx.depth_le_skeleton_depth.trans (Nat.le_max_left ..))
  | _, .ofRight idx =>
    Nat.succ_le_succ (idx.depth_le_skeleton_depth.trans (Nat.le_max_right ..))

/-- The depth of any node index is bounded by the depth of its skeleton. -/
theorem SkeletonNodeIndex.depth_le_skeleton_depth :
    ∀ {s : Skeleton} (idx : SkeletonNodeIndex s), idx.depth ≤ s.depth
  | _, .ofLeaf | _, .ofInternal => Nat.zero_le _
  | _, .ofLeft idx =>
    Nat.succ_le_succ (idx.depth_le_skeleton_depth.trans (Nat.le_max_left ..))
  | _, .ofRight idx =>
    Nat.succ_le_succ (idx.depth_le_skeleton_depth.trans (Nat.le_max_right ..))

end Size

/-- Mapping labels commutes with lookup at a typed node. -/
@[simp]
theorem FullData.get_map {α β : Type*} {s : Skeleton} (f : α → β)
    (t : FullData α s) (i : SkeletonNodeIndex s) : (t.map f).get i = f (t.get i) := by
  induction i with
  | ofLeaf | ofInternal => cases t; rfl
  | ofLeft i ih | ofRight i ih => cases t; simp [FullData.map, ih]

/-- Bottom-up population retains the given leaf values. -/
@[simp]
theorem get_populateUp_leaf {α : Type*} {s : Skeleton} (t : LeafData α s)
    (f : α → α → α) (i : SkeletonLeafIndex s) :
    (populateUp t f).get i.toNodeIndex = t.get i := by
  induction i with
  | ofLeaf => cases t; rfl
  | ofLeft i ih | ofRight i ih =>
    cases t; simp [populateUp, SkeletonLeafIndex.toNodeIndex, ih]

end BinaryTree
