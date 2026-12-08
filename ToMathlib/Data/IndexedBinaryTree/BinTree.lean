/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Data.Tree.Basic
public import ToMathlib.Data.IndexedBinaryTree.Equiv

/-!
# Binary trees with their skeleton as data

`BinTree L N` is a binary tree whose leaves carry an `L` and whose internal nodes carry an `N`,
with no type index. A tree indexed by its skeleton, together with that skeleton, is one such tree:

* `FullData.sigmaEquivBinTree`: a skeleton with a value at every node is a `BinTree α α`;
* `InternalData.sigmaEquivBinTree`: a skeleton with a value at every internal node is a
  `BinTree Unit α`;
* `SkeletonInternalIndex.sigmaFunEquivBinTree`: a skeleton with a map from its internal indices is
  a `BinTree Unit α`.

These forms put a skeleton and its decoration into one inductive type with no index, which is what
serialization and recursion over a flat stream of nodes need; `BinTree.preorder` is that stream.
The equivalences unfold along the constructors (`FullData.toBinTree_internal`,
`SkeletonInternalIndex.sigmaFunEquivBinTree_internal`).

With unit leaves, `BinTree Unit α` is Mathlib's `BinaryTree α`, a leaf becoming `nil`
(`BinTree.equivBinaryTree`). The separate leaf type is what `FullData` needs, since its leaves carry
values too, and it gives all three forms one type and one serialization.
-/

public section

universe u v

namespace BinaryTree

/-- A binary tree whose leaves carry an `L` and whose internal nodes carry an `N`. -/
inductive BinTree (L : Type u) (N : Type v) : Type (max u v)
  /-- A leaf with its value. -/
  | leaf (value : L)
  /-- An internal node with its value and its two subtrees. -/
  | node (value : N) (left right : BinTree L N)
  deriving DecidableEq

namespace BinTree

variable {L : Type u} {N : Type v}

/-- The skeleton of a tree: its shape without values. -/
@[expose] def skeleton : BinTree L N → Skeleton
  | .leaf _ => .leaf
  | .node _ left right => .internal left.skeleton right.skeleton

@[simp] theorem skeleton_leaf (value : L) : (leaf value : BinTree L N).skeleton = .leaf := rfl

@[simp] theorem skeleton_node (value : N) (left right : BinTree L N) :
    (node value left right).skeleton = .internal left.skeleton right.skeleton := rfl

/-- The nodes of a tree in preorder: a leaf as its value on the left, an internal node as its value
on the right followed by the nodes of its left and then its right subtree. -/
@[expose] def preorder : BinTree L N → List (L ⊕ N)
  | .leaf value => [.inl value]
  | .node value left right => .inr value :: (left.preorder ++ right.preorder)

@[simp] theorem preorder_leaf (value : L) :
    (leaf value : BinTree L N).preorder = [.inl value] := rfl

@[simp] theorem preorder_node (value : N) (left right : BinTree L N) :
    (node value left right).preorder = .inr value :: (left.preorder ++ right.preorder) := rfl

/-- A tree with unit leaves as Mathlib's `BinaryTree`, each leaf becoming `nil`. -/
@[expose] def toBinaryTree : BinTree Unit N → BinaryTree N
  | .leaf () => .nil
  | .node value left right => .node value left.toBinaryTree right.toBinaryTree

/-- Mathlib's `BinaryTree` as a tree with unit leaves, `nil` becoming a leaf. -/
@[expose] def ofBinaryTree : BinaryTree N → BinTree Unit N
  | .nil => .leaf ()
  | .node value left right => .node value (ofBinaryTree left) (ofBinaryTree right)

/-- A tree with unit leaves is Mathlib's `BinaryTree`. -/
@[expose] def equivBinaryTree (N : Type v) : BinTree Unit N ≃ BinaryTree N where
  toFun := toBinaryTree
  invFun := ofBinaryTree
  left_inv t := by
    induction t with
    | leaf => rfl
    | node value left right ihl ihr => simp only [toBinaryTree, ofBinaryTree, ihl, ihr]
  right_inv t := by
    induction t with
    | nil => rfl
    | node value left right ihl ihr => simp only [toBinaryTree, ofBinaryTree, ihl, ihr]

end BinTree

/-- Two skeleton-indexed trees joined under an internal node agree as dependent pairs when their
subtrees do. -/
private theorem sigma_internal_congr {F : Skeleton → Type u}
    (mk : ∀ {s₁ s₂ : Skeleton}, F s₁ → F s₂ → F (.internal s₁ s₂)) {s₁ s₁' s₂ s₂' : Skeleton}
    {a : F s₁} {a' : F s₁'} {b : F s₂} {b' : F s₂'}
    (h₁ : (⟨s₁, a⟩ : Σ s, F s) = ⟨s₁', a'⟩) (h₂ : (⟨s₂, b⟩ : Σ s, F s) = ⟨s₂', b'⟩) :
    (⟨.internal s₁ s₂, mk a b⟩ : Σ s, F s) = ⟨.internal s₁' s₂', mk a' b'⟩ := by
  cases h₁
  cases h₂
  rfl

/-! ## Values at every node -/

section FullData

variable {α : Type u}

/-- A tree with a value at every node as a `BinTree`. -/
@[expose] def FullData.toBinTree : {s : Skeleton} → FullData α s → BinTree α α
  | _, .leaf value => .leaf value
  | _, .internal value left right => .node value left.toBinTree right.toBinTree

/-- A `BinTree` with values of one type as a tree indexed by its skeleton. -/
@[expose] def BinTree.toFullData : (t : BinTree α α) → FullData α t.skeleton
  | .leaf value => .leaf value
  | .node value left right => .internal value left.toFullData right.toFullData

@[simp] theorem FullData.toBinTree_leaf (value : α) :
    (FullData.leaf value).toBinTree = .leaf value := rfl

@[simp] theorem FullData.toBinTree_internal {left right : Skeleton} (value : α)
    (leftData : FullData α left) (rightData : FullData α right) :
    (FullData.internal value leftData rightData).toBinTree =
      .node value leftData.toBinTree rightData.toBinTree := rfl

theorem FullData.skeleton_toBinTree : {s : Skeleton} → (t : FullData α s) →
    t.toBinTree.skeleton = s
  | _, .leaf _ => rfl
  | _, .internal _ left right => by
    rw [toBinTree_internal, BinTree.skeleton_node, skeleton_toBinTree left,
      skeleton_toBinTree right]

theorem BinTree.toBinTree_toFullData : (t : BinTree α α) → t.toFullData.toBinTree = t
  | .leaf _ => rfl
  | .node value _ _ =>
    congrArg₂ (BinTree.node value) (toBinTree_toFullData _) (toBinTree_toFullData _)

theorem FullData.sigma_toFullData_toBinTree : {s : Skeleton} → (t : FullData α s) →
    (⟨t.toBinTree.skeleton, t.toBinTree.toFullData⟩ : Σ s, FullData α s) = ⟨s, t⟩
  | _, .leaf _ => rfl
  | _, .internal value left right =>
    sigma_internal_congr (F := FullData α) (.internal value) (sigma_toFullData_toBinTree left)
      (sigma_toFullData_toBinTree right)

/-- A skeleton with a value at every node is a `BinTree` with values of one type. -/
@[expose] def FullData.sigmaEquivBinTree (α : Type u) :
    (Σ s, FullData α s) ≃ BinTree α α where
  toFun t := t.2.toBinTree
  invFun t := ⟨t.skeleton, t.toFullData⟩
  left_inv t := FullData.sigma_toFullData_toBinTree t.2
  right_inv := BinTree.toBinTree_toFullData

@[simp] theorem FullData.sigmaEquivBinTree_apply {s : Skeleton} (t : FullData α s) :
    FullData.sigmaEquivBinTree α ⟨s, t⟩ = t.toBinTree := rfl

end FullData

/-! ## Values at internal nodes -/

section InternalData

variable {α : Type u}

/-- A tree with a value at every internal node as a `BinTree` with unit leaves. -/
@[expose] def InternalData.toBinTree : {s : Skeleton} → InternalData α s → BinTree Unit α
  | _, .leaf => .leaf ()
  | _, .internal value left right => .node value left.toBinTree right.toBinTree

/-- A `BinTree` with unit leaves as a tree indexed by its skeleton with values at internal nodes. -/
@[expose] def BinTree.toInternalData : (t : BinTree Unit α) → InternalData α t.skeleton
  | .leaf _ => .leaf
  | .node value left right => .internal value left.toInternalData right.toInternalData

@[simp] theorem InternalData.toBinTree_leaf :
    (InternalData.leaf : InternalData α .leaf).toBinTree = .leaf () := rfl

@[simp] theorem InternalData.toBinTree_internal {left right : Skeleton} (value : α)
    (leftData : InternalData α left) (rightData : InternalData α right) :
    (InternalData.internal value leftData rightData).toBinTree =
      .node value leftData.toBinTree rightData.toBinTree := rfl

theorem BinTree.toBinTree_toInternalData : (t : BinTree Unit α) → t.toInternalData.toBinTree = t
  | .leaf () => rfl
  | .node value _ _ =>
    congrArg₂ (BinTree.node value) (toBinTree_toInternalData _) (toBinTree_toInternalData _)

theorem InternalData.sigma_toInternalData_toBinTree : {s : Skeleton} →
    (t : InternalData α s) →
    (⟨t.toBinTree.skeleton, t.toBinTree.toInternalData⟩ : Σ s, InternalData α s) = ⟨s, t⟩
  | _, .leaf => rfl
  | _, .internal value left right =>
    sigma_internal_congr (F := InternalData α) (.internal value)
      (sigma_toInternalData_toBinTree left) (sigma_toInternalData_toBinTree right)

/-- A skeleton with a value at every internal node is a `BinTree` with unit leaves. -/
@[expose] def InternalData.sigmaEquivBinTree (α : Type u) :
    (Σ s, InternalData α s) ≃ BinTree Unit α where
  toFun t := t.2.toBinTree
  invFun t := ⟨t.skeleton, t.toInternalData⟩
  left_inv t := InternalData.sigma_toInternalData_toBinTree t.2
  right_inv := BinTree.toBinTree_toInternalData

/-- A skeleton with a map from its internal indices is a `BinTree` with unit leaves. -/
@[expose] def SkeletonInternalIndex.sigmaFunEquivBinTree (α : Type u) :
    (Σ s, SkeletonInternalIndex s → α) ≃ BinTree Unit α :=
  (Equiv.sigmaCongrRight fun s => (InternalData.equivIndexFun s).symm).trans
    (InternalData.sigmaEquivBinTree α)

@[simp] theorem SkeletonInternalIndex.sigmaFunEquivBinTree_leaf
    (f : SkeletonInternalIndex .leaf → α) :
    SkeletonInternalIndex.sigmaFunEquivBinTree α ⟨.leaf, f⟩ = .leaf () := rfl

@[simp] theorem SkeletonInternalIndex.sigmaFunEquivBinTree_internal {left right : Skeleton}
    (f : SkeletonInternalIndex (.internal left right) → α) :
    SkeletonInternalIndex.sigmaFunEquivBinTree α ⟨.internal left right, f⟩ =
      .node (f .ofInternal)
        (SkeletonInternalIndex.sigmaFunEquivBinTree α ⟨left, fun i => f (.ofLeft i)⟩)
        (SkeletonInternalIndex.sigmaFunEquivBinTree α ⟨right, fun i => f (.ofRight i)⟩) := rfl

end InternalData

end BinaryTree
