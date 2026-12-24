/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.CryptoFoundations.MerkleTree.Inductive.Batch.Map
public import VCVio.CryptoFoundations.MerkleTree.Inductive.Batch.ToSingle

/-!
# Mapping Batch Openings to Single-Path Witnesses

Pointwise mapping of a batch opening commutes with reading a selected value and, for a
homomorphism of binary hash algebras, with expanding the pruned proof at any selected leaf.
These laws connect `Option.some`-mapped openings to the single-path deterministic security
kernel without changing the canonical batch-proof representation.
-/

@[expose] public section

namespace InductiveMerkleTree

open BinaryTree

universe u v

variable {α : Type u} {β : Type v}

/-- Reading a selected value from the selected tuple of a full tree recovers the tree value at
the corresponding leaf node. -/
theorem selectedValueAt_selectedValues_toLeafData {s : Skeleton}
    (tree : FullData α s) (selector : LeafData Bool s)
    (idx : SkeletonLeafIndex s) (hidx : selector.get idx = true) :
    selectedValueAt (selectedValues tree.toLeafData selector) idx hidx =
      tree.get idx.toNodeIndex := by
  induction idx with
  | ofLeaf =>
      cases tree
      obtain ⟨_ | _⟩ := selector
      · simp at hidx
      · rfl
  | ofLeft idx ih | ofRight idx ih => cases tree; cases selector; exact ih _ _ _

/-- Reading a selected value commutes with pointwise mapping. -/
@[simp]
theorem selectedValueAt_map (f : α → β) {s : Skeleton} {sel : LeafData Bool s}
    (values : SelectedValues α sel) (idx : SkeletonLeafIndex s)
    (hidx : sel.get idx = true) :
    selectedValueAt (values.map f) idx hidx = f (selectedValueAt values idx hidx) := by
  fun_induction selectedValueAt with
  | case1 => rfl
  | case2 | case3 => simpa [selectedValueAt]

/-- Expanding a mapped pruned proof at a selected leaf is the pointwise map of the original
single authentication path, provided the value map preserves the binary hash operation. -/
theorem batchToSingleProof_map
    (f : α → β) (hashα : α → α → α) (hashβ : β → β → β)
    (hhash : ∀ left right, f (hashα left right) = hashβ (f left) (f right))
    {s : Skeleton} {sel : LeafData Bool s} (values : SelectedValues α sel)
    (proof : BatchProof α sel) (idx : SkeletonLeafIndex s) (hidx : sel.get idx = true) :
    batchToSingleProof hashβ (values.map f) (proof.map f) idx hidx =
      (batchToSingleProof hashα values proof idx hidx).map f := by
  have hroot := @getPutativeBatchRootWithHash_map _ _ f hashα hashβ hhash
  fun_induction batchToSingleProof with
  | case1 => rfl
  | _ => simp only [List.Vector.map_cons, ← hroot]; exact congrArg _ ‹_›

end InductiveMerkleTree
