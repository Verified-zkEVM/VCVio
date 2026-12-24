/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.MerkleTree.Addressed.Query

/-!
# Ancestor-local congruence for addressed Merkle openings

Root recovery visits only the ancestors of the selected leaf. Agreement there preserves the
recomputed root and the complete ordered list of node-query inputs under an address rekeying.
No injectivity of the address map is required.
-/

public section

namespace AddressedMerkleTree

/-- Putative recovery depends only on pair hashes along the selected leaf's ancestors. -/
theorem getPutativeRootAddressedWithHash_congr_ancestors {Y : Type*} {s : BinaryTree.Skeleton}
    (node₁ node₂ : BinaryTree.SkeletonInternalIndex s → Y → Y → Y)
    (idx : BinaryTree.SkeletonLeafIndex s) (value : Y)
    (path : List.Vector Y idx.depth)
    (hn : ∀ a, a.IsAncestorOf idx → ∀ l r, node₁ a l r = node₂ a l r) :
    AddressedMerkleTree.getPutativeRootAddressedWithHash node₁ idx value path =
      AddressedMerkleTree.getPutativeRootAddressedWithHash node₂ idx value path := by
  induction idx with
  | ofLeaf => rfl
  | ofLeft sub ih =>
    rw [getPutativeRootAddressedWithHash, ih _ _ path.tail fun a ha => hn (.ofLeft a) ha]
    exact hn .ofInternal trivial _ _
  | ofRight sub ih =>
    rw [getPutativeRootAddressedWithHash, ih _ _ path.tail fun a ha => hn (.ofRight a) ha]
    exact hn .ofInternal trivial _ _

/-- Rekeying an opening preserves the ordered query inputs when keys and hashes agree
at every visited ancestor. -/
theorem openingQueries_rekey {A B Y : Type*} {s : BinaryTree.Skeleton}
    (key₁ : BinaryTree.SkeletonInternalIndex s → A) (hash₁ : A → Y → Y → Y)
    (key₂ : BinaryTree.SkeletonInternalIndex s → B) (hash₂ : B → Y → Y → Y)
    (rekey : A → B) (idx : BinaryTree.SkeletonLeafIndex s) (leaf : Y)
    (path : List.Vector Y idx.depth)
    (hk : ∀ a, a.IsAncestorOf idx → rekey (key₁ a) = key₂ a)
    (hn : ∀ a, a.IsAncestorOf idx → ∀ l r,
      hash₁ (key₁ a) l r = hash₂ (key₂ a) l r) :
    (AddressedMerkleTree.openingQueries key₁ hash₁ idx leaf path).map
      (fun q => (⟨rekey q.address, q.input⟩ : AddressedMerkleTree.NodeQuery B Y)) =
      AddressedMerkleTree.openingQueries key₂ hash₂ idx leaf path := by
  induction idx with
  | ofLeaf => rfl
  | ofLeft idx ih =>
    have hc := getPutativeRootAddressedWithHash_congr_ancestors _ _ idx leaf path.tail
      fun a ha => hn (.ofLeft a) ha
    simp only [openingQueries, List.map_cons, hc, hk .ofInternal trivial]
    exact congrArg _ (ih _ _ path.tail (fun a => hk (.ofLeft a)) fun a => hn (.ofLeft a))
  | ofRight idx ih =>
    have hc := getPutativeRootAddressedWithHash_congr_ancestors _ _ idx leaf path.tail
      fun a ha => hn (.ofRight a) ha
    simp only [openingQueries, List.map_cons, hc, hk .ofInternal trivial]
    exact congrArg _ (ih _ _ path.tail (fun a => hk (.ofRight a)) fun a => hn (.ofRight a))

end AddressedMerkleTree
