/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.MerkleTree.Addressed.Query

/-!
# Honest addressed opening queries

An honest opening queries the stored ordered children of visited ancestors. Address keys may
repeat: provenance identifies the actual ancestor, without assuming address-map injectivity.
-/

public section

namespace AddressedMerkleTree
open BinaryTree
variable {Y : Type*}

/-- Every query in an honest opening contains the stored ordered children of a visited ancestor. -/
theorem mem_openingQueries_honestTree {Address : Type*} {s : Skeleton}
    (addressKey : SkeletonInternalIndex s → Address)
    (nodeHash : Address → Y → Y → Y) (ld : LeafData Y s)
    (idx : SkeletonLeafIndex s) (query : NodeQuery Address Y)
    (hquery : query ∈ openingQueries addressKey nodeHash idx (ld.get idx)
      (InductiveMerkleTree.generateProof (buildMerkleTreeAddressedWithHash ld
        (fun a l r => nodeHash (addressKey a) l r)) idx)) :
    ∃ a : SkeletonInternalIndex s, a.IsAncestorOf idx ∧
      query.address = addressKey a ∧
      query.input = childPairAt
        (buildMerkleTreeAddressedWithHash ld (fun a l r => nodeHash (addressKey a) l r)) a := by
  induction idx with
  | ofLeaf => simp [openingQueries] at hquery
  | ofLeft idx ih =>
      cases ld with
      | internal left right =>
          rcases List.mem_cons.mp hquery with rfl | hquery
          · exact ⟨.ofInternal, trivial, rfl,
              congrArg (·, _) (addressed_functional_completeness idx left _)⟩
          · obtain ⟨a, ha⟩ := ih (fun a => addressKey (.ofLeft a)) left hquery
            exact ⟨.ofLeft a, ha⟩
  | ofRight idx ih =>
      cases ld with
      | internal left right =>
          rcases List.mem_cons.mp hquery with rfl | hquery
          · exact ⟨.ofInternal, trivial, rfl,
              congrArg (_, ·) (addressed_functional_completeness idx right _)⟩
          · obtain ⟨a, ha⟩ := ih (fun a => addressKey (.ofRight a)) right hquery
            exact ⟨.ofRight a, ha⟩

end AddressedMerkleTree
