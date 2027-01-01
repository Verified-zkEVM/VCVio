/-
Copyright (c) 2026 Nicolas Consigny. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny
-/

module

public import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed.Climb

/-!
# Maps of perfect Merkle trees

Suppose a map sends each leaf to the leaf at the same index in a second tree
and commutes with node hashing. It sends subtree roots and authentication paths
to their counterparts in the second tree. Root recovery along a given path needs
only the condition on node hashing.
-/

public section

namespace PerfectMerkleTree

variable {Y Z : Type*} {f : Y → Z} {leaf : ℕ → Y} {leaf' : ℕ → Z}
  {node : ℕ → ℕ → Y → Y → Y} {node' : ℕ → ℕ → Z → Z → Z}

/-- If `f` sends leaves to corresponding leaves and commutes with node hashing, it sends
each subtree root to the corresponding root in the second tree. -/
theorem map_merkleRoot (hleaf : ∀ t, f (leaf t) = leaf' t)
    (hnode : ∀ z t l r, f (node z t l r) = node' z t (f l) (f r)) (z t : ℕ) :
    f (merkleRoot leaf node z t) = merkleRoot leaf' node' z t := by
  induction z generalizing t with
  | zero => exact hleaf t
  | succ z ih => simp only [merkleRoot_succ, hnode, ih]

/-- If `f` sends leaves to corresponding leaves and commutes with node hashing, it sends
each sibling on the authentication path to the corresponding sibling in the second tree. -/
theorem map_intrinsicAuthPath (hleaf : ∀ t, f (leaf t) = leaf' t)
    (hnode : ∀ z t l r, f (node z t l r) = node' z t (f l) (f r)) (idx z : ℕ) :
    (intrinsicAuthPath leaf node idx z).map f = intrinsicAuthPath leaf' node' idx z := by
  induction z with
  | zero => simp [intrinsicAuthPath]
  | succ z ih => simp only [intrinsicAuthPath, Vector.map_push, ih, map_merkleRoot hleaf hnode]

/-- If `f` commutes with node hashing, mapping the starting node and each sibling before
root recovery gives the same result as mapping the recovered root. -/
theorem map_climb (hnode : ∀ z t l r, f (node z t l r) = node' z t (f l) (f r))
    (idx : ℕ) (x : Y) (auth : List Y) :
    f (climb node idx x auth) = climb node' idx (f x) (auth.map f) := by
  induction auth using List.reverseRecOn with
  | nil => rfl
  | append_singleton auth a ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, climb_concat, List.length_map, ← ih]
    split <;> simp only [hnode]

end PerfectMerkleTree
