/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.MerkleTree.OrderedResolver
public import VCVio.CryptoFoundations.MerkleTree.Extractor
public import Mathlib.Data.Set.Card

/-!
# Decoded node support and extraction stability

Each supported oracle input decodes to at most two child labels. This gives the half-preimage
bound, independently of collisions and of overlap with the leaf-input encoding. A resolver
unchanged at reached labels reconstructs exactly the same partial tree.
-/

public section

open BinaryTree MerkleTreeHashing
namespace MerkleTreeExtractor
universe u v w
variable {X : Type u} {Y : Type v} {Address : Type w}

/-- Child components of successfully decoded supported node inputs. -/
@[expose]
def halfPreimages (decode : X → Option (Y × Y)) (D : X → Option Y) : Set Y :=
  {u | ∃ x c, D x ≠ none ∧ decode x = some c ∧ (u = c.1 ∨ u = c.2)}

/-- A supported input contributes at most its two decoded child components. -/
theorem ncard_halfPreimages_le (decode : X → Option (Y × Y)) (D : X → Option Y)
    (hD : {x | D x ≠ none}.Finite) :
    (halfPreimages decode D).ncard ≤ 2 * {x | D x ≠ none}.ncard := by
  rw [← Set.ncard_image_of_injective _ (Option.some_injective Y)]
  have hsub : some '' halfPreimages decode D ⊆
      (fun x => (decode x).map Prod.fst) '' {x | D x ≠ none} ∪
        (fun x => (decode x).map Prod.snd) '' {x | D x ≠ none} := by
    rintro _ ⟨_, ⟨x, c, hx, hd, rfl | rfl⟩, rfl⟩
    exacts [.inl ⟨x, hx, by simp [hd]⟩, .inr ⟨x, hx, by simp [hd]⟩]
  refine (Set.ncard_le_ncard hsub ((hD.image _).union (hD.image _))).trans ?_
  rw [two_mul]
  exact (Set.ncard_union_le _ _).trans
    (add_le_add (Set.ncard_image_le hD) (Set.ncard_image_le hD))

/-- Every recovered label belongs to a set containing the root and closed under resolved
children. -/
theorem treeWith_get_mem (resolve : Address → Y → Option (Y × Y)) (S : Set Y)
    (hclosed : ∀ address u, u ∈ S → ∀ c, resolve address u = some c → c.1 ∈ S ∧ c.2 ∈ S)
    (s : Skeleton) (addressKey : SkeletonInternalIndex s → Address) (root : Y)
    (hroot : root ∈ S) (i : SkeletonNodeIndex s) {u : Y}
    (h : (treeWith resolve s addressKey root).get i = some u) : u ∈ S := by
  induction s generalizing root with
  | leaf => cases i; cases h; exact hroot
  | internal l r ihl ihr =>
      have hnone := fun s => @populateDown_none_get_eq_none Y s (fun _ => (none, none)) rfl
      rw [treeWith] at h
      split at h
      · cases i <;> simp_all
      · next hc =>
        have hmem := hclosed _ root hroot _ hc
        cases i with
        | ofInternal => simp_all
        | ofLeft i => exact ihl _ _ hmem.1 i h
        | ofRight i => exact ihr _ _ hmem.2 i h

/-- Resolvers agreeing at every reached label reconstruct the same partial tree. -/
theorem treeWith_eq_of_eqOn (before after : Address → Y → Option (Y × Y)) (S : Set Y)
    (hclosed : ∀ address u, u ∈ S → ∀ c, before address u = some c → c.1 ∈ S ∧ c.2 ∈ S)
    (heq : ∀ address u, u ∈ S → after address u = before address u)
    (s : Skeleton) (addressKey : SkeletonInternalIndex s → Address) (root : Y) (hroot : root ∈ S) :
    treeWith after s addressKey root = treeWith before s addressKey root := by
  fun_induction treeWith before s addressKey root with
  | case1 => rfl
  | case2 => simp_all [treeWith]
  | case3 _ _ root _ _ _ hc ihl ihr =>
      have hmem := hclosed _ root hroot _ hc
      simp [treeWith, heq _ root hroot, hc, ihl hmem.1, ihr hmem.2]

end MerkleTreeExtractor
