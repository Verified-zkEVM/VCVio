/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Alexander Hicks
-/

module

public import VCVio.CryptoFoundations.MerkleTree.Addressed.Monadic
public import VCVio.OracleComp.QueryTracking.QueryBound
import ToMathlib.Data.IndexedBinaryTree.Lemmas

/-!
# Query bounds for effectful addressed Merkle traversals

This module owns structural query bounds for the typed addressed engine.  Adapters such as the
natural-number-indexed perfect-tree API and security proofs should instantiate these theorems
rather than repeat the induction over a leaf index.
-/

@[expose] public section

namespace AddressedMerkleTree

open BinaryTree OracleComp OracleSpec

universe u

variable {ι Y : Type u} {spec : OracleSpec.{u, u} ι}

/-- Root recovery invokes its internal-node callback once per authentication-path entry. -/
theorem isTotalQueryBound_getPutativeRootAddressedM
    {s : Skeleton}
    (nodeHash : SkeletonInternalIndex s → Y → Y → OracleComp spec Y)
    (nodeBudget : ℕ) (idx : SkeletonLeafIndex s) (node : Y)
    (proof : List.Vector Y idx.depth)
    (hnode : ∀ a l r, IsTotalQueryBound (nodeHash a l r) nodeBudget) :
    IsTotalQueryBound (getPutativeRootAddressedM nodeHash idx node proof)
      (idx.depth * nodeBudget) := by
  induction idx generalizing node with
  | ofLeaf => exact isTotalQueryBound_pure _ _
  | ofLeft idx ih =>
      simp only [getPutativeRootAddressedM]
      have hchild := ih (nodeHash := fun a => nodeHash (.ofLeft a))
        (node := node) (proof := proof.tail) (fun a => hnode (.ofLeft a))
      have hroot := hnode .ofInternal
      simpa [SkeletonLeafIndex.depth, Nat.add_mul] using
        isTotalQueryBound_bind hchild fun child => hroot child proof.head
  | ofRight idx ih =>
      simp only [getPutativeRootAddressedM]
      have hchild := ih (nodeHash := fun a => nodeHash (.ofRight a))
        (node := node) (proof := proof.tail) (fun a => hnode (.ofRight a))
      have hroot := hnode .ofInternal
      simpa [SkeletonLeafIndex.depth, Nat.add_mul] using
        isTotalQueryBound_bind hchild fun child => hroot proof.head child

/-- Unit-cost root recovery makes at most the depth of the containing skeleton many queries. -/
theorem isTotalQueryBound_getPutativeRootAddressedM_skeleton_depth
    {s : Skeleton}
    (nodeHash : SkeletonInternalIndex s → Y → Y → OracleComp spec Y)
    (idx : SkeletonLeafIndex s) (node : Y) (proof : List.Vector Y idx.depth)
    (hnode : ∀ a l r, IsTotalQueryBound (nodeHash a l r) 1) :
    IsTotalQueryBound (getPutativeRootAddressedM nodeHash idx node proof) s.depth := by
  have h := isTotalQueryBound_getPutativeRootAddressedM nodeHash 1 idx node proof hnode
  exact h.mono (by simpa using idx.depth_le_skeleton_depth)

/-- The total of a budget given per leaf: the sum of `budget` over the leaves of `s`. -/
def leafBudgetSum {s : Skeleton} (budget : SkeletonLeafIndex s → ℕ) : ℕ :=
  match s, budget with
  | .leaf, budget => budget .ofLeaf
  | .internal _ _, budget =>
      leafBudgetSum (fun i => budget (.ofLeft i)) + leafBudgetSum (fun i => budget (.ofRight i))

/-- A constant budget `b` per leaf totals `s.leafCount * b`. -/
theorem leafBudgetSum_const (s : Skeleton) (b : ℕ) :
    leafBudgetSum (fun _ : SkeletonLeafIndex s => b) = s.leafCount * b := by
  induction s with
  | leaf => simp [leafBudgetSum, Skeleton.leafCount]
  | internal sl sr ihl ihr => simp [leafBudgetSum, Skeleton.leafCount, ihl, ihr, add_mul]

/-- The internal nodes of `Skeleton.internal sl sr`: those of the two subtrees and the root. -/
private theorem leafCount_internal_sub_one (sl sr : Skeleton) :
    (Skeleton.internal sl sr).leafCount - 1 = (sl.leafCount - 1) + (sr.leafCount - 1) + 1 := by
  have := sl.leafCount_pos
  have := sr.leafCount_pos
  rw [Skeleton.leafCount_internal]
  omega

/-- A leaf count times `b` is one `b` more than the leaf count less one times `b`. -/
private theorem leafCount_mul_eq (s : Skeleton) (b : ℕ) :
    s.leafCount * b = (s.leafCount - 1) * b + b := by
  have := s.leafCount_pos
  rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ s.leafCount)]

/-- A budget of at most `b` at every leaf totals at most `s.leafCount * b`. -/
private theorem leafBudgetSum_le_const {s : Skeleton} {budget : SkeletonLeafIndex s → ℕ} {b : ℕ}
    (h : ∀ i, budget i ≤ b) : leafBudgetSum budget ≤ s.leafCount * b := by
  induction s with
  | leaf => simpa [leafBudgetSum, Skeleton.leafCount] using h .ofLeaf
  | internal sl sr ihl ihr =>
      simpa [leafBudgetSum, Skeleton.leafCount, add_mul] using
        add_le_add (ihl (budget := fun i => budget (.ofLeft i)) fun _ => h _)
          (ihr (budget := fun i => budget (.ofRight i)) fun _ => h _)

/-- A budget of at most `b` at every leaf but `j`, and at most `c` at `j`, totals at most
`(s.leafCount - 1) * b + c`. -/
private theorem leafBudgetSum_le_of_ne {s : Skeleton} {budget : SkeletonLeafIndex s → ℕ}
    (j : SkeletonLeafIndex s) {b c : ℕ} (hb : ∀ i, i ≠ j → budget i ≤ b) (hc : budget j ≤ c) :
    leafBudgetSum budget ≤ (s.leafCount - 1) * b + c := by
  induction j with
  | ofLeaf => simpa [leafBudgetSum, Skeleton.leafCount] using hc
  | @ofLeft sl sr j ih =>
      have hl := ih (budget := fun i => budget (.ofLeft i))
        (fun i hi => hb _ fun h => hi (by cases h; rfl)) hc
      have hr := leafBudgetSum_le_const (budget := fun i => budget (.ofRight i)) (b := b)
        fun i => hb _ fun h => by cases h
      calc leafBudgetSum budget ≤ ((sl.leafCount - 1) * b + c) + sr.leafCount * b :=
            add_le_add hl hr
        _ = _ := by
          rw [leafCount_internal_sub_one, leafCount_mul_eq sr]
          ring
  | @ofRight sl sr j ih =>
      have hl := leafBudgetSum_le_const (budget := fun i => budget (.ofLeft i)) (b := b)
        fun i => hb _ fun h => by cases h
      have hr := ih (budget := fun i => budget (.ofRight i))
        (fun i hi => hb _ fun h => hi (by cases h; rfl)) hc
      calc leafBudgetSum budget ≤ sl.leafCount * b + ((sr.leafCount - 1) * b + c) :=
            add_le_add hl hr
        _ = _ := by
          rw [leafCount_internal_sub_one, leafCount_mul_eq sl]
          ring

/-- Construction makes at most `budget i` `p`-queries at the leaf `i` and `nodeBudget` at each
internal node: at most `leafBudgetSum budget + (s.leafCount - 1) * nodeBudget` on every path. -/
theorem isQueryBoundP_buildMerkleTreeAddressedM_leafBudgetSum {s : Skeleton} {p : ι → Prop}
    [DecidablePred p] (leaf : SkeletonLeafIndex s → OracleComp spec Y)
    (nodeHash : SkeletonInternalIndex s → Y → Y → OracleComp spec Y)
    (budget : SkeletonLeafIndex s → ℕ) {nodeBudget : ℕ}
    (hleaf : ∀ i, IsQueryBoundP (leaf i) p (budget i))
    (hnode : ∀ a l r, IsQueryBoundP (nodeHash a l r) p nodeBudget) :
    IsQueryBoundP (buildMerkleTreeAddressedM leaf nodeHash) p
      (leafBudgetSum budget + (s.leafCount - 1) * nodeBudget) := by
  induction s with
  | leaf => simpa [buildMerkleTreeAddressedM, leafBudgetSum, Skeleton.leafCount] using hleaf .ofLeaf
  | internal sl sr ihl ihr =>
      have hl := ihl (fun i => leaf (.ofLeft i)) (fun a => nodeHash (.ofLeft a))
        (fun i => budget (.ofLeft i)) (fun i => hleaf _) (fun a => hnode _)
      have hr := ihr (fun i => leaf (.ofRight i)) (fun a => nodeHash (.ofRight a))
        (fun i => budget (.ofRight i)) (fun i => hleaf _) (fun a => hnode _)
      simp only [buildMerkleTreeAddressedM]
      refine isQueryBoundP_bind_le hl (fun _ _ => isQueryBoundP_bind_le hr
        (fun _ _ => isQueryBoundP_bind_le (hnode .ofInternal _ _)
          (fun _ _ => isQueryBoundP_pure _ _ 0) le_rfl) le_rfl) (le_of_eq ?_)
      rw [leafBudgetSum, leafCount_internal_sub_one]
      ring

/-- Construction makes at most `leafBudget` `p`-queries per leaf and `nodeBudget` per internal node:
at most `s.leafCount * leafBudget + (s.leafCount - 1) * nodeBudget` on every path. -/
theorem isQueryBoundP_buildMerkleTreeAddressedM {s : Skeleton} {p : ι → Prop} [DecidablePred p]
    (leaf : SkeletonLeafIndex s → OracleComp spec Y)
    (nodeHash : SkeletonInternalIndex s → Y → Y → OracleComp spec Y) {leafBudget nodeBudget : ℕ}
    (hleaf : ∀ i, IsQueryBoundP (leaf i) p leafBudget)
    (hnode : ∀ a l r, IsQueryBoundP (nodeHash a l r) p nodeBudget) :
    IsQueryBoundP (buildMerkleTreeAddressedM leaf nodeHash) p
      (s.leafCount * leafBudget + (s.leafCount - 1) * nodeBudget) := by
  simpa only [leafBudgetSum_const] using
    isQueryBoundP_buildMerkleTreeAddressedM_leafBudgetSum leaf nodeHash (fun _ => leafBudget)
      hleaf hnode

/-- Construction with one leaf `j` of its own budget: if every other leaf makes at most
`leafBudget` `p`-queries, the leaf `j` at most `jBudget`, and every internal node at most
`nodeBudget`, construction makes at most
`(s.leafCount - 1) * leafBudget + jBudget + (s.leafCount - 1) * nodeBudget` on every path. -/
theorem isQueryBoundP_buildMerkleTreeAddressedM_of_ne {s : Skeleton} {p : ι → Prop}
    [DecidablePred p] (leaf : SkeletonLeafIndex s → OracleComp spec Y)
    (nodeHash : SkeletonInternalIndex s → Y → Y → OracleComp spec Y) (j : SkeletonLeafIndex s)
    {leafBudget jBudget nodeBudget : ℕ}
    (hleaf : ∀ i, i ≠ j → IsQueryBoundP (leaf i) p leafBudget)
    (hj : IsQueryBoundP (leaf j) p jBudget)
    (hnode : ∀ a l r, IsQueryBoundP (nodeHash a l r) p nodeBudget) :
    IsQueryBoundP (buildMerkleTreeAddressedM leaf nodeHash) p
      ((s.leafCount - 1) * leafBudget + jBudget + (s.leafCount - 1) * nodeBudget) := by
  classical
  refine (isQueryBoundP_buildMerkleTreeAddressedM_leafBudgetSum leaf nodeHash
    (fun i => if i = j then jBudget else leafBudget) (fun i => ?_) hnode).mono
    (Nat.add_le_add_right (leafBudgetSum_le_of_ne j (fun i hi => by simp [hi]) (by simp)) _)
  by_cases hi : i = j
  · subst hi
    simpa using hj
  · simpa [hi] using hleaf i hi

/-! ## Pathwise predicates

A predicate on the programs of a monad that holds of every `pure` and is preserved by `bind`
holds of a root recomputation as soon as it holds of every node hash the recomputation issues.
Those node hashes are exactly the internal nodes on the root path of the opened leaf
(`SkeletonInternalIndex.IsAncestorOf`), one per level.  For an `OracleComp`, one such predicate
is `fun oa => OracleComp.IsQueryBound oa () (fun t _ => P t) (fun _ _ => ())` for any query
predicate `P`, by `OracleComp.isQueryBound_pure` and `OracleComp.isQueryBound_bind`. -/

section PathwisePredicate

universe w

variable {m : Type u → Type w} [Monad m]
  (Q : ∀ {α : Type u}, m α → Prop)
  (hpure : ∀ {α : Type u} (x : α), Q (pure x))
  (hbind : ∀ {α β : Type u} (oa : m α) (ob : α → m β), Q oa → (∀ x, Q (ob x)) → Q (oa >>= ob))

include hpure hbind in
/-- A `pure`/`bind`-closed predicate holds of a root recomputation as soon as it holds of the node
hash at every ancestor of the opened leaf.  The recomputation issues exactly one node hash per
ancestor, but this lemma states only the sufficiency direction;
`isTotalQueryBound_getPutativeRootAddressedM` bounds the queries those hashes cost. -/
theorem getPutativeRootAddressedM_pred_of_ancestors {s : Skeleton}
    (nodeHash : SkeletonInternalIndex s → Y → Y → m Y)
    (idx : SkeletonLeafIndex s) (node : Y) (proof : List.Vector Y idx.depth)
    (hnode : ∀ a, a.IsAncestorOf idx → ∀ l r, Q (nodeHash a l r)) :
    Q (getPutativeRootAddressedM nodeHash idx node proof) := by
  induction idx generalizing node with
  | ofLeaf => exact hpure node
  | ofLeft idx ih =>
      simp only [getPutativeRootAddressedM]
      exact hbind _ _
        (ih (nodeHash := fun a => nodeHash (.ofLeft a)) node proof.tail
          (fun a ha => hnode (.ofLeft a) ha))
        (fun child => hnode .ofInternal (by simp) child proof.head)
  | ofRight idx ih =>
      simp only [getPutativeRootAddressedM]
      exact hbind _ _
        (ih (nodeHash := fun a => nodeHash (.ofRight a)) node proof.tail
          (fun a ha => hnode (.ofRight a) ha))
        (fun child => hnode .ofInternal (by simp) proof.head child)

end PathwisePredicate

end AddressedMerkleTree
