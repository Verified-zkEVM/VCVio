/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.MerkleTree.Extractor
public import VCVio.CryptoFoundations.MerkleTree.Hashing.Encoding
public import ToMathlib.Data.IndexedBinaryTree.Lemmas
public import ToMathlib.Data.IndexedBinaryTree.Perfect

/-!
# Prescribed hash checks along a Merkle path

A labelled opening supplies both the path label and its sibling at every step from the root.
Every expected hash answer is therefore determined before any query is made. The same typed
leaf indices govern reading the opening and forming its checks.
On a table in which an answer determines its input, two labelled paths to one leaf under one root
whose checks all hold are equal, with the same leaf input (`eq_of_pathLog_mem`).
-/

public section

namespace MerkleTreeHashing

open BinaryTree OracleSpec

universe u v
variable {X : Type u} {Y : Type v}

/-- Read path labels and siblings from a partial tree, failing if either is absent. -/
@[expose]
def readPath : {s : Skeleton} → (t : FullData (Option Y) s) →
    (i : SkeletonLeafIndex s) → Option (List.Vector (Y × Y) i.depth)
  | _, _, .ofLeaf => some List.Vector.nil
  | _, .internal _ l r, .ofLeft i => do
      let a ← l.getRootValue
      let b ← r.getRootValue
      let tail ← readPath l i
      pure (List.Vector.cons (a, b) tail)
  | _, .internal _ l r, .ofRight i => do
      let a ← r.getRootValue
      let b ← l.getRootValue
      let tail ← readPath r i
      pure (List.Vector.cons (a, b) tail)

/-- The query log of a labelled path: the prescribed node checks followed by the leaf check. -/
@[expose]
def pathLog (node : Y × Y → X) (leaf : X) : {s : Skeleton} →
    (i : SkeletonLeafIndex s) → Y → List.Vector (Y × Y) i.depth → QueryLog (X →ₒ Y)
  | _, .ofLeaf, root, _ => [⟨leaf, root⟩]
  | _, .ofLeft i, root, p =>
      ⟨node p.head, root⟩ :: pathLog node leaf i p.head.1 p.tail
  | _, .ofRight i, root, p =>
      ⟨node p.head.swap, root⟩ :: pathLog node leaf i p.head.1 p.tail

/-- A labelled path prescribes one check per edge and one check for the leaf. -/
theorem length_pathLog (node : Y × Y → X) (leaf : X) {s : Skeleton}
    (i : SkeletonLeafIndex s) (root : Y) (p : List.Vector (Y × Y) i.depth) :
    (pathLog node leaf i root p).length = i.depth + 1 := by
  fun_induction pathLog <;> simp_all [SkeletonLeafIndex.depth]

/-- The sibling projection of a successfully read labelled path is the usual Merkle proof. -/
theorem readPath_siblings {s : Skeleton} (t : FullData (Option Y) s)
    (i : SkeletonLeafIndex s) (p : List.Vector (Y × Y) i.depth)
    (h : readPath t i = some p) :
    (InductiveMerkleTree.generateProof t i).toList = p.toList.map (some ∘ Prod.snd) := by
  induction i with
  | ofLeaf =>
      cases t
      cases h
      rfl
  | ofLeft i ih | ofRight i ih =>
      cases t
      simp only [readPath, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, tail, ht, rfl⟩ := h
      simp [InductiveMerkleTree.generateProof, hb, ih _ tail ht]

/-- The query log of all prescribed checks of a partial tree, using a supplied root and optional
leaf inputs. -/
@[expose]
def treeLog (node : Y × Y → X) : {s : Skeleton} → FullData (Option Y) s →
    (SkeletonLeafIndex s → Option X) → Y → QueryLog (X →ₒ Y)
  | _, .leaf _, inputs, root => (inputs .ofLeaf).toList.map fun x => ⟨x, root⟩
  | _, .internal _ l r, inputs, root =>
      match l.getRootValue, r.getRootValue with
      | some a, some b => ⟨node (a, b), root⟩ ::
          (treeLog node l (fun i => inputs (.ofLeft i)) a ++
            treeLog node r (fun i => inputs (.ofRight i)) b)
      | _, _ => []

/-- The log of a tree has at most one entry per vertex. -/
theorem length_treeLog_le (node : Y × Y → X) {s : Skeleton} (t : FullData (Option Y) s)
    (inputs : SkeletonLeafIndex s → Option X) (root : Y) :
    (treeLog node t inputs root).length ≤ 2 * s.leafCount - 1 := by
  fun_induction treeLog with
  | case1 _ inputs => cases inputs .ofLeaf <;> simp
  | case2 l r =>
      have := l.leafCount_pos
      have := r.leafCount_pos
      grind [Skeleton.leafCount_internal]
  | case3 => simp

/-- Every check read along one path occurs in the log of that tree. -/
theorem pathLog_subset_treeLog (node : Y × Y → X) {s : Skeleton} (t : FullData (Option Y) s)
    (inputs : SkeletonLeafIndex s → Option X) (root : Y) (i : SkeletonLeafIndex s)
    (p : List.Vector (Y × Y) i.depth) (h : readPath t i = some p)
    {leaf : X} (hleaf : inputs i = some leaf) :
    ∀ q ∈ pathLog node leaf i root p, q ∈ treeLog node t inputs root := by
  induction i generalizing root with
  | ofLeaf =>
      cases t
      cases h
      simp [pathLog, treeLog, hleaf]
  | ofLeft i ih =>
      cases t
      simp only [readPath, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, tail, ht, rfl⟩ := h
      have := ih _ (fun j => inputs (.ofLeft j)) a tail ht hleaf
      simp only [pathLog, treeLog, ha, hb, List.Vector.head_cons, List.Vector.tail_cons]
      grind
  | ofRight i ih =>
      cases t
      simp only [readPath, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, tail, ht, rfl⟩ := h
      have := ih _ (fun j => inputs (.ofRight j)) a tail ht hleaf
      simp only [pathLog, treeLog, ha, hb, List.Vector.head_cons, List.Vector.tail_cons]
      grind

/-- **Labelled paths are unique on a table without collisions.** If `node` is injective and in the
partial table `D` an answer determines its input, then two labelled paths to the same leaf under
the same root, all of whose checks hold in `D`, are the same path with the same leaf input. -/
theorem eq_of_pathLog_mem {node : Y × Y → X} (hnode : Function.Injective node)
    {D : X → Option Y} (hD : ∀ ⦃x₀ x₁ : X⦄ ⦃y : Y⦄, D x₀ = some y → D x₁ = some y → x₀ = x₁)
    {s : Skeleton} (i : SkeletonLeafIndex s) {root : Y} {leaf₁ leaf₂ : X}
    {p₁ p₂ : List.Vector (Y × Y) i.depth}
    (h₁ : ∀ q ∈ pathLog node leaf₁ i root p₁, D q.1 = some q.2)
    (h₂ : ∀ q ∈ pathLog node leaf₂ i root p₂, D q.1 = some q.2) :
    leaf₁ = leaf₂ ∧ p₁ = p₂ := by
  induction i generalizing root with
  | ofLeaf =>
      exact ⟨hD (h₁ ⟨leaf₁, root⟩ (by simp [pathLog])) (h₂ ⟨leaf₂, root⟩ (by simp [pathLog])),
        Subsingleton.elim (α := List.Vector (Y × Y) 0) p₁ p₂⟩
  | ofLeft i ih =>
      have hhead : p₁.head = p₂.head :=
        hnode (hD (h₁ ⟨node p₁.head, root⟩ (by simp [pathLog]))
          (h₂ ⟨node p₂.head, root⟩ (by simp [pathLog])))
      obtain ⟨hleaf, htail⟩ := ih (root := p₁.head.1) (p₁ := p₁.tail) (p₂ := p₂.tail)
        (fun q hq ↦ h₁ q (by simp [pathLog, hq]))
        (fun q hq ↦ h₂ q (by simp [pathLog, ← hhead, hq]))
      refine ⟨hleaf, ?_⟩
      rw [← List.Vector.cons_head_tail p₁, ← List.Vector.cons_head_tail p₂, hhead, htail]
  | ofRight i ih =>
      have hhead : p₁.head = p₂.head := Prod.swap_injective
        (hnode (hD (h₁ ⟨node p₁.head.swap, root⟩ (by simp [pathLog]))
          (h₂ ⟨node p₂.head.swap, root⟩ (by simp [pathLog]))))
      obtain ⟨hleaf, htail⟩ := ih (root := p₁.head.1) (p₁ := p₁.tail) (p₂ := p₂.tail)
        (fun q hq ↦ h₁ q (by simp [pathLog, hq]))
        (fun q hq ↦ h₂ q (by simp [pathLog, ← hhead, hq]))
      refine ⟨hleaf, ?_⟩
      rw [← List.Vector.cons_head_tail p₁, ← List.Vector.cons_head_tail p₂, hhead, htail]

/-- In a consistent partial tree, a present child has a present sibling and parent, and their
labels satisfy the node relation. -/
@[expose]
def PartialTreeConsistent (G : X → Y → Prop) (node : Y × Y → X) :
    {s : Skeleton} → FullData (Option Y) s → Prop
  | _, .leaf _ => True
  | _, .internal root l r =>
      PartialTreeConsistent G node l ∧ PartialTreeConsistent G node r ∧
        (l.getRootValue ≠ none ∨ r.getRootValue ≠ none →
          ∃ u a b, root = some u ∧ l.getRootValue = some a ∧
            r.getRootValue = some b ∧ G (node (a, b)) u)

/-- A present leaf in a consistent tree yields a complete labelled path whose checks hold. -/
theorem PartialTreeConsistent.readPath {G : X → Y → Prop} {node : Y × Y → X}
    {s : Skeleton} {t : FullData (Option Y) s} (hc : PartialTreeConsistent G node t)
    (i : SkeletonLeafIndex s) {a : Y} (ha : t.get i.toNodeIndex = some a)
    {leaf : X} (hleaf : G leaf a) :
    ∃ root p, t.getRootValue = some root ∧ readPath t i = some p ∧
      ∀ q ∈ pathLog node leaf i root p, G q.1 q.2 := by
  induction i with
  | ofLeaf =>
      cases t
      exact ⟨a, .nil, ha, rfl, by simpa [pathLog] using hleaf⟩
  | ofLeft i ih =>
      cases t with
      | internal value l r =>
        obtain ⟨_, p, ha', hp, hchecks⟩ := ih hc.1 ha
        obtain ⟨root, a', b, hroot, haa, hb, hnode⟩ := hc.2.2 (.inl (by simp [ha']))
        obtain rfl := Option.some.inj (haa.symm.trans ha')
        exact ⟨root, (a', b) ::ᵥ p, hroot, by simp [MerkleTreeHashing.readPath, ha', hb, hp],
          by simpa [pathLog] using ⟨hnode, hchecks⟩⟩
  | ofRight i ih =>
      cases t with
      | internal value l r =>
        obtain ⟨_, p, ha', hp, hchecks⟩ := ih hc.2.1 ha
        obtain ⟨root, b, a', hroot, hb, haa, hnode⟩ := hc.2.2 (.inr (by simp [ha']))
        obtain rfl := Option.some.inj (haa.symm.trans ha')
        exact ⟨root, (a', b) ::ᵥ p, hroot, by simp [MerkleTreeHashing.readPath, ha', hb, hp],
          by simpa [pathLog] using ⟨hnode, hchecks⟩⟩

/-- A tree hashed with a fixed function satisfies all its node equations. -/
theorem partialTreeConsistent_populateUp (node : Y × Y → X) (H : X → Y)
    {s : Skeleton} (leaves : LeafData Y s) :
    PartialTreeConsistent (fun x y => H x = y) node
      ((populateUp leaves (fun a b => H (node (a, b)))).map some) := by
  induction leaves with
  | leaf a => trivial
  | internal l r ihl ihr =>
      exact ⟨ihl, ihr, fun _ =>
        ⟨_, _, _, rfl, FullData.map_getRootValue _ _, FullData.map_getRootValue _ _, rfl⟩⟩

/-- The entirely unknown tree satisfies every node relation. -/
theorem partialTreeConsistent_none (G : X → Y → Prop) (node : Y × Y → X) (s : Skeleton) :
    PartialTreeConsistent G node (populateDown s (fun _ : Option Y => (none, none)) none) := by
  induction s with
  | leaf => trivial
  | internal l r ihl ihr => exact ⟨ihl, ihr, by simp⟩

/-- A sound child resolver reconstructs a consistent partial tree on every table. -/
theorem partialTreeConsistent_treeWith (G : X → Y → Prop) (node : Y × Y → X)
    (resolve : Unit → Y → Option (Y × Y))
    (hsound : ∀ u c, resolve () u = some c → G (node c) u) (s : Skeleton) (root : Y) :
    PartialTreeConsistent G node (MerkleTreeExtractor.treeWith resolve s (fun _ => ()) root) := by
  induction s generalizing root with
  | leaf => trivial
  | internal l r ihl ihr =>
      simp only [MerkleTreeExtractor.treeWith]
      cases h : resolve () root with
      | none =>
          exact ⟨partialTreeConsistent_none G node l, partialTreeConsistent_none G node r, by simp⟩
      | some c =>
          exact ⟨ihl c.1, ihr c.2, fun _ => ⟨root, c.1, c.2, rfl,
            MerkleTreeExtractor.treeWith_getRootValue ..,
            MerkleTreeExtractor.treeWith_getRootValue .., hsound _ _ h⟩⟩

/-- When a resolver recovers every prescribed node pair, extraction recovers the exact labelled
path and its leaf label. -/
theorem readPath_treeWith_of_checks (node : Y × Y → X) (D : X → Option Y)
    (resolve : Unit → Y → Option (Y × Y))
    (hresolve : ∀ u c, D (node c) = some u → resolve () u = some c)
    {s : Skeleton} (i : SkeletonLeafIndex s) (root : Y)
    (p : List.Vector (Y × Y) i.depth) (leaf : X)
    (hchecks : ∀ q ∈ pathLog node leaf i root p, D q.1 = some q.2) :
    readPath (MerkleTreeExtractor.treeWith resolve s (fun _ => ()) root) i = some p ∧
      ∃ a, (MerkleTreeExtractor.treeWith resolve s (fun _ => ()) root).get i.toNodeIndex =
        some a ∧ D leaf = some a := by
  induction i generalizing root with
  | ofLeaf =>
      exact ⟨congrArg some p.eq_nil.symm, root, rfl, hchecks ⟨leaf, root⟩ (by simp [pathLog])⟩
  | ofLeft i ih | ofRight i ih =>
      obtain ⟨hhead, htail⟩ := List.forall_mem_cons.mp hchecks
      obtain ⟨hp, hleaf⟩ := ih p.head.1 p.tail htail
      simp only [MerkleTreeExtractor.treeWith, hresolve root _ hhead]
      exact ⟨by simp [readPath, hp], hleaf⟩

end MerkleTreeHashing
