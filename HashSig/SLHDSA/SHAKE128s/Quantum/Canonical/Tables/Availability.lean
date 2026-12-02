/-
Copyright (c) 2026 Tom Wambsgans, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Proof.CanonicalGraph.Correspondence
public import HashSig.SLHDSA.SHAKE128s.Proof.HonestProbes

/-!
# Availability of canonical graph cells

The open oracle treats Merkle nodes and FORS tree nodes as always available.
This also applies to compressed FORS roots, WOTS public keys, and WOTS chain endpoints.
Signing discloses selected FORS secrets. For a WOTS key in the hypertree, the signed node value
determines the position at which each chain becomes available.

A node is available when all its children are available. Any parent with an
unavailable child has exactly one child. The encoded input of that parent
identifies the protected cell and a proposed value.
-/

public section

namespace SLHDSA.SHAKE128s.CanonicalAvailability

open CanonicalGraph

/-- The graph cells that the open oracle treats as available at every signing history. -/
@[expose] def AlwaysAvailable : Node → Prop
  | .secretSeed => False
  | .structural (.wotsPrf _ _) => False
  | .structural (.wotsHash _ _ step) => step.val = w - 2
  | .structural (.forsPrf _ _) => False
  | .structural (.wotsPk _) => True
  | .structural (.tree _ _ _) => True
  | .structural (.forsTree _ _ _) => True
  | .structural (.forsRoots _) => True

/-- A Merkle node is a subtree node or a WOTS public key, never a protected cell. -/
theorem alwaysAvailable_merkleNode (tree : Tree) (height : Nat) (hheight : height ≤ subtreeHeight)
    (index : Fin (2 ^ (subtreeHeight - height))) :
    AlwaysAvailable (.structural (merkleNode tree height hheight index)) := by
  rw [merkleNode]
  split <;> exact True.intro

/-- A Merkle child is a subtree node or a WOTS public key, never a protected cell. -/
theorem alwaysAvailable_merkleChild (tree : Tree) (height : Fin subtreeHeight)
    (index : Fin (2 ^ (subtreeHeight - (height.val + 1)))) (side : Fin 2) :
    AlwaysAvailable (.structural (merkleChild tree height index side)) := by
  rw [merkleChild, merkleNode]
  split <;> exact True.intro

/-- **Every node has only unprotected children, or exactly one child.** -/
theorem children_alwaysAvailable_or_singleton (parent : StructuralNode) :
    (∀ child ∈ parent.children, AlwaysAvailable child) ∨
      ∃ child : Node, parent.children = [child] := by
  cases parent with
  | wotsPrf key chain => exact Or.inr ⟨.secretSeed, rfl⟩
  | wotsHash key chain step =>
    refine Or.inr ?_
    rw [StructuralNode.children]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | wotsPk key =>
    refine Or.inl fun child hchild => ?_
    rw [StructuralNode.children, List.mem_ofFn] at hchild
    obtain ⟨chain, rfl⟩ := hchild
    exact rfl
  | tree location height index =>
    refine Or.inl fun child hchild => ?_
    rw [StructuralNode.children] at hchild
    rcases List.mem_cons.mp hchild with rfl | hchild
    · exact alwaysAvailable_merkleChild location height index 0
    · rw [List.mem_singleton] at hchild
      subst hchild
      exact alwaysAvailable_merkleChild location height index 1
  | forsPrf key index => exact Or.inr ⟨.secretSeed, rfl⟩
  | forsTree key height index =>
    rw [StructuralNode.children]
    split
    · exact Or.inr ⟨_, rfl⟩
    · refine Or.inl fun child hchild => ?_
      rcases List.mem_cons.mp hchild with rfl | hchild
      · exact True.intro
      · rw [List.mem_singleton] at hchild
        subst hchild
        exact True.intro
  | forsRoots key =>
    refine Or.inl fun child hchild => ?_
    rw [StructuralNode.children, List.mem_ofFn] at hchild
    obtain ⟨tree, rfl⟩ := hchild
    exact True.intro

/-! ## Availability and closure -/

variable (revealed : WotsKey → Fin chains → Nat)
    (signed : ForsKey → Finset (Fin (forsTrees * 2 ^ forsHeight)))

/-- The cells the signatures issued so far make available. -/
@[expose] def Available : Node → Prop
  | .secretSeed => False
  | .structural (.wotsPrf key chain) => revealed key chain = 0
  | .structural (.wotsHash key chain step) => revealed key chain ≤ step.val + 1
  | .structural (.forsPrf key index) => index ∈ signed key
  | .structural (.wotsPk _) => True
  | .structural (.tree _ _ _) => True
  | .structural (.forsTree _ _ _) => True
  | .structural (.forsRoots _) => True

/-- A structural parent with at least one child that remains unavailable. -/
@[expose] def Sensitive (parent : StructuralNode) : Prop :=
  ∃ child ∈ parent.children, ¬ Available revealed signed child

/-- An `AlwaysAvailable` cell is available at every signing history if each release threshold
is at most `w - 1`. -/
theorem available_of_alwaysAvailable (hrevealed : ∀ key chain, revealed key chain ≤ w - 1)
    {child : Node} (halways : AlwaysAvailable child) : Available revealed signed child := by
  cases child with
  | secretSeed => exact halways.elim
  | structural parent =>
    cases parent with
    | wotsPrf key chain => exact halways.elim
    | wotsHash key chain step =>
      change revealed key chain ≤ step.val + 1
      rw [show step.val = w - 2 from halways]
      exact le_trans (hrevealed key chain) (by omega)
    | forsPrf key index => exact halways.elim
    | wotsPk key => exact True.intro
    | tree location height index => exact True.intro
    | forsTree key height index => exact True.intro
    | forsRoots key => exact True.intro

/-- **A node whose children are all available has an available cell.** -/
theorem available_of_children_available {parent : StructuralNode}
    (hchildren : ∀ child ∈ parent.children, Available revealed signed child) :
    Available revealed signed (.structural parent) := by
  cases parent with
  | wotsPrf key chain =>
    exact (hchildren .secretSeed
      (by rw [StructuralNode.children]; exact List.mem_singleton_self _) :
        Available revealed signed .secretSeed).elim
  | wotsHash key chain step =>
    change revealed key chain ≤ step.val + 1
    rw [StructuralNode.children] at hchildren
    split at hchildren
    · rename_i hzero
      have := hchildren _ (List.mem_singleton_self _)
      have hprf : revealed key chain = 0 := this
      omega
    · rename_i hzero
      have := hchildren _ (List.mem_singleton_self _)
      have hhash : revealed key chain ≤ step.val - 1 + 1 := this
      omega
  | wotsPk key => exact True.intro
  | tree location height index => exact True.intro
  | forsPrf key index =>
    exact (hchildren .secretSeed
      (by rw [StructuralNode.children]; exact List.mem_singleton_self _) :
        Available revealed signed .secretSeed).elim
  | forsTree key height index => exact True.intro
  | forsRoots key => exact True.intro

/-- Enlarging the signed FORS coordinates preserves availability. -/
theorem available_mono_signed
    (signed' : ForsKey → Finset (Fin (forsTrees * 2 ^ forsHeight)))
    (hsigned : ∀ key index, index ∈ signed key → index ∈ signed' key)
    (node : Node) (hnode : Available revealed signed node) :
    Available revealed signed' node := by
  cases node with
  | secretSeed => exact hnode.elim
  | structural parent =>
    cases parent with
    | wotsPrf key chain => exact hnode
    | wotsHash key chain step => exact hnode
    | forsPrf key index => exact hsigned key index hnode
    | wotsPk key => trivial
    | tree location height index => trivial
    | forsTree key height index => trivial
    | forsRoots key => trivial
/-- The chain position selected by a key's revealed digit is available. -/
theorem available_wotsPosition (revealed : WotsKey → Fin chains → Nat)
    (signed : ForsKey → Finset (Fin (forsTrees * 2 ^ forsHeight)))
    (key : WotsKey) (chain : Fin chains) (position : Fin w)
    (hposition : position.val = revealed key chain) :
    Available revealed signed
      (.structural (CanonicalGraph.wotsPosition key chain position)) := by
  rw [CanonicalGraph.wotsPosition]
  split
  · rename_i hzero
    change revealed key chain = 0
    omega
  · rename_i hzero
    change revealed key chain ≤ (position.val - 1) + 1
    omega
/-! ## Release thresholds read from graph cells -/

/-- **The node whose cell a hypertree key signs**, for a key the hypertree uses. -/
@[expose] def messageNode (key : WotsKey) : Option StructuralNode :=
  match key.tree.layer.val with
  | 0 => some (.forsRoots ⟨key.tree.tree, key.leaf⟩)
  | layer + 1 =>
    if hlayer : layer < layers then
      if htree : key.tree.tree.val * 2 ^ subtreeHeight + key.leaf.val <
          2 ^ (totalHeight - subtreeHeight) then
        some (HonestProbes.subtreeRootNode ⟨⟨layer, hlayer⟩, ⟨_, htree⟩⟩)
      else none
    else none

/-- **The digit each key reveals on a chain**, read off the table. -/
@[expose] def revealedOf (cells : Cells) (key : WotsKey) (chain : Fin chains) : Nat :=
  match messageNode key with
  | some node => (Checksum.encode (cells (.structural node)) chain).val
  | none => w - 1

/-- A revealed digit is at most `w - 1`. -/
theorem revealedOf_le (cells : Cells) (key : WotsKey) (chain : Fin chains) :
    revealedOf cells key chain ≤ w - 1 := by
  unfold revealedOf
  split
  · rename_i node _
    have := (Checksum.encode (cells (.structural node)) chain).isLt
    omega
  · exact le_refl _

/-- The signed cell is always available. -/
theorem alwaysAvailable_messageNode (key : WotsKey) (node : StructuralNode)
    (hnode : messageNode key = some node) : AlwaysAvailable (.structural node) := by
  unfold messageNode at hnode
  split at hnode
  · cases hnode
    exact True.intro
  · split_ifs at hnode
    cases hnode
    exact alwaysAvailable_merkleNode _ _ _ _

/-- **The digits read only always-available cells.** -/
theorem revealedOf_congr (left right : Cells)
    (hagree : ∀ node, AlwaysAvailable node → left node = right node) :
    revealedOf left = revealedOf right := by
  funext key chain
  unfold revealedOf
  split
  · rename_i node hnode
    rw [hagree _ (alwaysAvailable_messageNode key node hnode)]
  · rfl
/-! ## The signing ledger -/

/-- The global FORS leaf coordinate selected within one of the trees. -/
@[expose] def forsIndex (indices : Fors.Indices) (tree : Fin forsTrees) :
    Fin (forsTrees * 2 ^ forsHeight) :=
  ⟨tree.val * 2 ^ forsHeight + (indices tree).val, by
    have htree := tree.isLt
    have hleaf := (indices tree).isLt
    have hstep : tree.val * 2 ^ forsHeight + (indices tree).val <
        (tree.val + 1) * 2 ^ forsHeight := by
      rw [Nat.succ_mul]
      omega
    exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ htree)⟩

/-- The FORS secret coordinates selected by the served signing digests. -/
@[expose] noncomputable def disclosed (served : List HashOutput) (key : ForsKey) :
    Finset (Fin (forsTrees * 2 ^ forsHeight)) := by
  classical
  exact Finset.univ.filter fun index => ∃ digest ∈ served,
    HonestProbes.forsKeyOf digest = key ∧
      ∃ tree : Fin forsTrees, forsIndex (MessageDigest.forsIndices digest) tree = index

/-- The cells available after the served digests, at the table's own WOTS release thresholds. -/
@[expose] noncomputable def available (cells : Cells) (served : List HashOutput) : Node → Prop :=
  Available (revealedOf cells) (disclosed served)

/-- Each served digest releases every FORS secret it selects. -/
theorem forsIndex_mem_disclosed {served : List HashOutput} {digest : HashOutput}
    (hdigest : digest ∈ served) (tree : Fin forsTrees) :
    forsIndex (MessageDigest.forsIndices digest) tree ∈
      disclosed served (HonestProbes.forsKeyOf digest) := by
  classical
  simp only [disclosed, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨digest, hdigest, rfl, tree, rfl⟩

/-- Availability can only grow when the signing ledger grows. -/
theorem available_mono (cells : Cells) {served served' : List HashOutput}
    (hsub : ∀ digest ∈ served, digest ∈ served') (node : Node)
    (havailable : available cells served node) : available cells served' node := by
  refine available_mono_signed (revealedOf cells) (disclosed served) (disclosed served')
    (fun key index hindex => ?_) node havailable
  classical
  simp only [disclosed, Finset.mem_filter, Finset.mem_univ, true_and] at hindex ⊢
  obtain ⟨digest, hdigest, hrest⟩ := hindex
  exact ⟨digest, hsub digest hdigest, hrest⟩

/-- Public cells are available at every signing ledger. -/
theorem available_of_alwaysAvailable_cells (cells : Cells) (served : List HashOutput)
    {node : Node} (hnode : AlwaysAvailable node) : available cells served node :=
  available_of_alwaysAvailable _ _ (revealedOf_le cells) hnode

/-- The cells available at a ledger are closed under graph dependencies. -/
theorem available_closed (cells : Cells) (served : List HashOutput) (parent : StructuralNode)
    (hchildren : ∀ child ∈ parent.children, available cells served child) :
    available cells served (.structural parent) :=
  available_of_children_available _ _ hchildren

/-- An unavailable coordinate cannot be a public graph cell. -/
theorem not_alwaysAvailable_of_unavailable (cells : Cells) (served : List HashOutput)
    (index : Node) (hindex : ¬ available cells served index) : ¬ AlwaysAvailable index :=
  fun halways => hindex (available_of_alwaysAvailable_cells cells served halways)

/-- Availability depends on the table only through public graph cells. -/
theorem available_congr (left right : Cells)
    (hagree : ∀ node, AlwaysAvailable node → left node = right node) :
    available left = available right := by
  funext served node
  unfold available
  rw [revealedOf_congr left right hagree]

/-- Agreement away from one nonpublic coordinate implies agreement on all public cells. -/
theorem agree_alwaysAvailable (index : Node) (hindex : ¬ AlwaysAvailable index)
    (left right : Cells) (hagree : ∀ other, other ≠ index → left other = right other) :
    ∀ node, AlwaysAvailable node → left node = right node :=
  fun node hnode => hagree node fun heq => hindex (heq ▸ hnode)

/-- The public-key root is a public graph cell. -/
theorem topRoot_alwaysAvailable : AlwaysAvailable (.structural topRoot) := True.intro

/-! ## Inputs with one child -/

/-- A structural node together with the single child a sensitive node has. -/
structure SensitiveNode where
  /-- The node itself. -/
  parent : StructuralNode
  /-- Its only child. -/
  child : Node
  /-- Having only that child. -/
  children_eq : parent.children = [child]

/-- Two sensitive nodes with the same structural node are equal: the child is determined by the
node's children list. -/
theorem SensitiveNode.ext {left right : SensitiveNode} (hparent : left.parent = right.parent) :
    left = right := by
  obtain ⟨leftParent, leftChild, leftEq⟩ := left
  obtain ⟨rightParent, rightChild, rightEq⟩ := right
  cases hparent
  cases List.head_eq_of_cons_eq (leftEq.symm.trans rightEq)
  rfl

/-- The WOTS chain step with its incoming chain value as its only child. -/
@[expose] def wotsHashNode (key : WotsKey) (chain : Fin chains) (step : Fin (w - 1)) :
    SensitiveNode :=
  ⟨.wotsHash key chain step,
    .structural (wotsPosition key chain ⟨step.val, by have := step.isLt; omega⟩),
    by by_cases hzero : step.val = 0 <;>
      simp [StructuralNode.children, wotsPosition, hzero]⟩

/-- The FORS leaf with its secret value as its only child. -/
@[expose] def forsLeafNode (key : ForsKey) (index : Fin (forsTrees * 2 ^ forsHeight)) :
    SensitiveNode :=
  ⟨.forsTree key ⟨0, by omega⟩ ⟨index.val, by simp [index.isLt]⟩,
    .structural (.forsPrf key index), by
      rw [StructuralNode.children, dite_eq_left rfl]⟩

/-- A WOTS step below the digit released by signing reads an unavailable chain value. -/
theorem not_available_wotsHashNode (cells : Cells) (served : List HashOutput)
    (key : WotsKey) (chain : Fin chains) (step : Fin (w - 1))
    (hbelow : step.val < revealedOf cells key chain) :
    ¬ available cells served (wotsHashNode key chain step).child := by
  change ¬ Available (revealedOf cells) (disclosed served)
    (.structural (wotsPosition key chain ⟨step.val, by have := step.isLt; omega⟩))
  unfold wotsPosition
  split
  · rename_i hzero
    change step.val = 0 at hzero
    change ¬ revealedOf cells key chain = 0
    omega
  · rename_i hzero
    change step.val ≠ 0 at hzero
    change ¬ revealedOf cells key chain ≤ (step.val - 1) + 1
    omega

variable (publicSeed : Digest)

/-- The canonical input of a sensitive node, as a function of the one cell at stake. -/
@[expose] def inputOf (node : SensitiveNode) (cell : Digest) : Bytes :=
  Hashing.tweakableInput publicSeed node.parent.address (bytesBE n cell)

/-- It is the node's canonical input, with the staked cell taking that value. -/
theorem inputOf_eq_canonicalInput (node : SensitiveNode) (cells : Cells) :
    inputOf publicSeed node (cells node.child) =
      canonicalInput publicSeed cells node.parent := by
  simp [inputOf, canonicalInput, node.children_eq, childBytes]

/-- **A candidate input determines both the node and the cell**: the address is in the clear
and so is the payload. -/
theorem inputOf_inj {left right : SensitiveNode} {leftDigest rightDigest : Digest}
    (hinput : inputOf publicSeed left leftDigest = inputOf publicSeed right rightDigest) :
    left = right ∧ leftDigest = rightDigest := by
  obtain ⟨-, haddress, hpayload⟩ := Hashing.tweakableInput_injective hinput
  exact ⟨SensitiveNode.ext (StructuralNode.address_injective haddress),
    bytesBE_injective n hpayload⟩

open scoped Classical in
/-- The node a candidate input's address names, if any. -/
@[expose] noncomputable def locate (input : Bytes) : Option SensitiveNode :=
  if hsome : ∃ node : SensitiveNode, ∃ cell : Digest, inputOf publicSeed node cell = input
    then some hsome.choose else none

/-- `locate` reads a canonical input's node back. -/
theorem locate_inputOf (node : SensitiveNode) (cell : Digest) :
    locate publicSeed (inputOf publicSeed node cell) = some node := by
  classical
  have hsome : ∃ other : SensitiveNode, ∃ value : Digest,
      inputOf publicSeed other value = inputOf publicSeed node cell := ⟨node, cell, rfl⟩
  rw [locate, dite_eq_left hsome]
  obtain ⟨value, hvalue⟩ := hsome.choose_spec
  exact congrArg some (inputOf_inj publicSeed hvalue).1
/-- Any node with an unavailable child has a singleton input carrying that exact child. -/
theorem exists_sensitiveNode_of_unavailable_child (cells : Cells) (served : List HashOutput)
    (parent : StructuralNode) (child : Node) (hchild : child ∈ parent.children)
    (hunavailable : ¬ available cells served child) :
    ∃ node : SensitiveNode, node.parent = parent ∧ node.child = child := by
  rcases children_alwaysAvailable_or_singleton parent with hpublic | ⟨single, hsingle⟩
  · exact (hunavailable
      (available_of_alwaysAvailable_cells cells served (hpublic child hchild))).elim
  · have heq : child = single := by simpa only [hsingle, List.mem_singleton] using hchild
    subst child
    exact ⟨⟨parent, single, hsingle⟩, rfl, rfl⟩

end SLHDSA.SHAKE128s.CanonicalAvailability
