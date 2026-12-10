/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
-/

module
public import HashSig.SLHDSA.SHAKE128s.Proof.CanonicalTarget
public import HashSig.SLHDSA.SHAKE128s.Proof.Extraction.BinaryPath
public import HashSig.SLHDSA.SHAKE128s.Proof.StructuralTerm
public import HashSig.SLHDSA.SHAKE128s.Proof.CanonicalGraph.Evaluation
public import HashSig.SLHDSA.SHAKE128s.Proof.CacheReplay
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Availability

/-!
# Canonical-graph witnesses for structural collisions

An observed parent query witnesses a structural collision when its child
encoding differs from the honest one and the answer truncates to the honest
parent. The input bridges cover pairs, single children, and arrays. Merkle
and FORS authentication paths use the same pair bridge.

Each bridge also records that the parent is available before any signing
(`AvailableDeviatingCollision`), which places the collision on a target of the open
reference at every ledger.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CollisionToDeviating

open CanonicalGraph Extraction

/-- A deviating collision (`StructuralTerm.DeviatingCollision`) whose parent is available at the
empty signing ledger, and hence at every ledger. -/
@[expose] def AvailableDeviatingCollision {α : Type} (publicSeed : Digest) (cells : Cells) :
    α × QueryCache HashSpec → Prop := fun result =>
  ∃ (candidates : Cells) (parent : StructuralNode) (output : HashOutput),
    CanonicalAvailability.available cells [] (.structural parent) ∧
    (∃ child ∈ parent.children, candidates child ≠ cells child) ∧
    result.2 (canonicalInput publicSeed candidates parent) = some output ∧
    Hashing.truncate output = cells (.structural parent)

/-- Forgetting the parent's availability leaves a deviating collision. -/
theorem AvailableDeviatingCollision.deviatingCollision {α : Type} {publicSeed : Digest}
    {cells : Cells} {result : α × QueryCache HashSpec}
    (h : AvailableDeviatingCollision publicSeed cells result) :
    StructuralTerm.DeviatingCollision publicSeed cells result :=
  let ⟨candidates, parent, output, _, rest⟩ := h
  ⟨candidates, parent, output, rest⟩

/-- A publicly available parent, such as a Merkle, FORS or WOTS public-key node, is available at
the empty ledger. -/
theorem available_nil_of_alwaysAvailable (cells : Cells) {parent : StructuralNode}
    (h : CanonicalAvailability.AlwaysAvailable (.structural parent)) :
    CanonicalAvailability.available cells [] (.structural parent) :=
  CanonicalAvailability.available_of_alwaysAvailable_cells cells [] h

/-- The canonical graph's child encoding of a two-child node is the binary-path pair
encoding. -/
theorem childBytes_pair (cells : Cells) (left right : Node) :
    childBytes cells [left, right] =
      Extraction.BinaryPath.pairBytes (cells left, cells right) := by
  simp [childBytes, Extraction.BinaryPath.pairBytes]

/-- The two children of a tree node, as a pair, determine candidate cells agreeing with the
supplied pair. Deviation of the pair is deviation of the cells at a child. -/
theorem exists_deviating_child (cells : Cells) (left right : Node)
    (actualLeft actualRight : Digest)
    (hne : (actualLeft, actualRight) ≠ (cells left, cells right))
    (hdistinct : left ≠ right) :
    ∃ candidates : Cells,
      candidates left = actualLeft ∧ candidates right = actualRight ∧
        ∃ child ∈ [left, right], candidates child ≠ cells child := by
  classical
  refine ⟨fun node => if node = left then actualLeft else
    if node = right then actualRight else cells node, ?_, ?_, ?_⟩
  · simp
  · simp [hdistinct.symm]
  · by_cases hleft : actualLeft = cells left
    · refine ⟨right, by simp, ?_⟩
      have hright : actualRight ≠ cells right := by
        intro hright
        exact hne (by rw [hleft, hright])
      simpa [hdistinct.symm] using hright
    · exact ⟨left, by simp, by simpa using hleft⟩

/-- **A collision at a two-child node is a charged structural event.** -/
theorem availableDeviatingCollision_of_pair {α : Type} (publicSeed : Digest) (cells : Cells)
    (parent : StructuralNode) (left right : Node) (actualLeft actualRight : Digest)
    (hchildren : parent.children = [left, right])
    (hdistinct : left ≠ right)
    (hne : (actualLeft, actualRight) ≠ (cells left, cells right))
    (result : α × QueryCache HashSpec) (output : HashOutput)
    (hentry : result.2 (Hashing.tweakableInput publicSeed parent.address
        (BinaryPath.pairBytes (actualLeft, actualRight))) = some output)
    (hvalue : Hashing.truncate output = cells (.structural parent))
    (havailable : CanonicalAvailability.available cells [] (.structural parent)) :
    AvailableDeviatingCollision publicSeed cells result := by
  obtain ⟨candidates, hleft, hright, hdeviates⟩ :=
    exists_deviating_child cells left right actualLeft actualRight
      hne hdistinct
  refine ⟨candidates, parent, output, havailable, ?_, ?_, hvalue⟩
  · obtain ⟨child, hmember, hdiffers⟩ := hdeviates
    exact ⟨child, by rw [hchildren]; exact hmember, hdiffers⟩
  · rw [canonicalInput, hchildren, childBytes_pair, hleft, hright]
    exact hentry

/-- A path collision at a cached query identifies a deviating canonical-graph input. -/
theorem availableDeviatingCollision_of_pathCollision {α : Type} (publicSeed : Digest)
    (cells : Cells)
    (cache : QueryCache HashSpec) (addressOf : Nat → Nat → Address) (nodes : Nat → Nat → Digest)
    (index height : Nat) (leaf : Digest) (siblings : Nat → Digest)
    (parent : StructuralNode) (left right : Node)
    -- the combination rule the extraction uses, answered from this cache
    (combine : Nat → Nat → Digest → Digest → Digest)
    (hcombine : ∀ h i l r, combine h i l r =
      @Hashing.tweakable Id _ (CacheReplay.replayQuery cache) publicSeed
        (addressOf h i) (BinaryPath.pairBytes (l, r)))
    (hnodes : ∀ h i, nodes (h + 1) i =
      combine (h + 1) i (nodes h (2 * i)) (nodes h (2 * i + 1)))
    -- how this path position sits in the canonical graph
    (haddress : parent.address =
      addressOf (height + 1) (index / 2 ^ (height + 1)))
    (hchildren : parent.children = [left, right])
    (hdistinct : left ≠ right)
    (hparentCell : cells (.structural parent) = nodes (height + 1) (index / 2 ^ (height + 1)))
    (hleftCell : cells left = (BinaryPath.canonicalPair nodes index height).1)
    (hrightCell : cells right = (BinaryPath.canonicalPair nodes index height).2)
    -- the collision, and the cache entry its own query left behind
    (hcollision : BinaryPath.Collision nodes combine index leaf siblings height)
    (result : α × QueryCache HashSpec) (output : HashOutput)
    (hcache : result.2 = cache)
    (hentry : cache (Hashing.tweakableInput publicSeed parent.address
        (BinaryPath.pairBytes
          (BinaryPath.ordered index height
            (BinaryPath.value combine index leaf siblings height) (siblings height)))) =
      some output)
    (havailable : CanonicalAvailability.available cells [] (.structural parent)) :
    AvailableDeviatingCollision publicSeed cells result := by
  obtain ⟨hdiffers, hjoins⟩ := hcollision
  set actual := BinaryPath.ordered index height
    (BinaryPath.value combine index leaf siblings height) (siblings height) with hactualDef
  -- The canonical pair recombines to the honest node, so the shared value is that node.
  have hcanonical := BinaryPath.canonical_step nodes combine hnodes index height
  -- The shared value is also the truncation of the cached answer at the actual pair.
  have hactual : combine (height + 1) (index / 2 ^ (height + 1)) actual.1 actual.2 =
      Hashing.truncate output := by
    rw [hcombine, ← haddress]
    exact CacheReplay.tweakable_replayQuery cache publicSeed _ _ output hentry
  refine availableDeviatingCollision_of_pair publicSeed cells parent left right actual.1 actual.2
    hchildren hdistinct ?_ result output ?_ ?_ havailable
  · -- The actual pair differs from the honest one.
    rw [hleftCell, hrightCell]
    exact fun hsame =>
      hdiffers (Prod.ext (congrArg Prod.fst hsame) (congrArg Prod.snd hsame))
  · rw [hcache]
    exact hentry
  · -- and its answer truncates to the parent's honest cell.
    rw [hparentCell, ← hcanonical, ← hjoins]
    exact hactual.symm

/-! ## The single-child case: FORS leaves

`Extraction.Fors.LeafCollision` has the same content as a Merkle-layer collision but at a node
with one child: the forged secret differs from the honest one, yet hashing it under the leaf's
address gives the same value. The join is the same, and simpler — one child means the
deviating assignment is just the honest cells with that child overwritten. -/

/-- The canonical graph's child encoding of a one-child node is the child's cell bytes. -/
theorem childBytes_single (cells : Cells) (child : Node) :
    childBytes cells [child] = bytesBE n (cells child) := by
  simp [childBytes]

/-- **A single-child collision is a charged structural event.** -/
theorem availableDeviatingCollision_of_single_child {α : Type} (publicSeed : Digest) (cells : Cells)
    (parent : StructuralNode) (child : Node) (actual : Digest)
    (hchildren : parent.children = [child])
    (hne : actual ≠ cells child)
    (result : α × QueryCache HashSpec) (output : HashOutput)
    (hentry : result.2 (Hashing.tweakableInput publicSeed parent.address
        (bytesBE n actual)) = some output)
    (hcollision : Hashing.truncate output = cells (.structural parent))
    (havailable : CanonicalAvailability.available cells [] (.structural parent)) :
    AvailableDeviatingCollision publicSeed cells result := by
  classical
  refine ⟨Function.update cells child actual, parent, output, havailable, ⟨child, ?_, ?_⟩, ?_,
    hcollision⟩
  · rw [hchildren]; exact List.mem_singleton_self child
  · rw [Function.update_self]; exact hne
  · rw [canonicalInput, hchildren, childBytes_single, Function.update_self]
    exact hentry

/-! ## The array case: FORS root compression

`Extraction.Fors.CompressionCollision` sits at the node that compresses the fourteen FORS tree
roots, whose children are given by `List.ofFn` and whose payload is `digestArrayBytes` rather
than a flattened pair. The content is the same as the other two joins; only the byte-level
step differs, and `CanonicalGraph.Evaluation`'s `childBytes_ofFn` already supplies it. -/

/-- **An array-node collision is a charged structural event.** -/
theorem availableDeviatingCollision_of_array {α : Type} {size : Nat} (publicSeed : Digest)
    (cells : Cells) (parent : StructuralNode) (children : Fin size → Node)
    (actual : Fin size → Digest)
    (hchildren : parent.children = List.ofFn children)
    (hinj : Function.Injective children)
    (hne : ∃ index, actual index ≠ cells (children index))
    (result : α × QueryCache HashSpec) (output : HashOutput)
    (hentry : result.2 (Hashing.tweakableInput publicSeed parent.address
        (digestArrayBytes actual)) = some output)
    (hcollision : Hashing.truncate output = cells (.structural parent))
    (havailable : CanonicalAvailability.available cells [] (.structural parent)) :
    AvailableDeviatingCollision publicSeed cells result := by
  classical
  set candidates : Cells := fun node =>
    if h : ∃ index, children index = node then actual h.choose else cells node with hcand
  have hvalue : ∀ index, candidates (children index) = actual index := by
    intro index
    have hexists : ∃ probe, children probe = children index := ⟨index, rfl⟩
    simp only [hcand, dite_eq_left hexists]
    rw [hinj hexists.choose_spec]
  refine ⟨candidates, parent, output, havailable, ?_, ?_, hcollision⟩
  · obtain ⟨index, hindex⟩ := hne
    exact ⟨children index, by rw [hchildren]; exact List.mem_ofFn.mpr ⟨index, rfl⟩,
      by rw [hvalue index]; exact hindex⟩
  · rw [canonicalInput, hchildren, childBytes_ofFn,
      show (fun index => candidates (children index)) = actual from funext hvalue]
    exact hentry

end SLHDSA.SHAKE128s.CollisionToDeviating
