/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.Paths.ForsCharge
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.Paths.ForsLeafCharge
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.Paths.MerkleCharge
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.Paths.PathEntry
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Replay.ForsSignatureWitness

/-!
# Structural queries from FORS collisions

`Extraction.Fors.Collision` locates a collision at the root compression, a
step of the authentication path, or the selected leaf. When the verifier cache
contains that input, the collision gives a deviating structural query. This
query uses a different input and its truncated answer matches the honest
node value.
`availableDeviatingCollision_of_forsCollision` combines the three cases.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.ForsDispatch

open CanonicalGraph Extraction

/-- The child cell for branch `side` is the honest FORS node one level down at
index `2 * index.val + side.val`. -/
theorem value_forsChild (cache : QueryCache HashSpec) (secretSeed publicSeed : Digest)
    (key : ForsKey) (height : Fin (forsHeight + 1)) (hpos : 0 < height.val)
    (index : Fin (forsTrees * 2 ^ (forsHeight - height.val))) (side : Fin 2) :
    value (CacheReplay.replayQuery cache) secretSeed publicSeed
        (.structural (forsChild key height hpos index side)) =
      @SLHDSA.SHAKE128s.Fors.node Id _ (CacheReplay.replayQuery cache) secretSeed publicSeed
        key.address (height.val - 1) (2 * index.val + side.val) := rfl

/-- A collision on a FORS path gives a deviating structural query. The path
must use the canonical hash and node recurrence. The cache must record the
encoded input at the colliding step. -/
theorem availableDeviatingCollision_of_pathCollision_canonical {α : Type}
    (secretSeed publicSeed : Digest) (cache : QueryCache HashSpec) (key : ForsKey)
    (index : Nat) (pathHeight : Fin forsHeight)
    (hbound : index / 2 ^ (pathHeight.val + 1) <
      forsTrees * 2 ^ (forsHeight - (pathHeight.val + 1)))
    (leaf : Digest) (siblings : Nat → Digest)
    (combine : Nat → Nat → Digest → Digest → Digest)
    (hcombine : ∀ h i l r, combine h i l r =
      @Hashing.tweakable Id _ (CacheReplay.replayQuery cache) publicSeed
        (SLHDSA.SHAKE128s.Fors.nodeAddress key.address h i) (BinaryPath.pairBytes (l, r)))
    (hnodes : ∀ h i,
      @SLHDSA.SHAKE128s.Fors.node Id _ (CacheReplay.replayQuery cache) secretSeed publicSeed
          key.address (h + 1) i =
        combine (h + 1) i
          (@SLHDSA.SHAKE128s.Fors.node Id _ (CacheReplay.replayQuery cache) secretSeed publicSeed
            key.address h (2 * i))
          (@SLHDSA.SHAKE128s.Fors.node Id _ (CacheReplay.replayQuery cache) secretSeed publicSeed
            key.address h (2 * i + 1)))
    (hcollision : BinaryPath.Collision
      (@SLHDSA.SHAKE128s.Fors.node Id _ (CacheReplay.replayQuery cache) secretSeed publicSeed
        key.address)
      combine index leaf siblings pathHeight.val)
    (result : α × QueryCache HashSpec) (output : HashOutput)
    (hcache : result.2 = cache)
    (hentry : cache (Hashing.tweakableInput publicSeed
        (StructuralNode.forsTree key ⟨pathHeight.val + 1, Nat.succ_lt_succ pathHeight.isLt⟩
          ⟨index / 2 ^ (pathHeight.val + 1), hbound⟩).address
        (BinaryPath.pairBytes
          (BinaryPath.ordered index pathHeight.val
            (BinaryPath.value combine index leaf siblings pathHeight.val)
            (siblings pathHeight.val)))) = some output) :
    CollisionToDeviating.AvailableDeviatingCollision publicSeed
      (value (CacheReplay.replayQuery cache) secretSeed publicSeed) result := by
  have hlt : pathHeight.val + 1 < forsHeight + 1 := Nat.succ_lt_succ pathHeight.isLt
  have hpos : 0 < (⟨pathHeight.val + 1, hlt⟩ : Fin (forsHeight + 1)).val := Nat.succ_pos _
  refine CollisionToDeviating.availableDeviatingCollision_of_pathCollision publicSeed
    (value (CacheReplay.replayQuery cache) secretSeed publicSeed) cache
    (SLHDSA.SHAKE128s.Fors.nodeAddress key.address)
    (@SLHDSA.SHAKE128s.Fors.node Id _ (CacheReplay.replayQuery cache) secretSeed publicSeed
      key.address)
    index pathHeight.val leaf siblings
    (.forsTree key ⟨pathHeight.val + 1, hlt⟩ ⟨index / 2 ^ (pathHeight.val + 1), hbound⟩)
    (.structural (forsChild key ⟨pathHeight.val + 1, hlt⟩ hpos
      ⟨index / 2 ^ (pathHeight.val + 1), hbound⟩ 0))
    (.structural (forsChild key ⟨pathHeight.val + 1, hlt⟩ hpos
      ⟨index / 2 ^ (pathHeight.val + 1), hbound⟩ 1))
    combine hcombine hnodes rfl ?_ ?_ rfl ?_ ?_ hcollision result output hcache hentry
    (CollisionToDeviating.available_nil_of_alwaysAvailable _ True.intro)
  · -- The two children are the node's children list.
    rfl
  · -- Distinct sides name distinct nodes.
    intro hsame
    have hval := congrArg (fun node : Node => match node with
      | .structural (.forsTree _ _ idx) => idx.val
      | _ => 0) hsame
    simp [forsChild] at hval
  · -- The left child's honest cell is the canonical pair's first component.
    rw [value_forsChild, MerkleCharge.canonicalPair_fst]
    simp
  · -- and the right child's is the second.
    rw [value_forsChild, MerkleCharge.canonicalPair_snd]
    simp

/-! ## Authentication path collisions

`Extraction.Fors.root_eq_canonical_or_collision` expresses a path step as the
tweakable hash at `Fors.nodeAddress`. The path starts with the hash of the secret
in the signature and compares against the honest FORS nodes. Both recurrence
conditions in `availableDeviatingCollision_of_pathCollision_canonical` then hold by definition. -/

/-- A collision on the FORS authentication path gives a deviating structural query
when the verifier cache records the encoded input for that step. -/
theorem availableDeviatingCollision_of_pathBranch {α : Type} (secretSeed publicSeed : Digest)
    (cache : QueryCache HashSpec) (key : ForsKey) (index : Nat) (leaf : Digest)
    (siblings : Nat → Digest) (pathHeight : Fin forsHeight)
    (hbound : index / 2 ^ (pathHeight.val + 1) <
      forsTrees * 2 ^ (forsHeight - (pathHeight.val + 1)))
    (hcollision : BinaryPath.Collision
      (@SLHDSA.SHAKE128s.Fors.node Id _ (CacheReplay.replayQuery cache) secretSeed publicSeed
        key.address)
      (fun height nodeIndex left right =>
        @Hashing.tweakable Id _ (CacheReplay.replayQuery cache) publicSeed
          (SLHDSA.SHAKE128s.Fors.nodeAddress key.address height nodeIndex)
          (BinaryPath.pairBytes (left, right)))
      index leaf siblings pathHeight.val)
    (result : α × QueryCache HashSpec) (output : HashOutput)
    (hcache : result.2 = cache)
    (hentry : cache (Hashing.tweakableInput publicSeed
        (StructuralNode.forsTree key ⟨pathHeight.val + 1, Nat.succ_lt_succ pathHeight.isLt⟩
          ⟨index / 2 ^ (pathHeight.val + 1), hbound⟩).address
        (BinaryPath.pairBytes
          (BinaryPath.ordered index pathHeight.val
            (BinaryPath.value
              (fun height nodeIndex left right =>
                @Hashing.tweakable Id _ (CacheReplay.replayQuery cache) publicSeed
                  (SLHDSA.SHAKE128s.Fors.nodeAddress key.address height nodeIndex)
                  (BinaryPath.pairBytes (left, right)))
              index leaf siblings pathHeight.val)
            (siblings pathHeight.val)))) = some output) :
    CollisionToDeviating.AvailableDeviatingCollision publicSeed
      (value (CacheReplay.replayQuery cache) secretSeed publicSeed) result := by
  refine availableDeviatingCollision_of_pathCollision_canonical secretSeed publicSeed cache key
    index pathHeight hbound leaf siblings _ ?_ ?_ hcollision result output hcache hentry
  · intro h i l r
    rfl
  · intro h i
    rfl

/-! ## Bounds on FORS node indices

Dividing a global leaf index by `2 ^ level` gives the index of its ancestor at
that level. `Correctness.offset_div_pow` separates the tree offset from the index
within the tree. The leaf's bound within its tree then gives the `Fin` bound
for the ancestor in the canonical graph. -/

/-- Dividing the global leaf index by `2 ^ level` gives a valid FORS node index
at that level. -/
theorem leafIndex_div_lt (indices : SLHDSA.SHAKE128s.Fors.Indices) (i : Fin forsTrees)
    (level : Nat) (hlevel : level ≤ forsHeight) :
    Extraction.Fors.leafIndex indices i / 2 ^ level < forsTrees * 2 ^ (forsHeight - level) := by
  rw [Extraction.Fors.leafIndex, Correctness.offset_div_pow _ _ _ _ hlevel]
  have hpow : (2 : Nat) ^ level * 2 ^ (forsHeight - level) = 2 ^ forsHeight := by
    rw [← pow_add]
    congr 1
    omega
  have hlt : (indices i).val < 2 ^ level * 2 ^ (forsHeight - level) := by
    rw [hpow]
    exact (indices i).isLt
  have hleaf : (indices i).val / 2 ^ level < 2 ^ (forsHeight - level) :=
    Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hlt)
  have hstep : i.val * 2 ^ (forsHeight - level) + (indices i).val / 2 ^ level <
      i.val * 2 ^ (forsHeight - level) + 2 ^ (forsHeight - level) :=
    Nat.add_lt_add_left hleaf _
  have hfit : i.val * 2 ^ (forsHeight - level) + 2 ^ (forsHeight - level) ≤
      forsTrees * 2 ^ (forsHeight - level) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul i.isLt (Nat.le_refl _)
  exact Nat.lt_of_lt_of_le hstep hfit

/-! ## The three collision cases

`CacheReplay.queriesUnder_compression` locates the query that hashes the recovered
FORS roots. `CacheReplay.queriesUnder_tweakable_self` locates the query that hashes
the supplied leaf secret. `PathEntry.queriesUnder_pathInput` locates a query in the
authentication path fold and gives its input in terms of `pathInput` and `pathCombine`. -/

/-- A FORS collision gives a deviating structural query when the verifier cache
records the root compression, every path step, and the supplied leaf queries. -/
theorem availableDeviatingCollision_of_forsCollision {α : Type}
    (secretSeed publicSeed : Digest) (cache : QueryCache HashSpec) (key : ForsKey)
    (indices : SLHDSA.SHAKE128s.Fors.Indices) (signature : ForsSignature)
    (hcollision : Extraction.Fors.Collision (CacheReplay.replayQuery cache) secretSeed publicSeed
      key.address indices signature)
    (result : α × QueryCache HashSpec) (hcache : result.2 = cache)
    -- the root compression's own query
    (hcompressionEntry : cache (Hashing.tweakableInput publicSeed
      (StructuralNode.forsRoots key).address
      (digestArrayBytes (Extraction.Fors.recoveredRoot (CacheReplay.replayQuery cache)
        signature indices publicSeed key.address))) ≠ none)
    -- every path step's own query
    (hpathEntry : ∀ (i : Fin forsTrees) (step : Fin forsHeight),
      cache (PathEntry.pathInput publicSeed (SLHDSA.SHAKE128s.Fors.nodeAddress key.address)
        (Extraction.Fors.leafIndex indices i) (Extraction.Fors.siblings signature i)
        (BinaryPath.value
          (PathEntry.pathCombine cache publicSeed
            (SLHDSA.SHAKE128s.Fors.nodeAddress key.address))
          (Extraction.Fors.leafIndex indices i)
          (Extraction.Fors.recoveredLeaf (CacheReplay.replayQuery cache) signature indices
            publicSeed key.address i)
          (Extraction.Fors.siblings signature i) step.val) step) ≠ none)
    -- every revealed leaf's own query
    (hleafEntry : ∀ i : Fin forsTrees, cache (Hashing.tweakableInput publicSeed
      (SLHDSA.SHAKE128s.Fors.nodeAddress key.address 0 (Extraction.Fors.leafIndex indices i))
      (bytesBE n (signature i).secret)) ≠ none) :
    CollisionToDeviating.AvailableDeviatingCollision publicSeed
      (value (CacheReplay.replayQuery cache) secretSeed publicSeed) result := by
  simp only [Extraction.Fors.Collision] at hcollision
  rcases hcollision with hcomp | ⟨i, hpath | hleaf⟩
  · -- The root compression.
    obtain ⟨output, houtput⟩ := Option.ne_none_iff_exists'.mp hcompressionEntry
    exact ForsCharge.availableDeviatingCollision_of_compressionCollision_canonical secretSeed
      publicSeed cache key _ hcomp result output hcache houtput
  · -- One tree's authentication path.
    obtain ⟨step, hstep, hcollision⟩ := hpath
    obtain ⟨output, houtput⟩ := Option.ne_none_iff_exists'.mp (hpathEntry i ⟨step, hstep⟩)
    exact availableDeviatingCollision_of_pathBranch secretSeed publicSeed cache key
      (Extraction.Fors.leafIndex indices i)
      (Extraction.Fors.recoveredLeaf (CacheReplay.replayQuery cache) signature indices
        publicSeed key.address i)
      (Extraction.Fors.siblings signature i) ⟨step, hstep⟩
      (leafIndex_div_lt indices i (step + 1) hstep) hcollision result output hcache houtput
  · -- One tree's revealed leaf.
    obtain ⟨output, houtput⟩ := Option.ne_none_iff_exists'.mp (hleafEntry i)
    have hindex : Extraction.Fors.leafIndex indices i < forsTrees * 2 ^ forsHeight := by
      simpa using leafIndex_div_lt indices i 0 (Nat.zero_le _)
    exact ForsLeafCharge.availableDeviatingCollision_of_leafCollision_canonical secretSeed
      publicSeed cache key ⟨Extraction.Fors.leafIndex indices i, hindex⟩ (signature i).secret hleaf
      result output hcache houtput

end SLHDSA.SHAKE128s.ForsDispatch
