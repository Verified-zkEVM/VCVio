/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import HashSig.SLHDSA.Position

/-!
# SLH-DSA digest and position canaries

Mutation-sensitive checks for digest byte boundaries, high-bit truncation, hypertree transitions,
and address propagation. The expected values are independent of the implementation theorems.
-/

public section

namespace SLHDSA.PositionTest

open FipsParameterSet

/-! ## Digest splits and layer transitions on small profiles

Hand-computed parses and positions: a three-layer profile on `a5 || ab || fe`, and the twelve FIPS
205 sets on increasing bytes. Each check fails if `splitDigest`, `next` or `toAdrs` reads the wrong
bytes, swaps tree and leaf, or keeps the wrong bits. -/

/-- A small valid three-layer profile with one digest byte for each parsed component. -/
def threeLayerParams : Params :=
  { n := 1, h := 12, d := 3, hp := 4, a := 8, k := 1, lgw := 1 }

/-- The three-layer profile bundled with its arithmetic validity proof. -/
def threeLayerValidated : ValidatedParams := ⟨threeLayerParams, by decide⟩

/-- Digest bytes chosen so every parsed component and both masked high-bit boundaries differ. -/
def threeLayerDigest : Bytes threeLayerParams.m :=
  Vector.ofFn fun i => ([0xa5, 0xab, 0xfe] : List Byte).getD i.val 0

/-- The exact typed result of parsing `a5 || ab || fe`: the final nibble masks `fe` to `e`. -/
theorem threeLayerSplit :
    let parts := splitDigest threeLayerParams threeLayerDigest
    (parts.md.toList, parts.idxTree.val, parts.idxLeaf.val) = ([0xa5], 171, 14) := by
  simp only [splitDigest_md_toList, splitDigest_idxTree_val, splitDigest_idxLeaf_val]
  simp [threeLayerParams, threeLayerDigest, Params.digestBytes, Params.treeIdxBytes,
    Params.leafIdxBytes, Params.m, toInt, Vector.toList_ofFn, List.ofFn, Fin.foldr,
    Fin.foldr.loop]

theorem threeLayerTree :
    (splitDigest threeLayerParams threeLayerDigest).idxTree.val = 171 := by
  exact congrArg (fun result => result.2.1) threeLayerSplit

theorem threeLayerLeaf :
    (splitDigest threeLayerParams threeLayerDigest).idxLeaf.val = 14 := by
  exact congrArg (fun result => result.2.2) threeLayerSplit

/-- The FORS address carries the digest-derived tree and leaf, not one-layer zero defaults. -/
example : (splitDigest threeLayerParams threeLayerDigest).forsAdrs =
    { layer := 0, tree := 171, type := 3, word1 := 14, word2 := 0, word3 := 0 } := by
  unfold DigestParts.forsAdrs
  rw [show (splitDigest threeLayerParams threeLayerDigest).idxTree.val = 171 from threeLayerTree]
  rw [show (splitDigest threeLayerParams threeLayerDigest).idxLeaf.val = 14 from threeLayerLeaf]
  rfl

/-- Layer zero receives the digest's tree and leaf without swapping them. -/
def position0 : LayerPosition threeLayerValidated :=
  LayerPosition.initial threeLayerValidated (splitDigest threeLayerParams threeLayerDigest)

theorem position0Values :
    [position0.layer.val, position0.tree.val, position0.leaf.val] = [0, 171, 14] := by
  change [0, (splitDigest threeLayerParams threeLayerDigest).idxTree.val,
    (splitDigest threeLayerParams threeLayerDigest).idxLeaf.val] = [0, 171, 14]
  rw [threeLayerTree, threeLayerLeaf]

theorem position0Layer : position0.layer.val = 0 :=
  congrArg (fun xs => xs[0]!) position0Values

theorem position0Tree : position0.tree.val = 171 :=
  congrArg (fun xs => xs[1]!) position0Values

/-- The first real transition sends low four tree bits to the leaf and high bits to the tree. -/
def position1 : LayerPosition threeLayerValidated := position0.next (by decide)

theorem position1Layer : position1.layer.val = 1 := by
  change position0.layer.val + 1 = 1
  rw [position0Layer]

theorem position1Tree : position1.tree.val = 10 := by
  change position0.tree.val / 2 ^ threeLayerValidated.params.hp = 10
  rw [position0Tree]
  norm_num [threeLayerValidated, threeLayerParams]

theorem position1Leaf : position1.leaf.val = 11 := by
  change position0.tree.val % 2 ^ threeLayerValidated.params.hp = 11
  rw [position0Tree]
  norm_num [threeLayerValidated, threeLayerParams]

/-- The first transition's address carries layer 1 and tree 10, with every type word zero. It fails
if `toAdrs` swaps layer and tree or sets a type word. -/
example : position1.toAdrs =
    { layer := 1, tree := 10, type := 0, word1 := 0, word2 := 0, word3 := 0 } := by
  unfold LayerPosition.toAdrs
  rw [show position1.tree.val = 10 from position1Tree]
  rw [show position1.layer.val = 1 from position1Layer]
  rfl

/-- The second transition reaches the final layer with tree zero and the prior tree as leaf. -/
def position2 : LayerPosition threeLayerValidated := position1.next (by decide)

theorem position2Layer : position2.layer.val = 2 := by
  change position1.layer.val + 1 = 2
  rw [position1Layer]

theorem position2Tree : position2.tree.val = 0 := by
  change position1.tree.val / 2 ^ threeLayerValidated.params.hp = 0
  rw [position1Tree]
  norm_num [threeLayerValidated, threeLayerParams]

theorem position2Leaf : position2.leaf.val = 10 := by
  change position1.tree.val % 2 ^ threeLayerValidated.params.hp = 10
  rw [position1Tree]
  norm_num [threeLayerValidated, threeLayerParams]

/-- `atLayer` evaluates by `rfl` through an ordinary import at layer 2, past its base case. The
check fails if `atWithLayer` stops reducing, for example under well-founded recursion or
`@[irreducible]`, or if `atLayer` is not exposed. The control after it shows the irreducible case.
The value itself follows from `atLayer_zero_eq_initial` and `atLayer_succ_eq_next`. -/
example : LayerPosition.atLayer threeLayerValidated
    (splitDigest threeLayerParams threeLayerDigest) ⟨2, by decide⟩ = position2 := by
  rfl

attribute [local irreducible] LayerPosition.atWithLayer in
example : True := by
  fail_if_success
    have : LayerPosition.atLayer threeLayerValidated
        (splitDigest threeLayerParams threeLayerDigest) ⟨2, by decide⟩ = position2 := by
      rfl
  trivial

/-- Increasing digest bytes make every slice boundary and big-endian conversion observable. -/
def increasingDigest (p : Params) : Bytes p.m :=
  Vector.ofFn fun i => UInt8.ofNat i.val

/-- Summary of exact `md` extent and the two parsed indices for a named FIPS parameter set. -/
def digestSummary (ps : FipsParameterSet) : List ℕ :=
  let p := ps.params
  let parts := splitDigest p (increasingDigest p)
  [parts.md.toList.length,
    (parts.md.toList.getD (p.digestBytes - 1) 0).toNat,
    parts.idxTree.val,
    parts.idxLeaf.val]

/-- All six numerical shapes, in both families, use the exact byte offsets and bit masks. -/
theorem allDigestSummaries : all.map digestSummary =
  [[21, 20, 5935262955280923, 29], [25, 24, 1808788007904223008, 1],
    [30, 29, 8478472156619556, 294], [33, 32, 2387509390608836392, 1],
    [39, 38, 11021681357958189, 46], [40, 39, 2893890600475373103, 0],
    [21, 20, 5935262955280923, 29], [25, 24, 1808788007904223008, 1],
    [30, 29, 8478472156619556, 294], [33, 32, 2387509390608836392, 1],
    [39, 38, 11021681357958189, 46], [40, 39, 2893890600475373103, 0]] := by
  simp only [all, List.map_cons, List.map_nil, digestSummary, splitDigest_md_toList,
    splitDigest_idxTree_val, splitDigest_idxLeaf_val]
  norm_num [increasingDigest, FipsParameterSet.params, Params.digestBytes, Params.treeIdxBytes,
    Params.leafIdxBytes, Params.m, toInt, Vector.toList_ofFn, List.ofFn, Fin.foldr,
    Fin.foldr.loop]

/-! ## Named FIPS hypertree trajectories -/

/-- The layer-zero position obtained from a named FIPS parameter set's increasing-byte digest. -/
private def fipsInitialPosition (ps : FipsParameterSet) : LayerPosition ps.validatedParams :=
  LayerPosition.initial ps.validatedParams (splitDigest ps.params (increasingDigest ps.params))

@[simp]
private theorem fipsInitialPosition_layer (ps : FipsParameterSet) :
    (fipsInitialPosition ps).layer.val = 0 := rfl

@[simp]
private theorem fipsInitialPosition_tree (ps : FipsParameterSet) :
    (fipsInitialPosition ps).tree.val =
      (splitDigest ps.params (increasingDigest ps.params)).idxTree.val := rfl

@[simp]
private theorem fipsInitialPosition_leaf (ps : FipsParameterSet) :
    (fipsInitialPosition ps).leaf.val =
      (splitDigest ps.params (increasingDigest ps.params)).idxLeaf.val := rfl

/-- The first FIPS layer transition, which exists for every named parameter set. -/
private def fipsFirstPosition (ps : FipsParameterSet) : LayerPosition ps.validatedParams :=
  (fipsInitialPosition ps).next (by cases ps <;> decide)

/-- Initial and first-transition position fields followed by their independently projected address
layer and tree. -/
private def fipsFirstTransitionSummary (ps : FipsParameterSet) : List ℕ :=
  let initial := fipsInitialPosition ps
  let next := fipsFirstPosition ps
  [initial.layer.val, initial.tree.val, initial.leaf.val,
    initial.toAdrs.layer, initial.toAdrs.tree,
    next.layer.val, next.tree.val, next.leaf.val,
    next.toAdrs.layer, next.toAdrs.tree]

@[simp]
private theorem fipsFirstTransitionSummary_eq (ps : FipsParameterSet) :
    fipsFirstTransitionSummary ps =
      let parts := splitDigest ps.params (increasingDigest ps.params)
      [0, parts.idxTree.val, parts.idxLeaf.val, 0, parts.idxTree.val,
        1, parts.idxTree.val / 2 ^ ps.params.hp,
        parts.idxTree.val % 2 ^ ps.params.hp,
        1, parts.idxTree.val / 2 ^ ps.params.hp] := by
  rfl

/-- Every approved small/fast shape and both hash families follow the first FIPS transition and
propagate the resulting layer and tree into the address. -/
example : all.map fipsFirstTransitionSummary =
  [[0, 5935262955280923, 29, 0, 5935262955280923,
      1, 11592310459533, 27, 1, 11592310459533],
    [0, 1808788007904223008, 1, 0, 1808788007904223008,
      1, 226098500988027876, 0, 1, 226098500988027876],
    [0, 8478472156619556, 294, 0, 8478472156619556,
      1, 16559515930897, 292, 1, 16559515930897],
    [0, 2387509390608836392, 1, 0, 2387509390608836392,
      1, 298438673826104549, 0, 1, 298438673826104549],
    [0, 11021681357958189, 46, 0, 11021681357958189,
      1, 43053442804524, 45, 1, 43053442804524],
    [0, 2893890600475373103, 0, 0, 2893890600475373103,
      1, 180868162529710818, 15, 1, 180868162529710818],
    [0, 5935262955280923, 29, 0, 5935262955280923,
      1, 11592310459533, 27, 1, 11592310459533],
    [0, 1808788007904223008, 1, 0, 1808788007904223008,
      1, 226098500988027876, 0, 1, 226098500988027876],
    [0, 8478472156619556, 294, 0, 8478472156619556,
      1, 16559515930897, 292, 1, 16559515930897],
    [0, 2387509390608836392, 1, 0, 2387509390608836392,
      1, 298438673826104549, 0, 1, 298438673826104549],
    [0, 11021681357958189, 46, 0, 11021681357958189,
      1, 43053442804524, 45, 1, 43053442804524],
    [0, 2893890600475373103, 0, 0, 2893890600475373103,
      1, 180868162529710818, 15, 1, 180868162529710818]] := by
  simp only [all, List.map_cons, List.map_nil, fipsFirstTransitionSummary_eq,
    splitDigest_idxTree_val, splitDigest_idxLeaf_val]
  norm_num [increasingDigest, FipsParameterSet.params, Params.digestBytes, Params.treeIdxBytes,
    Params.leafIdxBytes, Params.m, toInt, Vector.toList_ofFn, List.ofFn, Fin.foldr,
    Fin.foldr.loop]

/-- Compact layer/tree/leaf view used to pin a complete named FIPS trajectory. -/
private def positionSummary {p : ValidatedParams} (pos : LayerPosition p) : List ℕ :=
  [pos.layer.val, pos.tree.val, pos.leaf.val]

private def sha2_128sPosition0 :
    LayerPosition (.SLHDSA_SHA2_128s : FipsParameterSet).validatedParams :=
  fipsInitialPosition .SLHDSA_SHA2_128s

private def sha2_128sPosition1 := sha2_128sPosition0.next (by decide)
private def sha2_128sPosition2 := sha2_128sPosition1.next (by decide)
private def sha2_128sPosition3 := sha2_128sPosition2.next (by decide)
private def sha2_128sPosition4 := sha2_128sPosition3.next (by decide)
private def sha2_128sPosition5 := sha2_128sPosition4.next (by decide)
private def sha2_128sPosition6 := sha2_128sPosition5.next (by decide)

@[simp]
private theorem sha2_128s_hp :
    (.SLHDSA_SHA2_128s : FipsParameterSet).validatedParams.params.hp = 9 := rfl

/-- A full seven-layer approved small trajectory reaches the final zero tree without changing
layer order or swapping the high- and low-bit components. -/
example :
    [sha2_128sPosition0, sha2_128sPosition1, sha2_128sPosition2, sha2_128sPosition3,
      sha2_128sPosition4, sha2_128sPosition5, sha2_128sPosition6].map positionSummary =
    [[0, 5935262955280923, 29], [1, 11592310459533, 27], [2, 22641231366, 141],
      [3, 44221155, 6], [4, 86369, 227], [5, 168, 353], [6, 0, 168]] := by
  simp only [List.map_cons, List.map_nil, positionSummary, sha2_128sPosition6,
    sha2_128sPosition5, sha2_128sPosition4, sha2_128sPosition3, sha2_128sPosition2,
    sha2_128sPosition1, sha2_128sPosition0, LayerPosition.next_layer_val,
    LayerPosition.next_tree_val, LayerPosition.next_leaf_val, fipsInitialPosition_layer,
    fipsInitialPosition_tree, fipsInitialPosition_leaf, splitDigest_idxTree_val,
    splitDigest_idxLeaf_val, sha2_128s_hp]
  norm_num [increasingDigest, FipsParameterSet.validatedParams, FipsParameterSet.params,
    Params.digestBytes, Params.treeIdxBytes, Params.leafIdxBytes, Params.m, toInt,
    Vector.toList_ofFn, List.ofFn, Fin.foldr, Fin.foldr.loop]

/-- An all-ones digest reaches the maximum tree and leaf after discarding byte-alignment padding. -/
def truncationBoundaryCorrect (ps : FipsParameterSet) : Bool :=
  let p := ps.params
  let digest : Bytes p.m := Vector.replicate p.m 0xff
  let parts := splitDigest p digest
  parts.idxTree.val == 2 ^ (p.h - p.hp) - 1 &&
    parts.idxLeaf.val == 2 ^ p.hp - 1

example : all.all truncationBoundaryCorrect = true := by decide

/-- A two-layer profile with `h - hp = 1`, so its tree index has two possible values. -/
def oneBitTreeParams : Params :=
  { n := 1, h := 2, d := 2, hp := 1, a := 8, k := 1, lgw := 1 }

/-- On `a5 || fe || 01` the tree index is the low bit of `fe` and the leaf index the low bit of
`01`. Swapping the two slices, keeping high bits, or reading the tree bit from the FORS byte `a5`
each gives another pair. -/
example :
    let digest : Bytes oneBitTreeParams.m :=
      Vector.ofFn fun i => ([0xa5, 0xfe, 0x01] : List Byte).getD i.val 0
    ((splitDigest oneBitTreeParams digest).idxTree.val,
      (splitDigest oneBitTreeParams digest).idxLeaf.val) = (0, 1) := by
  decide

-- Control: swapped slices and kept high bits both read `(1, 0)`, and the FORS byte reads `1`.
example : (toInt [(0x01 : Byte)] % 2, toInt [(0xfe : Byte)] % 2) = (1, 0) ∧
    (toInt [(0xfe : Byte)] / 2 ^ 7, toInt [(0x01 : Byte)] / 2 ^ 7) = (1, 0) ∧
    toInt [(0xa5 : Byte)] % 2 = 1 := by
  decide

end SLHDSA.PositionTest
