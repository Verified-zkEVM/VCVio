/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.HashInstance
public import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed.Congruence

/-!
# Hashed-leaf Merkle adapters

Construction 1 of ePrint 2025/055 hashes endpoint vectors at level zero and pairs left to right.
`PerfectMerkleTree` supplies the root and the leaf-first authentication paths, on the leaves
`leafExtension` and the pair hash `nodeExtension`. Paths here are functions on `Fin h`;
`ofFn_authPath` and `recoverRoot_eq_climb` relate them to the lists `PerfectMerkleTree` uses.
-/

public section

namespace GXMSS

variable {PP T X H : Type} {h w v : ℕ}

namespace HashInstance

/-- The endpoint vector is hashed under the level-zero tree tweak, even at height zero. -/
@[expose] def leafHash (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (xs : Fin v → H) : H :=
  (HashInstance.thf P).eval pp (P.treeTweak (0, e)) (P.vectorInput xs)

/-- Left/right pair hashing at a finite tree address. -/
@[expose] def nodeHash (P : HashInstance PP T X H h w v) (pp : PP)
    (z : Fin (h + 1)) (t : Fin (2 ^ h)) (left right : H) : H :=
  (HashInstance.thf P).eval pp (P.treeTweak (z, t)) (P.pairInput (left, right))

/-- The leaves as a function on `ℕ`, as `PerfectMerkleTree` takes them. Past the last leaf it
returns the hash of leaf zero; no root or path of the tree reads those values. -/
@[expose] def leafExtension (P : HashInstance PP T X H h w v) (pp : PP)
    (xs : Fin (2 ^ h) → Fin v → H) (t : ℕ) : H :=
  if ht : t < 2 ^ h then P.leafHash pp ⟨t, ht⟩ (xs ⟨t, ht⟩) else P.leafHash pp 0 (xs 0)

/-- The pair hash as a function of natural-number height and index, as `PerfectMerkleTree` takes
it. Outside the addresses of the tree it returns its left argument; no root or path of the tree
reads those values. -/
@[expose] def nodeExtension (P : HashInstance PP T X H h w v) (pp : PP)
    (z t : ℕ) (left right : H) : H :=
  if hz : z < h + 1 then
    if ht : t < 2 ^ h then P.nodeHash pp ⟨z, hz⟩ ⟨t, ht⟩ left right else left
  else left

/-- Finite-to-natural leaf conversion agrees with the hashed endpoint vector. -/
@[simp] theorem leafExtension_fin (P : HashInstance PP T X H h w v) (pp : PP)
    (xs : Fin (2 ^ h) → Fin v → H) (e : Fin (2 ^ h)) :
    P.leafExtension pp xs e = P.leafHash pp e (xs e) := by
  simp [leafExtension]

/-- Finite-to-natural node conversion preserves the full rectangle and left/right order. -/
@[simp] theorem nodeExtension_fin (P : HashInstance PP T X H h w v) (pp : PP)
    (z : Fin (h + 1)) (t : Fin (2 ^ h)) (left right : H) :
    P.nodeExtension pp z t left right = P.nodeHash pp z t left right := by
  simp [nodeExtension, z.isLt]

/-- The root constructed from hashed endpoint vectors. -/
@[expose] def merkleRoot (P : HashInstance PP T X H h w v) (pp : PP)
    (xs : Fin (2 ^ h) → Fin v → H) : H :=
  PerfectMerkleTree.merkleRoot (P.leafExtension pp xs) (P.nodeExtension pp) h 0

/-- Canonical authentication path, ordered from the leaf level upward. -/
@[expose] def authPath (P : HashInstance PP T X H h w v) (pp : PP)
    (xs : Fin (2 ^ h) → Fin v → H) (e : Fin (2 ^ h)) : Fin h → H :=
  fun z => (PerfectMerkleTree.authPath (P.leafExtension pp xs)
    (P.nodeExtension pp) e h)[z.val]'(by simp)

/-- Converting the finite path to the engine representation preserves leaf-first order. -/
@[simp] theorem ofFn_authPath (P : HashInstance PP T X H h w v) (pp : PP)
    (xs : Fin (2 ^ h) → Fin v → H) (e : Fin (2 ^ h)) :
    List.ofFn (P.authPath pp xs e) =
      PerfectMerkleTree.authPath (P.leafExtension pp xs) (P.nodeExtension pp) e h := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [authPath]

/-- Recover a root from a hashed endpoint vector and one sibling per level, leaf first. -/
@[expose] def recoverRoot (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (xs : Fin v → H) (auth : Fin h → H) : H :=
  PerfectMerkleTree.climb (P.nodeExtension pp) e (P.leafHash pp e xs) (List.ofFn auth)

/-- `recoverRoot` is the climb of `PerfectMerkleTree` from the hashed leaf along the path. -/
theorem recoverRoot_eq_climb (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (xs : Fin v → H) (auth : Fin h → H) :
    P.recoverRoot pp e xs auth =
      PerfectMerkleTree.climb (P.nodeExtension pp) e (P.leafHash pp e xs) (List.ofFn auth) := rfl

/-- The honest path reconstructs the constructed root at natural index zero. -/
theorem recoverRoot_authPath (P : HashInstance PP T X H h w v) (pp : PP)
    (xs : Fin (2 ^ h) → Fin v → H) (e : Fin (2 ^ h)) :
    P.recoverRoot pp e (xs e) (P.authPath pp xs e) = P.merkleRoot pp xs := by
  have he : (e : ℕ) / 2 ^ h = 0 := Nat.div_eq_of_lt e.isLt
  simpa [recoverRoot, merkleRoot, he] using
    PerfectMerkleTree.climb_authPath (P.leafExtension pp xs) (P.nodeExtension pp) e h

end HashInstance

end GXMSS
