/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Merkle
public import VCVio.CryptoFoundations.MerkleTree.Addressed.Uniqueness

/-!
# Collisions between two openings of the tree

`HashInstance.findMerkleCollision` compares two openings of one epoch, each an endpoint vector
with an authentication path. When they differ and recover the same root it returns a tweak and two
distinct inputs with the same hash under it (`findMerkleCollision_sound`,
`findMerkleCollision_isSome`): the two endpoint vectors under the leaf tweak, or two pairs of child
digests under the tweak of a node on the epoch's path. The first input is always a hash input of
the first opening and the second one of the second (`findMerkleCollision_mem_queries`, over
`merkleOpeningQueries`), so against the key's opening the first input is a hash input of key
generation.
-/

public section

namespace GXMSS.HashInstance

open BinaryTree AddressedMerkleTree

variable {PP T X H : Type} {h w v : ℕ}

private def openingProof (e : Fin (2 ^ h)) (p : Fin h → H) :
    List.Vector H (SkeletonLeafIndex.ofNat h e).depth :=
  ⟨(List.ofFn p).reverse, by simp⟩

private theorem openingProof_injective (e : Fin (2 ^ h)) :
    Function.Injective (openingProof (H := H) e) := by
  intro p q hpq
  apply List.ofFn_injective
  apply List.reverse_injective
  exact congrArg Subtype.val hpq

private def engineAddress (a : SkeletonInternalIndex (Skeleton.perfect h)) :
    Fin (h + 1) × Fin (2 ^ h) :=
  let hb := PerfectMerkleTree.internalAddress_reachable h h 0 le_rfl (by simp) a
  let bounds := hb.2
  let hr := PerfectMerkleTree.subtree_legal bounds.1 bounds.2
  (⟨(a.natAddr 0).height, hr.1⟩, ⟨(a.natAddr 0).index, hr.2⟩)

private def engineHash (P : HashInstance PP T X H h w v) (pp : PP)
    (a : SkeletonInternalIndex (Skeleton.perfect h)) (l r : H) : H :=
  P.nodeHash pp (engineAddress a).1 (engineAddress a).2 l r

private theorem engineHash_eq (P : HashInstance PP T X H h w v) (pp : PP) :
    engineHash P pp = PerfectMerkleTree.nodeHashAt (P.nodeExtension pp) h 0 := by
  funext a l r
  have hb := PerfectMerkleTree.internalAddress_reachable h h 0 le_rfl (by simp) a
  have bounds := hb.2
  have hr := PerfectMerkleTree.subtree_legal bounds.1 bounds.2
  simp [engineHash, engineAddress, PerfectMerkleTree.nodeHashAt, nodeExtension,
    bounds.1, hr.2]

private theorem recoverRoot_engine (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (xs : Fin v → H) (p : Fin h → H) :
    P.recoverRoot pp e xs p = getPutativeRootAddressedWithHash (engineHash P pp)
      (SkeletonLeafIndex.ofNat h e) (P.leafHash pp e xs) (openingProof e p) := by
  rw [recoverRoot, PerfectMerkleTree.climb_eq _ _ _ _ (z := h) (by simp),
    Nat.div_eq_of_lt e.isLt, ← engineHash_eq]
  rfl

private def liftNodeCollision (P : HashInstance PP T X H h w v)
    (c : SkeletonInternalIndex (Skeleton.perfect h) × H × H × H × H) : T × X × X :=
  let values := c.2
  let remaining := values.2
  let forged := remaining.2
  (P.treeTweak (engineAddress c.1), P.pairInput (values.1, remaining.1),
    P.pairInput (forged.1, forged.2))

private theorem liftNodeCollision_sound (P : HashInstance PP T X H h w v) (pp : PP)
    (c : SkeletonInternalIndex (Skeleton.perfect h) × H × H × H × H)
    (hc : AddressedCollision (engineHash P pp) c) :
    (liftNodeCollision P c).2.1 ≠ (liftNodeCollision P c).2.2 ∧
      P.thf.eval pp (liftNodeCollision P c).1 (liftNodeCollision P c).2.1 =
        P.thf.eval pp (liftNodeCollision P c).1 (liftNodeCollision P c).2.2 :=
  ⟨fun heq => hc.1 (P.pairInput.injective heq), hc.2⟩

/-- Search two openings of epoch `e`, each an endpoint vector with an authentication path, for a
collision: the two endpoint vectors when they differ and have the same leaf digest, and otherwise
the highest node on the path where the two openings hash different pairs of child digests, if the
two pairs have the same digest there, as they do when both openings recover the same root. The
result is the tweak with the input of the first opening and the input of the second. The node
search is `PerfectMerkleTree.findCollisionBetween` on the tree's addresses. -/
def findMerkleCollision [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (xs ys : Fin v → H) (p q : Fin h → H) :
    Option (T × X × X) :=
  if xs ≠ ys ∧ P.leafHash pp e xs = P.leafHash pp e ys then
    some (P.treeTweak (0, e), P.vectorInput xs, P.vectorInput ys)
  else
    (findCollisionAddressed (engineHash P pp) (SkeletonLeafIndex.ofNat h e)
      (openingProof e p) (openingProof e q) (P.leafHash pp e xs) (P.leafHash pp e ys)).map
      (liftNodeCollision P)

/-- A result of `findMerkleCollision` is a collision: two distinct inputs with the same hash under
the returned tweak. -/
theorem findMerkleCollision_sound [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (xs ys : Fin v → H) (p q : Fin h → H)
    {c : T × X × X} (hc : P.findMerkleCollision pp e xs ys p q = some c) :
    c.2.1 ≠ c.2.2 ∧ P.thf.eval pp c.1 c.2.1 = P.thf.eval pp c.1 c.2.2 := by
  unfold findMerkleCollision at hc
  split at hc
  next hleaf =>
    cases Option.some.inj hc
    exact ⟨fun heq => hleaf.1 (P.vectorInput.injective heq), hleaf.2⟩
  next =>
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact liftNodeCollision_sound P pp d
      (findCollisionAddressed_sound _ _ _ _ _ _ d hd)

/-- Two different openings that recover the same root yield a collision. -/
theorem findMerkleCollision_isSome [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (xs ys : Fin v → H) (p q : Fin h → H)
    (hne : (xs, p) ≠ (ys, q))
    (hroot : P.recoverRoot pp e xs p = P.recoverRoot pp e ys q) :
    (P.findMerkleCollision pp e xs ys p q).isSome := by
  unfold findMerkleCollision
  split
  · rfl
  next hleaf =>
    simp only [Option.isSome_map]
    apply findCollisionAddressed_isSome_of_opening_ne
    · simpa only [recoverRoot_engine] using hroot
    · intro hpair
      have hx := congrArg Prod.fst hpair
      have hp := openingProof_injective e (congrArg Prod.snd hpair)
      apply hne
      apply Prod.ext _ hp
      by_contra hxy
      exact hleaf ⟨hxy, hx⟩

/-- An opening that recovers the root of a tree and differs from the tree's own opening, in the
endpoint vector or in the path, yields a collision with it. -/
theorem findMerkleCollision_isSome_of_honest [DecidableEq H]
    (P : HashInstance PP T X H h w v) (pp : PP)
    (leaves : Fin (2 ^ h) → Fin v → H) (e : Fin (2 ^ h))
    (ys : Fin v → H) (q : Fin h → H)
    (hne : (leaves e, P.authPath pp leaves e) ≠ (ys, q))
    (hroot : P.recoverRoot pp e ys q = P.merkleRoot pp leaves) :
    (P.findMerkleCollision pp e (leaves e) ys (P.authPath pp leaves e) q).isSome :=
  P.findMerkleCollision_isSome pp e _ _ _ _ hne
    ((P.recoverRoot_authPath pp leaves e).trans hroot.symm)

/-- The hash inputs of recovering the root from an opening: the endpoint vector under the leaf
tweak, then the pair of child digests at each node of the path, from the root down. -/
def merkleOpeningQueries (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (xs : Fin v → H) (p : Fin h → H) : List (T × X) :=
  (P.treeTweak (0, e), P.vectorInput xs) ::
    (openingQueries (fun a => P.treeTweak (engineAddress a))
      (fun t l r => P.thf.eval pp t (P.pairInput (l, r)))
      (SkeletonLeafIndex.ofNat h e) (P.leafHash pp e xs) (openingProof e p)).map
      (fun query => (query.address, P.pairInput query.input))

/-- The first input of a result of `findMerkleCollision` is a hash input of the first opening, and
the second input one of the second opening. -/
theorem findMerkleCollision_mem_queries [DecidableEq H]
    (P : HashInstance PP T X H h w v) (pp : PP) (e : Fin (2 ^ h))
    (xs ys : Fin v → H) (p q : Fin h → H) {c : T × X × X}
    (hc : P.findMerkleCollision pp e xs ys p q = some c) :
    (c.1, c.2.1) ∈ P.merkleOpeningQueries pp e xs p ∧
      (c.1, c.2.2) ∈ P.merkleOpeningQueries pp e ys q := by
  unfold findMerkleCollision at hc
  split at hc
  · cases Option.some.inj hc
    simp [merkleOpeningQueries]
  · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨hx, hy⟩ := findCollisionAddressed_mem_openingQueries
      (fun a => P.treeTweak (engineAddress a))
      (fun t l r => P.thf.eval pp t (P.pairInput (l, r)))
      (SkeletonLeafIndex.ofNat h e) (openingProof e p) (openingProof e q)
      (P.leafHash pp e xs) (P.leafHash pp e ys) d hd
    constructor
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hx, rfl⟩)
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hy, rfl⟩)

end GXMSS.HashInstance
