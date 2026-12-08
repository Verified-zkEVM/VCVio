/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.Merkle.Pruned
import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed.Climb

/-!
# Openings at inactive epochs

An inactive epoch `e` of an interval lies under exactly one frontier node, at height
`frontierLevel I e`, whose digest in the tree is a stored filler. An opening `(ys, auth)` at `e`
climbs from the hashed leaf to a digest at that node, `openingFrontierDigest`, and from there to a
root.

If the opening recovers the root of the tree and its digest at the frontier node differs from the
filler, the two climbs above the frontier node meet in a collision of the pair hash, found by
`findAboveFrontier` (`findAboveFrontier_oriented_sound`). If the digest equals the filler, the
last input hashed below it is a preimage of the filler: the endpoint vector `ys` at height zero,
and otherwise the pair `openingFrontierPair` (`openingFrontierPreimage_sound`).
-/

public section

namespace GXMSS.Interval.MerkleWitnesses

open GXMSS.IntervalMerkle PerfectMerkleTree

variable {PP T X H : Type} {h w v : ℕ} (P : HashInstance PP T X H h w v) (I : Interval h)
  (pp : PP)

/-! ## The digest an opening reaches at the frontier node -/

/-- The digest that the opening `(ys, auth)` at epoch `e` reaches at height `frontierLevel I e`:
the climb from the hashed leaf along the first `frontierLevel I e` entries of the path. -/
@[expose] def openingFrontierDigest (e : Fin (2 ^ h)) (ys : Fin v → H) (auth : Fin h → H) : H :=
  climb (P.nodeExtension pp) e.val (P.leafHash pp e ys)
    ((List.ofFn auth).take (frontierLevel I e))

/-- If an opening at an inactive epoch recovers the root, then the climb from its digest at the
frontier node, along the rest of the path through the tree with fillers, gives the root. -/
private theorem climb_above_frontier (xs : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (e : Fin (2 ^ h)) (he : ¬ Epoch.IsActive I e) (ys : Fin v → H) (auth : Fin h → H)
    (hroot : P.recoverRoot pp e ys auth = root P I pp xs fillers) :
    climb (fun j i => node P I pp fillers (frontierLevel I e + j) i)
      (e.val / 2 ^ frontierLevel I e) (openingFrontierDigest P I pp e ys auth)
      ((List.ofFn auth).drop (frontierLevel I e)) = root P I pp xs fillers := by
  have hz : frontierLevel I e ≤ h := (frontierLevel_isInactiveFrontier I e he).height_le
  rw [← hroot, HashInstance.recoverRoot_eq_climb,
    climb_eq_climb_drop_climb_take (P.nodeExtension pp) e.val (P.leafHash pp e ys)
      (List.ofFn auth) (frontierLevel I e) (by simpa using hz)]
  refine climb_congr_ancestors _ _ _ _ _ fun j hj hjle l r => ?_
  have hlevel : frontierLevel I e + j ≤ h := by
    simp only [List.length_drop, List.length_ofFn] at hjle
    omega
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm j,
    node_above_frontier P I pp fillers e _ (by omega) hlevel]
  simp [HashInstance.nodeExtension, Nat.lt_succ_of_le hlevel, (ancestor_legal e _ hlevel).2]

/-! ## A collision above the frontier node -/

/-- The collision search of `PerfectMerkleTree.findCollision` in the tree above height
`frontierLevel I e`, whose leaves are the subtree roots at that height, run on the digest the
opening reaches at the frontier node and the rest of its path. A result `(q, first, second)` is
at the node of height `frontierLevel I e + q` on the path of `e`; `second` is the pair the opening
hashes there, and when the opening recovers the root `first` is the pair of child digests of
that node in the tree (`findAboveFrontier_oriented_sound`). -/
@[expose] def findAboveFrontier [DecidableEq H] (xs : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H) (e : Fin (2 ^ h)) (ys : Fin v → H) (auth : Fin h → H) :
    Option (ℕ × (H × H) × (H × H)) :=
  findCollision (fun i => subtreeRoot P I pp xs fillers (frontierLevel I e) i)
    (fun j i => node P I pp fillers (frontierLevel I e + j) i)
    (e.val / 2 ^ frontierLevel I e) (openingFrontierDigest P I pp e ys auth)
    ((List.ofFn auth).drop (frontierLevel I e))

/-- An opening at an inactive epoch `e` that recovers the root, and whose digest at the frontier
node differs from the filler stored there, gives a collision of the pair hash strictly above the
frontier node. `findAboveFrontier` returns a height `q > 0`, the two child digests the tree has at
the node of height `frontierLevel I e + q` on the path of `e`, and a different pair with the same
hash at that node. -/
theorem findAboveFrontier_oriented_sound [DecidableEq H] (xs : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H) (e : Fin (2 ^ h)) (he : ¬ Epoch.IsActive I e) (ys : Fin v → H)
    (auth : Fin h → H) (hroot : P.recoverRoot pp e ys auth = root P I pp xs fillers)
    (hne : openingFrontierDigest P I pp e ys auth ≠ fillers (frontierOf I e he)) :
    ∃ (q : ℕ) (second : H × H) (_ : 0 < q) (hle : frontierLevel I e + q ≤ h),
      let level := frontierLevel I e + q
      let first : H × H :=
        (subtreeRoot P I pp xs fillers (level - 1) (2 * (e.val / 2 ^ level)),
          subtreeRoot P I pp xs fillers (level - 1) (2 * (e.val / 2 ^ level) + 1))
      findAboveFrontier P I pp xs fillers e ys auth = some (q, first, second) ∧
        first ≠ second ∧
        P.nodeHash pp ⟨level, Nat.lt_succ_of_le hle⟩
            ⟨e.val / 2 ^ level, (ancestor_legal e level hle).2⟩ first.1 first.2 =
          P.nodeHash pp ⟨level, Nat.lt_succ_of_le hle⟩
            ⟨e.val / 2 ^ level, (ancestor_legal e level hle).2⟩ second.1 second.2 := by
  have hf := frontierLevel_isInactiveFrontier I e he
  have hz : frontierLevel I e ≤ h := hf.height_le
  have hidx : e.val / 2 ^ frontierLevel I e / 2 ^ (h - frontierLevel I e) = 0 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hz, Nat.div_eq_of_lt e.isLt]
  obtain ⟨q, second, hfind, hq, hqle, hne', hhash⟩ := findCollision_oriented_sound
    (fun i => subtreeRoot P I pp xs fillers (frontierLevel I e) i)
    (fun j i => node P I pp fillers (frontierLevel I e + j) i) (h - frontierLevel I e)
    (e.val / 2 ^ frontierLevel I e) (openingFrontierDigest P I pp e ys auth)
    ((List.ofFn auth).drop (frontierLevel I e)) (by simp)
    (by
      rw [hidx, ← subtreeRoot_shift, Nat.add_sub_cancel' hz]
      exact climb_above_frontier P I pp xs fillers e he ys auth hroot)
    (by
      rw [subtreeRoot_isInactiveFrontier P I pp xs fillers _ _ hf]
      exact Ne.symm hne)
  have hle : frontierLevel I e + q ≤ h := by omega
  have hchildren : honestChildren (fun i => subtreeRoot P I pp xs fillers (frontierLevel I e) i)
      (fun j i => node P I pp fillers (frontierLevel I e + j) i) q
      (e.val / 2 ^ frontierLevel I e / 2 ^ q) =
      (subtreeRoot P I pp xs fillers (frontierLevel I e + q - 1)
          (2 * (e.val / 2 ^ (frontierLevel I e + q))),
        subtreeRoot P I pp xs fillers (frontierLevel I e + q - 1)
          (2 * (e.val / 2 ^ (frontierLevel I e + q)) + 1)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    simp only [honestChildren, Nat.succ_sub_one, ← subtreeRoot_shift]
    rfl
  rw [hchildren, Nat.div_div_eq_div_mul, ← pow_add,
    node_above_frontier P I pp fillers e _ (by omega) hle,
    node_above_frontier P I pp fillers e _ (by omega) hle] at hhash
  rw [hchildren] at hfind hne'
  exact ⟨q, second, hq, hle, hfind, hne', hhash⟩

/-! ## A preimage of the filler -/

/-- The two digests hashed last below the frontier node when the opening `(ys, auth)` is climbed
from epoch `e`, in left-to-right order: the digest reached one level below, and the path entry
beside it. It is the input of the pair hash at the frontier node when `0 < frontierLevel I e`
(`openingFrontierDigest_eq_nodeHash`). When the frontier node is a leaf no pair is hashed below
it, and the value has no meaning. -/
@[expose] def openingFrontierPair (e : Fin (2 ^ h)) (ys : Fin v → H) (auth : Fin h → H) : H × H :=
  let below := climb (P.nodeExtension pp) e.val (P.leafHash pp e ys)
    ((List.ofFn auth).take (frontierLevel I e - 1))
  let sibling := (List.ofFn auth)[frontierLevel I e - 1]?.getD below
  if e.val / 2 ^ (frontierLevel I e - 1) % 2 = 0 then (below, sibling) else (sibling, below)

/-- At an inactive epoch whose frontier node is above the leaves, the digest an opening reaches at
the frontier node is the pair hash of `openingFrontierPair` at that node. -/
theorem openingFrontierDigest_eq_nodeHash (e : Fin (2 ^ h)) (he : ¬ Epoch.IsActive I e)
    (hz : 0 < frontierLevel I e) (ys : Fin v → H) (auth : Fin h → H) :
    openingFrontierDigest P I pp e ys auth =
      P.nodeHash pp (frontierOf I e he).val.1 (frontierOf I e he).val.2
        (openingFrontierPair P I pp e ys auth).1 (openingFrontierPair P I pp e ys auth).2 := by
  have hle : frontierLevel I e ≤ h := (frontierLevel_isInactiveFrontier I e he).height_le
  rw [← HashInstance.nodeExtension_fin]
  change _ = P.nodeExtension pp (frontierLevel I e) (e.val / 2 ^ frontierLevel I e) _ _
  unfold openingFrontierDigest openingFrontierPair
  generalize frontierLevel I e = z at hz hle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  have hk : k < (List.ofFn auth).length := by simpa using hle
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, List.take_add_one,
    List.getElem?_eq_getElem hk, Option.toList_some, Option.getD_some, climb_concat,
    List.length_take, Nat.min_eq_left hk.le]
  split <;> rfl

/-- What it means for `raw` to be a preimage of the filler at the frontier node of the inactive
epoch `e`: an endpoint vector whose leaf hash is the filler when the node is a leaf, and a pair
whose hash at the node is the filler when it is above the leaves. -/
@[expose] def IsFrontierPreimage (fillers : Fillers I H) (e : Fin (2 ^ h))
    (he : ¬ Epoch.IsActive I e) : (Fin v → H) ⊕ (H × H) → Prop
  | .inl vector =>
    frontierLevel I e = 0 ∧ P.leafHash pp e vector = fillers (frontierOf I e he)
  | .inr pair =>
    0 < frontierLevel I e ∧
      P.nodeHash pp (frontierOf I e he).val.1 (frontierOf I e he).val.2 pair.1 pair.2 =
        fillers (frontierOf I e he)

/-- The preimage of the filler that an opening at the inactive epoch `e` exhibits when its digest
at the frontier node equals the filler: the endpoint vector when the node is a leaf, and
`openingFrontierPair` otherwise. The result is `none` when the digest differs from the filler. -/
@[expose] def openingFrontierPreimage [DecidableEq H] (fillers : Fillers I H) (e : Fin (2 ^ h))
    (he : ¬ Epoch.IsActive I e) (ys : Fin v → H) (auth : Fin h → H) :
    Option ((Fin v → H) ⊕ (H × H)) :=
  if openingFrontierDigest P I pp e ys auth = fillers (frontierOf I e he) then
    some (if frontierLevel I e = 0 then .inl ys else .inr (openingFrontierPair P I pp e ys auth))
  else none

/-- Every input that `openingFrontierPreimage` returns is a preimage of the filler. -/
theorem openingFrontierPreimage_sound [DecidableEq H] (fillers : Fillers I H) (e : Fin (2 ^ h))
    (he : ¬ Epoch.IsActive I e) (ys : Fin v → H) (auth : Fin h → H)
    (raw : (Fin v → H) ⊕ (H × H))
    (hraw : openingFrontierPreimage P I pp fillers e he ys auth = some raw) :
    IsFrontierPreimage P I pp fillers e he raw := by
  unfold openingFrontierPreimage at hraw
  split at hraw
  next hd =>
    obtain rfl := Option.some.inj hraw
    by_cases hz : frontierLevel I e = 0
    · simp only [hz, ↓reduceIte]
      rw [openingFrontierDigest, hz, List.take_zero] at hd
      exact ⟨hz, hd⟩
    · simp only [hz, ↓reduceIte]
      exact ⟨Nat.pos_of_ne_zero hz,
        (openingFrontierDigest_eq_nodeHash P I pp e he (Nat.pos_of_ne_zero hz) ys auth).symm.trans
          hd⟩
  next => simp at hraw

end GXMSS.Interval.MerkleWitnesses
