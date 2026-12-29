/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Chain
public import VCVio.Algorithms.IndexedChain.Witnesses

/-!
# Collisions and preimages on the chains of generalized XMSS

The chain searches of `VCVio.Algorithms.IndexedChain` applied to the chains of a hash instance,
whose step at position `j` hashes under the chain tweak of position `j`
(`HashInstance.chainStep`).

* `HashInstance.findChainCollision` runs two chains from two starts and returns the first offset
  at which their values differ and their next values agree. Its result gives a collision of the
  hash under a chain tweak (`HashInstance.findChainCollision_hash_sound`), and two distinct starts
  with the same endpoint always give a result (`HashInstance.findChainCollision_isSome`).
* `HashInstance.findChainCut` compares a value at position `s` with a chain from an earlier
  position `t`: either the chain reaches the value at `s`, and the search returns the chain's value
  one step before, a preimage of the value under the step into position `s`
  (`HashInstance.findChainCut_preimage_sound`), or the two chains merge after `s`, which gives a
  collision (`HashInstance.findChainCut_hash_sound`). Equal endpoints always give one of the two
  (`HashInstance.findChainCut_isSome`).
-/

public section

namespace GXMSS.HashInstance

variable {PP T X H : Type} {h w v : ℕ}

/-- The first offset `d < n` at which the chains of epoch `e` and label `i` from position `k`,
started at `x` and at `y`, have different values and the same next value. -/
@[expose] def findChainCollision [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (k n : ℕ) (x y : H) : Option (Fin n) :=
  VCVio.Algorithms.IndexedChain.findMerge (P.chainStep pp e i) k n x y

/-- At the offset returned by `findChainCollision` the two chains differ, and one step later they
agree. -/
theorem findChainCollision_sound [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (k n : ℕ) (x y : H) {d : Fin n}
    (hd : P.findChainCollision pp e i k n x y = some d) :
    P.chain pp e i k d x ≠ P.chain pp e i k d y ∧
      P.chain pp e i k (d.val + 1) x = P.chain pp e i k (d.val + 1) y :=
  VCVio.Algorithms.IndexedChain.findMerge_sound _ k n x y hd

/-- Two distinct starts whose chains agree after `n` steps give a result. -/
theorem findChainCollision_isSome [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (k n : ℕ) (x y : H)
    (hne : x ≠ y) (heq : P.chain pp e i k n x = P.chain pp e i k n y) :
    (P.findChainCollision pp e i k n x y).isSome :=
  VCVio.Algorithms.IndexedChain.findMerge_isSome _ k n x y hne heq

/-- The step at the offset returned by `findChainCollision` is a position of the chain: past the
last position a step is the identity, so two different values cannot merge there. -/
theorem findChainCollision_lt [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (k n : ℕ) (x y : H) {d : Fin n}
    (hd : P.findChainCollision pp e i k n x y = some d) : k + d.val < 2 ^ w - 1 := by
  obtain ⟨hne, heq⟩ := P.findChainCollision_sound pp e i k n x y hd
  by_contra hlt
  apply hne
  have hstep : ∀ z, P.chain pp e i k (d.val + 1) z = P.chain pp e i k d z := fun z => by
    rw [HashInstance.chain, VCVio.Algorithms.IndexedChain.chain_succ, ← HashInstance.chain,
      HashInstance.chainStep, dite_eq_right hlt]
  rwa [hstep, hstep] at heq

/-- The offset returned by `findChainCollision` gives a collision of the hash under the chain tweak
of position `k + d`: the two chain values there, as hash inputs. -/
theorem findChainCollision_hash_sound [DecidableEq H]
    (P : HashInstance PP T X H h w v) (pp : PP) (e : Fin (2 ^ h)) (i : Fin v)
    (k n : ℕ) (x y : H) {d : Fin n} (hd : P.findChainCollision pp e i k n x y = some d) :
    P.thf.IsCollision pp
      ⟨P.chainTweak (e, i, ⟨k + d.val, P.findChainCollision_lt pp e i k n x y hd⟩),
        P.digestInput (P.chain pp e i k d x), P.digestInput (P.chain pp e i k d y)⟩ := by
  obtain ⟨hne, heq⟩ := P.findChainCollision_sound pp e i k n x y hd
  have hlt := P.findChainCollision_lt pp e i k n x y hd
  apply P.thf.isCollision_of_embedding pp _ _ hne
  simpa only [P.chain_succ pp e i k d x (by omega),
    P.chain_succ pp e i k d y (by omega)] using heq

/-- Compare `x`, a value at position `s`, with the chain from `y` at an earlier position `t`. If
the chain reaches `x` at position `s`, return its value one step before. Otherwise return the
first offset at which the chains from `x` at `s` and from the chain's value at `s` merge, within
`b - s` steps, or nothing if they do not. The search is meant for `t < s ≤ b`. -/
@[expose] def findChainCut [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (t s b : ℕ) (x y : H) :
    Option (H ⊕ Fin (b - s)) :=
  VCVio.Algorithms.IndexedChain.findCut (P.chainStep pp e i) t s b x y

/-- `findChainCut` unfolded: the preimage when the chain reaches `x`, and otherwise the result of
`findChainCollision` from position `s`. -/
theorem findChainCut_eq [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (t s b : ℕ) (x y : H) :
    P.findChainCut pp e i t s b x y =
      if P.chain pp e i t (s - t) y = x then
        some (.inl (P.chain pp e i t (s - t - 1) y))
      else
        (P.findChainCollision pp e i s (b - s) x (P.chain pp e i t (s - t) y)).map Sum.inr :=
  rfl

/-- A value returned in the first branch of `findChainCut` is a preimage of `x` under the step at
position `j`, the step into position `s = j + 1`. -/
theorem findChainCut_preimage_sound [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (t s b : ℕ) (x y u : H) (hts : t < s)
    (j : Fin (2 ^ w - 1)) (hj : j.val + 1 = s)
    (hu : P.findChainCut pp e i t s b x y = some (.inl u)) :
    (HashInstance.thf P).eval pp (P.chainTweak (e, i, j)) (P.digestInput u) = x := by
  have h := VCVio.Algorithms.IndexedChain.findCut_preimage_sound _ t s b x y u hts hu
  rw [show s - 1 = j.val by omega, P.chainStep_of_lt pp e i j u j.isLt] at h
  exact h

/-- An offset returned in the second branch of `findChainCut` is the result of
`findChainCollision` from position `s`, with `x` as the first start. -/
theorem findChainCut_collision_sound [DecidableEq H]
    (P : HashInstance PP T X H h w v) (pp : PP) (e : Fin (2 ^ h)) (i : Fin v)
    (t s b : ℕ) (x y : H) {d : Fin (b - s)}
    (hd : P.findChainCut pp e i t s b x y = some (.inr d)) :
    P.findChainCollision pp e i s (b - s) x (P.chain pp e i t (s - t) y) = some d :=
  VCVio.Algorithms.IndexedChain.findCut_merge_sound _ t s b x y hd

/-- If the chain from `x` at `s` and the chain from `y` at `t` reach the same value at `b`, with
`t < s ≤ b`, `findChainCut` returns a result. -/
theorem findChainCut_isSome [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (t s b : ℕ) (x y : H)
    (hts : t < s) (hsb : s ≤ b)
    (heq : P.chain pp e i s (b - s) x = P.chain pp e i t (b - t) y) :
    (P.findChainCut pp e i t s b x y).isSome :=
  VCVio.Algorithms.IndexedChain.findCut_isSome _ t s b x y hts hsb heq

/-- An offset returned in the second branch of `findChainCut` gives a collision of the hash under
the chain tweak of position `s + d`. -/
theorem findChainCut_hash_sound [DecidableEq H]
    (P : HashInstance PP T X H h w v) (pp : PP) (e : Fin (2 ^ h)) (i : Fin v)
    (t s b : ℕ) (x y : H) {d : Fin (b - s)}
    (hd : P.findChainCut pp e i t s b x y = some (.inr d)) :
    P.thf.IsCollision pp
      ⟨P.chainTweak (e, i, ⟨s + d.val, P.findChainCollision_lt pp e i s (b - s) x _
          (P.findChainCut_collision_sound pp e i t s b x y hd)⟩),
        P.digestInput (P.chain pp e i s d x),
        P.digestInput (P.chain pp e i s d (P.chain pp e i t (s - t) y))⟩ :=
  P.findChainCollision_hash_sound pp e i s (b - s) x _
    (P.findChainCut_collision_sound pp e i t s b x y hd)

/-- For digits `t < s`, chains from `u` at `s` and from `z` at `t` with the same endpoint make
`findChainCut` up to the last position return a result. -/
theorem findChainCut_isSome_of_lt [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (t s : Fin (2 ^ w)) (hts : t < s) (u z : H)
    (heq : P.chain pp e i s (2 ^ w - 1 - s) u = P.chain pp e i t (2 ^ w - 1 - t) z) :
    (P.findChainCut pp e i t s (2 ^ w - 1) u z).isSome :=
  P.findChainCut_isSome pp e i t s (2 ^ w - 1) u z hts (by have := s.isLt; omega) heq

end GXMSS.HashInstance
