/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Chain
public import VCVio.Algorithms.IndexedChain.Witnesses
public import VCVio.CryptoFoundations.IncomparableEncoding.Code

/-!
# Collisions and preimages on the chains of generalized XMSS

The chain searches of `VCVio.Algorithms.IndexedChain` applied to the chains of a hash instance,
whose step at position `j` hashes under the chain tweak of position `j`.

* `HashInstance.findChainCollision` runs two chains from two starts and returns the first offset
  at which their values differ and their next values agree. Its result gives a collision of the
  hash under a chain tweak (`HashInstance.findChainCollision_hash_sound`), and two distinct starts
  with the same endpoint always give a result (`HashInstance.findChainCollision_isSome`).
* `HashInstance.findChainCut` compares a value at position `s` with a chain from an earlier
  position `t`: either the chain reaches the value at `s`, and the search returns the chain's value
  one step before, a preimage of the value under the hash at position `s`
  (`HashInstance.findChainCut_preimage_sound`), or the two chains merge after `s`, which gives a
  collision (`HashInstance.findChainCut_hash_sound`). Equal endpoints always give one of the two
  (`HashInstance.findChainCut_isSome`).
-/

public section

namespace GXMSS.HashInstance

variable {PP T X H : Type} {h w v : ℕ}

/-- The chain of a hash instance is the indexed chain of its single steps. -/
private theorem indexedChain_eq (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (k n : ℕ) (x : H) :
    VCVio.Algorithms.IndexedChain.chain (fun j y => P.chain pp e i j 1 y) k n x =
      P.chain pp e i k n x := by
  induction n with
  | zero => simp only [VCVio.Algorithms.IndexedChain.chain_zero, HashInstance.chain_zero]
  | succ n ih =>
    rw [VCVio.Algorithms.IndexedChain.chain_succ, ih,
      ← HashInstance.chain_add P pp e i k n 1 x]

/-- The first offset `d < n` at which the chains of epoch `e` and label `i` from position `k`,
started at `x` and at `y`, have different values and the same next value. -/
@[expose] def findChainCollision [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (k n : ℕ) (x y : H) : Option (Fin n) :=
  VCVio.Algorithms.IndexedChain.findMerge (fun j z => P.chain pp e i j 1 z) k n x y

/-- At the offset returned by `findChainCollision` the two chains differ, and one step later they
agree. -/
theorem findChainCollision_sound [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (k n : ℕ) (x y : H) {d : Fin n}
    (hd : P.findChainCollision pp e i k n x y = some d) :
    P.chain pp e i k d x ≠ P.chain pp e i k d y ∧
      P.chain pp e i k (d.val + 1) x = P.chain pp e i k (d.val + 1) y := by
  simpa only [indexedChain_eq] using VCVio.Algorithms.IndexedChain.findMerge_sound
    (fun j z => P.chain pp e i j 1 z) k n x y hd

/-- Two distinct starts whose chains agree after `n` steps give a result. -/
theorem findChainCollision_isSome [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (k n : ℕ) (x y : H)
    (hne : x ≠ y) (heq : P.chain pp e i k n x = P.chain pp e i k n y) :
    (P.findChainCollision pp e i k n x y).isSome := by
  apply VCVio.Algorithms.IndexedChain.findMerge_isSome
    (fun j z => P.chain pp e i j 1 z) k n x y hne
  simpa only [indexedChain_eq] using heq

/-- When the chain stays within its positions, the offset returned by `findChainCollision` gives
a collision of the hash under the chain tweak of position `k + d`: the two chain values there,
as hash inputs. -/
theorem findChainCollision_hash_sound [DecidableEq H]
    (P : HashInstance PP T X H h w v) (pp : PP) (e : Fin (2 ^ h)) (i : Fin v)
    (k n : ℕ) (x y : H) (hbound : k + n ≤ 2 ^ w - 1) {d : Fin n}
    (hd : P.findChainCollision pp e i k n x y = some d) :
    P.thf.IsCollision pp ⟨P.chainTweak (e, i, ⟨k + d.val, by omega⟩),
      P.digestInput (P.chain pp e i k d x), P.digestInput (P.chain pp e i k d y)⟩ := by
  obtain ⟨hne, heq⟩ := P.findChainCollision_sound pp e i k n x y hd
  apply P.thf.isCollision_of_embedding pp _ _ hne
  simpa only [P.chain_succ pp e i k d x (by omega),
    P.chain_succ pp e i k d y (by omega)] using heq

/-- Compare `x`, a value at position `s`, with the chain from `y` at an earlier position `t`. If
the chain reaches `x` at position `s`, return its value one step before; otherwise return the
offset at which the chains from `x` at `s` and from the chain's value at `s` first merge, within
`b - s` steps. -/
@[expose] def findChainCut [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (t s b : ℕ) (x y : H) :
    Option (H ⊕ Fin (b - s)) :=
  VCVio.Algorithms.IndexedChain.findCut (fun j z => P.chain pp e i j 1 z) t s b x y

/-- `findChainCut` unfolded: the preimage when the chain reaches `x`, and otherwise the result of
`findChainCollision` from position `s`. -/
theorem findChainCut_eq [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (t s b : ℕ) (x y : H) :
    P.findChainCut pp e i t s b x y =
      if P.chain pp e i t (s - t) y = x then
        some (.inl (P.chain pp e i t (s - t - 1) y))
      else
        (P.findChainCollision pp e i s (b - s) x (P.chain pp e i t (s - t) y)).map Sum.inr := by
  simp only [findChainCut, VCVio.Algorithms.IndexedChain.findCut, indexedChain_eq,
    findChainCollision]

/-- A value returned in the first branch of `findChainCut` is a preimage of `x` under the step into
position `s`: the hash under the chain tweak of position `s - 1`. -/
theorem findChainCut_preimage_sound [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (t s b : ℕ) (x y u : H)
    (hts : t < s) (hs : s ≤ 2 ^ w - 1)
    (hu : P.findChainCut pp e i t s b x y = some (.inl u)) :
    (HashInstance.thf P).eval pp (P.chainTweak (e, i, ⟨s - 1, by omega⟩))
      (P.digestInput u) = x := by
  have h := VCVio.Algorithms.IndexedChain.findCut_preimage_sound
    (fun j z => P.chain pp e i j 1 z) t s b x y u hts hu
  change P.chain pp e i (s - 1) 1 u = x at h
  rw [HashInstance.chain_succ P pp e i (s - 1) 0 u (by omega),
    HashInstance.chain_zero] at h
  simpa only [Nat.add_zero] using h

/-- An offset returned in the second branch of `findChainCut` is the result of
`findChainCollision` from position `s`, with `x` as the first start. -/
theorem findChainCut_collision_sound [DecidableEq H]
    (P : HashInstance PP T X H h w v) (pp : PP) (e : Fin (2 ^ h)) (i : Fin v)
    (t s b : ℕ) (x y : H) {d : Fin (b - s)}
    (hd : P.findChainCut pp e i t s b x y = some (.inr d)) :
    P.findChainCollision pp e i s (b - s) x (P.chain pp e i t (s - t) y) = some d := by
  simpa only [findChainCollision, indexedChain_eq] using
    VCVio.Algorithms.IndexedChain.findCut_merge_sound
    (fun j z => P.chain pp e i j 1 z) t s b x y hd

/-- If the chain from `x` at `s` and the chain from `y` at `t < s` reach the same value at `b`,
`findChainCut` returns a result. -/
theorem findChainCut_isSome [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (t s b : ℕ) (x y : H)
    (hts : t < s) (hsb : s ≤ b)
    (heq : P.chain pp e i s (b - s) x = P.chain pp e i t (b - t) y) :
    (P.findChainCut pp e i t s b x y).isSome := by
  apply VCVio.Algorithms.IndexedChain.findCut_isSome
    (fun j z => P.chain pp e i j 1 z) t s b x y hts hsb
  simpa only [indexedChain_eq] using heq

/-- An offset returned in the second branch of `findChainCut`, within the chain's positions, gives
a collision of the hash under the chain tweak of position `s + d`. -/
theorem findChainCut_hash_sound [DecidableEq H]
    (P : HashInstance PP T X H h w v) (pp : PP) (e : Fin (2 ^ h)) (i : Fin v)
    (t s b : ℕ) (x y : H) (hsb : s ≤ b) (hb : b ≤ 2 ^ w - 1)
    {d : Fin (b - s)} (hd : P.findChainCut pp e i t s b x y = some (.inr d)) :
    P.thf.IsCollision pp ⟨P.chainTweak (e, i, ⟨s + d.val, by omega⟩),
      P.digestInput (P.chain pp e i s d x),
      P.digestInput (P.chain pp e i s d (P.chain pp e i t (s - t) y))⟩ :=
  P.findChainCollision_hash_sound pp e i s (b - s) x _ (by omega)
    (P.findChainCut_collision_sound pp e i t s b x y hd)

/-- If the chains from `x` at `s` and from `y` at `t < s` have the same endpoint, `findChainCut`
up to the last position returns a result. -/
theorem findChainCut_isSome_at_max [DecidableEq H] (P : HashInstance PP T X H h w v)
    (pp : PP) (e : Fin (2 ^ h)) (i : Fin v) (t s : ℕ) (x y : H)
    (hts : t < s) (hs : s ≤ 2 ^ w - 1)
    (heq : P.chain pp e i s (2 ^ w - 1 - s) x =
      P.chain pp e i t (2 ^ w - 1 - t) y) :
    (P.findChainCut pp e i t s (2 ^ w - 1) x y).isSome :=
  P.findChainCut_isSome pp e i t s (2 ^ w - 1) x y hts hs heq

/-- For two codewords `x` and `y` with `y i < x i`, chains from `u` at `x i` and from `z` at
`y i` with the same endpoint make `findChainCut` return a result. -/
theorem findChainCut_isSome_of_lt [DecidableEq H]
    (P : HashInstance PP T X H h w v) (pp : PP) (e : Fin (2 ^ h))
    (x y : IncomparableEncoding.Codeword v (2 ^ w)) {i : Fin v}
    (hlt : (y i).val < (x i).val) (u z : H)
    (heq : P.chain pp e i (x i) (2 ^ w - 1 - (x i).val) u =
      P.chain pp e i (y i) (2 ^ w - 1 - (y i).val) z) :
    (P.findChainCut pp e i (y i) (x i) (2 ^ w - 1) u z).isSome := by
  apply P.findChainCut_isSome_at_max pp e i (y i) (x i) u z hlt _ heq
  have hb := (x i).isLt
  omega

end GXMSS.HashInstance
