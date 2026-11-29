/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.HashInstance
public import VCVio.Algorithms.IndexedChain.Basic

/-!
# Hash chains

Construction 2 of ePrint 2025/055: the chain of length `s` from start `k` hashes at the paper's
steps `k + 1` through `k + s`, which are positions `k` through `k + s - 1` of
`VCVio.Algorithms.IndexedChain.chain`.
-/

public section

namespace GXMSS

variable {PP T X H : Type} {h w v : ℕ}

namespace HashInstance

/-- The chain step at position `j`, counted from zero: the hash under the chain tweak of `j` for
`j < 2 ^ w - 1`, and the identity past the last position. The paper numbers the same step
`j + 1`. -/
@[expose] def chainStep (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (j : ℕ) (x : H) : H :=
  if hj : j < 2 ^ w - 1 then
    (HashInstance.thf P).eval pp (P.chainTweak (e, i, ⟨j, hj⟩)) (P.digestInput x)
  else x

/-- Within the chain's positions, `chainStep` is the hash under the chain tweak. -/
theorem chainStep_of_lt (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (j : ℕ) (x : H) (hj : j < 2 ^ w - 1) :
    P.chainStep pp e i j x =
    (HashInstance.thf P).eval pp (P.chainTweak (e, i, ⟨j, hj⟩)) (P.digestInput x) := by
  simp [chainStep, hj]

/-- Construction 2's chain at public seed, epoch, chain label, start and length: `s` steps of
`chainStep` from position `k`. The paper defines it for `k + s ≤ 2 ^ w - 1`; here steps past
position `2 ^ w - 1` leave the value unchanged. -/
@[expose] def chain (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (k s : ℕ) (x : H) : H :=
  VCVio.Algorithms.IndexedChain.chain (P.chainStep pp e i) k s x

/-- A zero-length common-hash chain preserves the input. -/
@[simp] theorem chain_zero (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (k : ℕ) (x : H) : P.chain pp e i k 0 x = x := by
  rfl

/-- Every bounded successor hashes at the paper's positive position `k+s+1`. -/
theorem chain_succ (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (k s : ℕ) (x : H) (hs : k + s + 1 ≤ 2 ^ w - 1) :
    P.chain pp e i k (s + 1) x = (HashInstance.thf P).eval pp
      (P.chainTweak (e, i, ⟨k + s, by omega⟩)) (P.digestInput (P.chain pp e i k s x)) := by
  rw [chain, VCVio.Algorithms.IndexedChain.chain_succ, chainStep_of_lt _ _ _ _ _ _ (by omega)]
  rfl

/-- Composition of the total chain operation requires no address-bound premise. -/
theorem chain_add (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (k s t : ℕ) (x : H) :
    P.chain pp e i k (s + t) x = P.chain pp e i (k + s) t (P.chain pp e i k s x) :=
  VCVio.Algorithms.IndexedChain.chain_add _ _ _ _ _

/-- Lemma 2: complete a prefix of length `s` to the endpoint at `2^w-1`. -/
theorem chain_complete (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (s : ℕ) (x : H) (hs : s ≤ 2 ^ w - 1) :
    P.chain pp e i s (2 ^ w - 1 - s) (P.chain pp e i 0 s x) =
      P.chain pp e i 0 (2 ^ w - 1) x := by
  simpa [Nat.add_sub_of_le hs] using (P.chain_add pp e i 0 s (2 ^ w - 1 - s) x).symm

/-- An encoding digit carries the bound needed to complete its chain. -/
theorem chain_complete_digit (P : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (digit : Fin (2 ^ w)) (x : H) :
    P.chain pp e i digit (2 ^ w - 1 - digit.val) (P.chain pp e i 0 digit x) =
      P.chain pp e i 0 (2 ^ w - 1) x :=
  P.chain_complete pp e i digit x (by omega)

/-- The two hash instances agree at the same public seed on finite positions
visited by this span. -/
@[expose] def ChainHashAgreement (P Q : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (k s : ℕ) : Prop :=
  ∀ j : Fin (2 ^ w - 1), k ≤ j.val → j.val < k + s → ∀ x,
    (HashInstance.thf P).eval pp (P.chainTweak (e, i, j)) (P.digestInput x) =
      (HashInstance.thf Q).eval pp (Q.chainTweak (e, i, j)) (Q.digestInput x)

/-- A total chain depends only on hashes at its visited finite positions. -/
theorem chain_congr (P Q : HashInstance PP T X H h w v) (pp : PP)
    (e : Fin (2 ^ h)) (i : Fin v) (k s : ℕ) (x : H)
    (hagree : P.ChainHashAgreement Q pp e i k s) :
    P.chain pp e i k s x = Q.chain pp e i k s x := by
  apply VCVio.Algorithms.IndexedChain.chain_congr
  intro j hj hjs y
  by_cases hlegal : j < 2 ^ w - 1
  · rw [chainStep_of_lt _ _ _ _ _ _ hlegal, chainStep_of_lt _ _ _ _ _ _ hlegal]
    exact hagree ⟨j, hlegal⟩ hj hjs y
  · simp [chainStep, hlegal]

end HashInstance

end GXMSS
