/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.CryptoFoundations.SymmEncAlg.INDCPA
public import VCVio.Schemes.CBC

/-! # CBC over a keyed permutation

Checks for `VCVio.Schemes.CBC`: the scheme evaluated on a small block type and on bit blocks,
chaining after unchaining, the security bound at its boundary lengths and at 128-bit blocks, and
the reason why the scheme is one-time, with an adversary of advantage `1` against two messages
under one key.
-/

public section

open OracleSpec OracleComp ENNReal MeasureTheory

namespace CBCTest

/-! ## Evaluation on a small block type

The blocks are `ZMod 5`, and the keyed permutation is `x ↦ swap₀₁ x + k`. Under the key
`(k, iv) = (2, 3)` the message `[1, 4, 0]` has the blocks `c₁ = swap₀₁ 4 + 2 = 1`,
`c₂ = swap₀₁ 0 + 2 = 3` and `c₃ = swap₀₁ 3 + 2 = 0`. The check fails if `CBC.chain` stops chaining
(for example `cᵢ = perm k mᵢ`), adds the chaining value after the permutation, or stops
computing under `decide`, and if `CBC.unchain` does not recover the message from these blocks. -/

/-- The keyed permutation of the evaluation check: swap `0` and `1`, then add the key. -/
def toyPerm (k : ZMod 5) : Equiv.Perm (ZMod 5) :=
  (Equiv.swap 0 1).trans (Equiv.addRight k)

example :
    ((CBC.scheme ($ᵗ (ZMod 5)) toyPerm 3).encrypt (2, 3) ⟨[1, 4, 0], rfl⟩).toList = [1, 3, 0] ∧
      ((CBC.scheme ($ᵗ (ZMod 5)) toyPerm 3).decrypt (2, 3) ⟨[1, 3, 0], rfl⟩).map
        List.Vector.toList = some [1, 4, 0] := by
  decide

/-! ## Evaluation on bit blocks

The blocks are `Fin 2 → ZMod 2`, whose addition is exclusive or, and the keyed permutation is
`x ↦ swap (0, 0) (1, 0) x + k`. Under the key `(k, iv) = ((0, 1), (1, 0))` the message
`[(1, 0), (0, 1)]` has the blocks `c₁ = swap (0, 0) + (0, 1) = (1, 1)` and
`c₂ = swap (1, 0) + (0, 1) = (0, 1)`. The check fails if `CBC.chain` stops chaining (then
`c₁ = (0, 1)`), adds the chaining value after the permutation (then `c₂ = (1, 1)`) or never
updates the chaining value (then `c₂ = (1, 0)`), if `CBC.unchain` does not recover the message
from these blocks, and if either stops computing under `decide` on this block type. -/

/-- The keyed permutation of the bit-block check: swap `(0, 0)` and `(1, 0)`, then add the key. -/
private def toyBitPerm (k : Fin 2 → ZMod 2) : Equiv.Perm (Fin 2 → ZMod 2) :=
  (Equiv.swap ![0, 0] ![1, 0]).trans (Equiv.addRight k)

example :
    ((CBC.scheme ($ᵗ (Fin 2 → ZMod 2)) toyBitPerm 2).encrypt (![0, 1], ![1, 0])
        ⟨[![1, 0], ![0, 1]], rfl⟩).toList = [![1, 1], ![0, 1]] ∧
      ((CBC.scheme ($ᵗ (Fin 2 → ZMod 2)) toyBitPerm 2).decrypt (![0, 1], ![1, 0])
        ⟨[![1, 1], ![0, 1]], rfl⟩).map List.Vector.toList = some [![1, 0], ![0, 1]] := by
  decide

/-! ## Chaining after unchaining

`CBC.chain_unchain_symm` states that every ciphertext is the encryption of its decryption. On
`ZMod 5` with `toyPerm 2` and chaining value `3`, the blocks `[0, 2, 4]` unchain to `[0, 1, 0]`
(`swap₀₁ (0 - 2) - 3 = 0`, `swap₀₁ (2 - 2) - 0 = 1`, `swap₀₁ (4 - 2) - 2 = 0`), and these chain
back to `[0, 2, 4]`. The check fails if `CBC.unchain` subtracts the initial chaining value from
every block instead of the previous ciphertext block (then the blocks unchain to `[0, 3, 4]`), if
`CBC.chain` adds the chaining value after the permutation (then the first block is `1`), and if
either stops computing under `decide`. -/

example :
    (CBC.unchain (toyPerm 2).symm 3 (⟨[0, 2, 4], rfl⟩ : List.Vector (ZMod 5) 3)).toList =
        [0, 1, 0] ∧
      (CBC.chain (toyPerm 2) 3
        (CBC.unchain (toyPerm 2).symm 3 (⟨[0, 2, 4], rfl⟩ : List.Vector (ZMod 5) 3))).toList =
        [0, 2, 4] := by
  decide

/-! ## The birthday term at its boundary lengths

For messages of zero or one block no block input can repeat an earlier one, and the bound is
twice the PRF advantage alone. The checks fail if the birthday term of
`CBC.IND_CPA_OneTime_Advantage_le` is not `0` at `n = 0` and at `n = 1` (for example
`n ^ 2 / (2 |B|)`). -/

example {K B : Type} [AddGroup B] [SampleableType B] [Fintype B] [DecidableEq B]
    {keygen : ProbComp K} {perm : K → Equiv.Perm B}
    (adv : (CBC.scheme keygen perm 0).toSymmEncAlg.IND_CPA_OneTime_Adversary) :
    SymmEncAlg.IND_CPA_OneTime_Advantage adv ≤
      2 * (CBC.forwardPRF keygen perm).prfAdvantage (CBC.prfReduction adv) := by
  simpa using CBC.IND_CPA_OneTime_Advantage_le adv

example {K B : Type} [AddGroup B] [SampleableType B] [Fintype B] [DecidableEq B]
    {keygen : ProbComp K} {perm : K → Equiv.Perm B}
    (adv : (CBC.scheme keygen perm 1).toSymmEncAlg.IND_CPA_OneTime_Adversary) :
    SymmEncAlg.IND_CPA_OneTime_Advantage adv ≤
      2 * (CBC.forwardPRF keygen perm).prfAdvantage (CBC.prfReduction adv) := by
  simpa using CBC.IND_CPA_OneTime_Advantage_le adv

/-! ## The bound at 128-bit blocks

With 128-bit blocks and `2 ^ 32` blocks per message, a PRF advantage at most `ε` gives a one-time
IND-CPA advantage at most `2 * (ε + 2 ^ (-65))`: the birthday term is
`2 ^ 31 (2 ^ 32 - 1) / 2 ^ 128 < 2 ^ 63 / 2 ^ 128`. The check fails if the birthday term of
`CBC.IND_CPA_OneTime_Advantage_le_two_pow` grows (for example to `n ^ 2 / 2 ^ b`) or if the
block size stops entering it as `2 ^ b`. -/

example {K : Type} {keygen : ProbComp K} {perm : K → Equiv.Perm (Fin 128 → ZMod 2)}
    (adv : (CBC.scheme keygen perm (2 ^ 32)).toSymmEncAlg.IND_CPA_OneTime_Adversary) {ε : ℝ≥0∞}
    (hε : (CBC.forwardPRF keygen perm).prfAdvantage (CBC.prfReduction adv) ≤ ε) :
    SymmEncAlg.IND_CPA_OneTime_Advantage adv ≤ 2 * (ε + (2 ^ 65)⁻¹) := by
  refine (CBC.IND_CPA_OneTime_Advantage_le_two_pow adv).trans ?_
  gcongr
  have h : ((2 ^ 32 * (2 ^ 32 - 1) / 2 : ℕ) : ℝ≥0∞) ≤ 2 ^ 63 := by
    exact_mod_cast (by norm_num : 2 ^ 32 * (2 ^ 32 - 1) / 2 ≤ 2 ^ 63)
  refine ENNReal.div_le_of_le_mul (h.trans_eq ?_)
  rw [show (128 : ℕ) = 65 + 63 by rfl, pow_add,
    ENNReal.inv_mul_cancel_left (by positivity) (by simp)]

/-! ## One key encrypts one message

Under one key, messages with the same first block have the same first ciphertext block, so two
ciphertexts under one key show whether their messages start with the same block. The scheme is
therefore secure for one message per key only. The check fails if the first ciphertext block
depends on later message blocks. -/

example {K B : Type} [AddGroup B] [SampleableType B] {keygen : ProbComp K}
    {perm : K → Equiv.Perm B} {n : ℕ} (key : K × B) (msg msg' : List.Vector B (n + 1))
    (h : msg.head = msg'.head) :
    ((CBC.scheme keygen perm (n + 1)).encrypt key msg).head =
      ((CBC.scheme keygen perm (n + 1)).encrypt key msg').head := by
  simp [CBC.scheme, CBC.chain, h]

/-! ## Two messages under one key

The adversary below plays the multi-message game `SymmEncAlg.IND_CPA_Advantage`. It asks for the
encryption of `m₀` under both branches, then for `m₀` or `m₁`, and guesses `true` when the two
first ciphertext blocks differ. Under one key the first ciphertext block is
`perm k (first message block + iv)`, so when `m₀` and `m₁` have different first blocks the two
blocks differ exactly when the hidden bit selects `m₁`, and the advantage is `1`. This is the
checked form of "secure for one message per key only". The check fails if the first ciphertext
block stops separating different first message blocks under one key (for example
`c₁ = perm k iv`, which gives advantage `0`). The adversary makes at most two challenge queries,
counted as the game counts them (`SymmEncAlg.IND_CPA_Adversary.MakesAtMostQueries`). That check
fails if the adversary makes a third challenge query. -/

/-- A two-query adversary against CBC in the multi-message game: it asks for the encryption of
`m₀` under both branches, then of `m₀` or `m₁`, and guesses `true` when the two first ciphertext
blocks differ. -/
private def firstBlockAdversary {K B : Type} [AddGroup B] [SampleableType B] [DecidableEq B]
    {keygen : ProbComp K} {perm : K → Equiv.Perm B} {n : ℕ} (m₀ m₁ : List.Vector B (n + 1)) :
    (CBC.scheme keygen perm (n + 1)).toSymmEncAlg.IND_CPA_Adversary := do
  let c₀ : Option (List.Vector B (n + 1)) ←
    (unifSpec + LeftOrRight.spec (List.Vector B (n + 1)) (List.Vector B (n + 1))).query
      (.inr (m₀, m₀))
  let c₁ : Option (List.Vector B (n + 1)) ←
    (unifSpec + LeftOrRight.spec (List.Vector B (n + 1)) (List.Vector B (n + 1))).query
      (.inr (m₀, m₁))
  return decide (c₀.map List.Vector.head ≠ c₁.map List.Vector.head)

example {K B : Type} [AddGroup B] [SampleableType B] [DecidableEq B] {keygen : ProbComp K}
    {perm : K → Equiv.Perm B} {n : ℕ} (m₀ m₁ : List.Vector B (n + 1)) (h : m₀.head ≠ m₁.head) :
    (CBC.scheme keygen perm (n + 1)).toSymmEncAlg.IND_CPA_Advantage ProbCompRuntime.probComp
      (fun _ => ()) (firstBlockAdversary m₀ m₁) = 1 := by
  have hgame : (CBC.scheme keygen perm (n + 1)).toSymmEncAlg.IND_CPA_Game
      ProbCompRuntime.probComp (fun _ => ()) (firstBlockAdversary m₀ m₁) =
      (do let _ ← $ᵗ Bool; let _ ← keygen; let _ ← $ᵗ B; pure true) := by
    simp only [SymmEncAlg.IND_CPA_Game, SymmEncAlg.IND_CPA_Experiment, firstBlockAdversary,
      ProbCompRuntime.probComp_liftProbComp]
    refine bind_congr fun b => ?_
    cases b <;> simp [CBC.scheme, CBC.chain, h]
  rw [SymmEncAlg.IND_CPA_Advantage, hgame, ProbCompRuntime.probComp_evalDist]
  simp [Measure.boolBias]

example {K B : Type} [AddGroup B] [SampleableType B] [DecidableEq B] {keygen : ProbComp K}
    {perm : K → Equiv.Perm B} {n : ℕ} (m₀ m₁ : List.Vector B (n + 1)) :
    (firstBlockAdversary (keygen := keygen) (perm := perm) m₀ m₁).MakesAtMostQueries 2 := by
  simp [SymmEncAlg.IND_CPA_Adversary.MakesAtMostQueries, firstBlockAdversary]

end CBCTest
