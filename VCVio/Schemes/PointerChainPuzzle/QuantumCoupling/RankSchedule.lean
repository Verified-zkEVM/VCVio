/-
Copyright (c) 2026 Quang Dao, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Alexander Hicks
-/

module
public import VCVio.Schemes.PointerChainPuzzle.QuantumCoupling.Programming

/-!
# Rank-cutoff raw oracle schedules

A prefix oracle programs only path responses received by the honest solver through a given
rank. It depends on the full raw words of that rank prefix, including every mask tail. The
complete programmed table differs from it only at inputs of later path values, even when
path inputs repeat.
-/

public section

open OracleSpec OracleComp Quantum

namespace PointerChainPuzzle.LeanSeal

variable {b n m B : ℕ}

section Schedule

variable [NeZero n]

/-- Program only the raw path responses received through rank `r`, with earlier writes taking
priority when path inputs repeat. Raw responses include every mask tail. -/
@[expose]
def prefixProgram (hb : b ≤ 32) (hB : hashInputBound b ≤ B)
    (salt : Bytes 16) (x : Bytes b) (z : Fin (n - 1) → Bytes b) (r : ℕ)
    (H : ByteArray.Bounded B → Bytes 32) (W : PathValue n m → Bytes 32) :
    ByteArray.Bounded B → Bytes 32 :=
  Equiv.tableLabelProgram (rawPathInput hb hB salt x z)
    (fun _ ↦ (Equiv.prodPUnit (Bytes 32) : Bytes 32 × Unit ≃ Bytes 32).symm)
    ((PathValue.order n m).filter fun v ↦ decide (v.rho ≤ r)) H W

/-- Encoded path inputs whose honest receipt rank exceeds `r`. -/
@[expose]
def futureRawPathInputs (hb : b ≤ 32) (hB : hashInputBound b ≤ B)
    (salt : Bytes 16) (x : Bytes b) (z : Fin (n - 1) → Bytes b)
    (W : PathValue n m → Bytes 32) (r : ℕ) : Set (ByteArray.Bounded B) :=
  {d | ∃ v : PathValue n m, r < v.rho ∧ d = rawPathInput hb hB salt x z v W}

/-- Agreement of raw words through rank `r` preserves every path input available in round
`r + 1`. The input is independent of the public commitment label. -/
theorem rawPathInput_eq_of_eq_on_rankPrefix (hb : b ≤ 32) (hB : hashInputBound b ≤ B)
    (salt : Bytes 16) (x : Bytes b) (z : Fin (n - 1) → Bytes b)
    {W W' : PathValue n m → Bytes 32} {r : ℕ} {v : PathValue n m}
    (hv : v.rho ≤ r + 1)
    (h : ∀ w ∈ PathValue.rankPrefix n m r, W w = W' w) :
    rawPathInput hb hB salt x z v W = rawPathInput hb hB salt x z v W' := by
  unfold rawPathInput pathWindowInput
  congr 1
  rw [pathInput_labelPuzzle m (ctx b n m) id salt x z (pathLabels hb W) (pathLabels hb W')]
  apply pathInput_eq_of_eq_on_rankPrefix _ hv
  intro w hw
  exact congrArg (fun a ↦ (splitPath hb w a).1) (h w hw)

/-- A rank-cutoff oracle depends only on full raw responses in its rank prefix. -/
theorem prefixProgram_eq_of_eq_on_rankPrefix (hb : b ≤ 32) (hB : hashInputBound b ≤ B)
    (salt : Bytes 16) (x : Bytes b) (z : Fin (n - 1) → Bytes b) (r : ℕ)
    (H : ByteArray.Bounded B → Bytes 32) {W W' : PathValue n m → Bytes 32}
    (h : ∀ v ∈ PathValue.rankPrefix n m r, W v = W' v) :
    prefixProgram hb hB salt x z r H W = prefixProgram hb hB salt x z r H W' := by
  unfold prefixProgram
  apply Equiv.tableLabelProgram_congr
  · intro v hv
    have hvr : v.rho ≤ r := by simpa using (List.mem_filter.mp hv).2
    exact rawPathInput_eq_of_eq_on_rankPrefix hb hB salt x z (hvr.trans (Nat.le_succ _)) h
  · intro v hv
    exact h v (by simpa using (List.mem_filter.mp hv).2)

/-- Complete and rank-cutoff programming agree outside the encoded future path inputs.
No distinctness or collision-freedom assumption is needed. -/
theorem programPath_eq_prefixProgram_of_avoids_future (hb : b ≤ 32)
    (hB : hashInputBound b ≤ B) (salt : Bytes 16) (x : Bytes b)
    (z : Fin (n - 1) → Bytes b) (r : ℕ)
    (H : ByteArray.Bounded B → Bytes 32) (W : PathValue n m → Bytes 32)
    (d : ByteArray.Bounded B) (hd : d ∉ futureRawPathInputs hb hB salt x z W r) :
    programPath hb hB salt x z H W d = prefixProgram hb hB salt x z r H W d := by
  apply Equiv.tableLabelProgram_filter_apply_of_avoids
  intro v _ hv he
  apply hd
  exact ⟨v, by simpa using hv, he.symm⟩

end Schedule

end PointerChainPuzzle.LeanSeal
