/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.QuantumStrongUnforgeability

/-!
# Quantum gate budget for SHAKE-128s

The closed-form QROM bound `slhDsa_qrom_sufCma_le_closed` is below one half up to the named
direct query cap `qromHalfSuccessQueryCap`, about `2 ^ 61.46` calls.

* `slhDsa_qrom_sufCma_lt_half` states the half-success bound under that query cap.
* `slhDsa_qrom_sufCma_lt_half_of_gate_budget` restates the cap as a gate budget: at least
  `2035014` gates per direct hash call and at most `6458115787070335784871420` gates in total,
  the modeled half-success AES-128 key-search work at maximum depth `2 ^ 96`.

A call is one use of the game's XOR oracle. A Grover phase step writes and then erases a
hash with two calls. The per-call charge is a hypothesis of the cost model.
-/

public section

open Quantum
open scoped ENNReal

namespace SLHDSA.SHAKE128s

/-- A sufficient direct query cap, rounded down, at which the closed-form QROM bound is below
one half for at most `2 ^ 64` signing attempts. See `slhDsa_qrom_sufCma_lt_half`. -/
abbrev qromHalfSuccessQueryCap : ℕ := 3_173_500_000_000_000_000

/-- The strong-forgery advantage is below one half for adversaries making at most
`qromHalfSuccessQueryCap` classical or coherent direct hash calls and at most `2 ^ 64`
classical signing attempts.
Each classical block of the adversary proves `QuantumGame.Fits B`: every direct hash input
has at most `B` bytes at every possible oracle and signing reply, including replies the
honest signer never returns. A program that hashes a signing reply, or data derived from
one, without first bounding its length is therefore outside the theorem. Checking the
reply length before hashing restores a finite window. -/
theorem slhDsa_qrom_sufCma_lt_half {B : ℕ} {E : QReg}
    (adv : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (adv.main pk).Within q s) (hq : q ≤ qromHalfSuccessQueryCap) (hs : s ≤ 2 ^ 64) :
    QuantumGame.advantage adv < (1 : ℝ≥0∞) / 2 := by
  let reserve : ℝ := 5 * (qromHalfSuccessQueryCap : ℝ) / 2 ^ 128
  let rate : ℝ := 2 * (20732504062 / 2 ^ 168) + 5 * (qromHalfSuccessQueryCap : ℝ) / 2 ^ 219
  let fors := (Real.sqrt reserve + ((qromHalfSuccessQueryCap : ℝ) * Real.sqrt 12 + 1) *
      Real.sqrt rate) ^ 2 + (2 / 2 ^ 60 + reserve)
  have reserveRoot : Real.sqrt reserve ≤ 216 / 10 ^ 12 :=
    Real.sqrt_le_iff.mpr (by norm_num [reserve, qromHalfSuccessQueryCap])
  have rateRoot : Real.sqrt rate ≤ 105275 / 10 ^ 25 :=
    Real.sqrt_le_iff.mpr (by norm_num [rate, qromHalfSuccessQueryCap])
  have twelveRoot : Real.sqrt 12 ≤ 346411 / 10 ^ 5 := Real.sqrt_le_iff.mpr (by norm_num)
  have coverage : ENNReal.ofReal fors ≤ 13395 / 10 ^ 6 := by
    have estimate : fors ≤ 13395 / 10 ^ 6 := by
      calc
        _ ≤ (216 / 10 ^ 12 + ((qromHalfSuccessQueryCap : ℝ) * (346411 / 10 ^ 5) + 1) *
            (105275 / 10 ^ 25)) ^ 2 + (2 / 2 ^ 60 + reserve) := by
          dsimp [fors]
          gcongr
        _ ≤ _ := by norm_num [reserve, qromHalfSuccessQueryCap]
    simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal estimate
  have direct : 2 * (qromHalfSuccessQueryCap : ℝ≥0∞) / 2 ^ 64 ≤ 344072 / 10 ^ 6 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [qromHalfSuccessQueryCap]
  let verify := (Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128
  have verifier : verify ^ (2⁻¹ : ℝ) ≤ 1 / 2 ^ 48 := by
    refine (ENNReal.rpow_inv_le_iff two_pos).2 ?_
    rw [ENNReal.rpow_ofNat]
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [verify, Bridge.verifierCap_eq]
  have residual :
      (13395 / 10 ^ 6 + (1 / 2 ^ 48 + 344072 / 10 ^ 6) ^ (2 : ℕ) + verify +
        (((2 ^ 64 : ℕ) : ℝ≥0∞) + 1) / 2 ^ 128 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 36302 / 10 ^ 5 := by
    refine (ENNReal.rpow_inv_le_iff two_pos).2 ?_
    rw [ENNReal.rpow_ofNat]
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    repeat first
    | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    | rw [ENNReal.toReal_pow]
    norm_num [verify, Bridge.verifierCap_eq]
  have bound := slhDsa_qrom_sufCma_le_closed adv (fun pk => (cap pk).mono hq hs) le_rfl
  dsimp only at bound
  refine bound.trans_lt ?_
  calc
    _ ≤ (36302 / 10 ^ 5 + 344072 / 10 ^ 6 : ℝ≥0∞) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
      refine add_le_add (pow_le_pow_left' (add_le_add ?_ direct) 2) le_rfl
      refine (ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans residual
      exact add_le_add (add_le_add (add_le_add coverage
        (pow_le_pow_left' (add_le_add verifier direct) 2)) le_rfl) le_rfl
    _ < _ := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      repeat first
      | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      | rw [ENNReal.toReal_pow]
      norm_num

/-- The strong-forgery advantage is below one half at a budget of `6458115787070335784871420`
gates if each direct hash call is charged at least `2035014` gates. The adversary has syntactic
caps of `q` classical or coherent direct hash calls and `2 ^ 64` classical signing attempts.
The gate charge is a hypothesis of the model.

The budget, about `2 ^ 82.42` gates, is the modeled work of a unique-key Grover search with
success probability one half against AES-128 at maximum depth `2 ^ 96`. It equals
`891510 * 7244019458077122842`. The first factor is the gate count, measurements included, of
the cheaper of the two AES-128 Grover oracles for two plaintext–ciphertext pairs (in-place
MixColumns, depth `2815`; Jaques, Naehrig, Roetteler and Virdia, arXiv:1910.01700, Table 8).
The second is `⌈(π * 2 ^ 64 / 4 - 1) / 2⌉`: the iteration count `(arcsin √p / θ - 1) / 2` of
§3.4 of that paper, rounded up, at success probability `p = 1 / 2` with `θ` taken as `2⁻⁶⁴`.
At this depth one search over the whole key space fits, so the inner parallelization of §2.3
splits the key space into a single part. A charge of `2035014` gates
per call is the least at which this budget does not pay for `qromHalfSuccessQueryCap + 1`
calls.

Each classical block of the adversary proves `QuantumGame.Fits B`: every direct hash input
has at most `B` bytes at every possible oracle and signing reply, including replies the
honest signer never returns. A program that hashes a signing reply, or data derived from
one, without first bounding its length is therefore outside the theorem. Checking the
reply length before hashing restores a finite window. -/
theorem slhDsa_qrom_sufCma_lt_half_of_gate_budget {B : ℕ} {E : QReg}
    (adv : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s g G : ℕ}
    (cap : ∀ pk, (adv.main pk).Within q s) (hs : s ≤ 2 ^ 64) (hg : 2035014 ≤ g)
    (charged : g * q ≤ G) (gates : G ≤ 6458115787070335784871420) :
    QuantumGame.advantage adv < (1 : ℝ≥0∞) / 2 := by
  refine slhDsa_qrom_sufCma_lt_half adv cap ?_ hs
  by_contra! h
  have exceeds : 6458115787070335784871420 < 2035014 * (qromHalfSuccessQueryCap + 1) := by
    norm_num [qromHalfSuccessQueryCap]
  exact (exceeds.trans_le ((Nat.mul_le_mul hg h).trans (charged.trans gates))).false

end SLHDSA.SHAKE128s
