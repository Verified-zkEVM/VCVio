/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.Schemes.PointerChainPuzzle.LeanSealHiding

/-!
# The hiding theorem for leanSeal: checks

Checks of the byte-level hiding theorem through its public API:

* every theorem of the byte-level hiding development depends on the standard axioms only;
* the corollary under `Valid` at the parameters of the round table of leanSeal's security notes
  (`n = 3` chains of `m = 2` steps) with leanSeal's default link width `b = 24`, the parameter
  check discharged by `decide`: an adversary within `12` online rounds has hiding advantage at most
  `2 (Q_on / 2^192 + Q_pre / 2^320 + ((Q_pre + Q_on) (16 + 2 Q_enc) + (16 + 2 Q_enc)²) / 2^256
  + Q_enc² / 2^129 + Adv^PRF)`.

No declaration of this module enumerates a type when the module is loaded.
-/

public section

open OracleComp OracleSpec TimeLockPuzzle PRFScheme PointerChainPuzzle PointerChainPuzzle.LeanSeal
  PointerChainPuzzle.LeanSeal.Envelope
open scoped ENNReal

namespace VCVioTest.PointerChainPuzzle.LeanSealHiding

/-! ## Axioms -/

-- `#print axioms` of the byte-level hiding theorems: the standard axioms only.

/--
info: 'PointerChainPuzzle.LeanSeal.hidingAdvantage_byteScheme_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hidingAdvantage_byteScheme_eq

/--
info: 'PointerChainPuzzle.LeanSeal.hidingAdvantage_byteScheme_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hidingAdvantage_byteScheme_le

/--
info: 'PointerChainPuzzle.LeanSeal.hidingSecureAgainst_byteScheme' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hidingSecureAgainst_byteScheme

/--
info: 'PointerChainPuzzle.LeanSeal.cappedHidingAdvantage_byteScheme_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cappedHidingAdvantage_byteScheme_le

/--
info: 'PointerChainPuzzle.LeanSeal.hidingAdvantage_byteScheme_le_of_valid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hidingAdvantage_byteScheme_le_of_valid

/--
info: 'PointerChainPuzzle.LeanSeal.hidingSecureAgainst_byteScheme_of_valid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hidingSecureAgainst_byteScheme_of_valid

/--
info: 'PointerChainPuzzle.LeanSeal.cappedHidingAdvantage_byteScheme_le_of_valid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cappedHidingAdvantage_byteScheme_le_of_valid

/-! ## The round table of leanSeal's security notes, with 24-byte links -/

/-- Three chains of two steps with 24-byte links pass leanSeal's parameter check. -/
theorem valid_24_3_2 : Valid 24 3 2 := by decide

/-- **The hiding theorem at `n = 3`, `m = 2`, `b = 24`**, through the corollary under `Valid`:
the key is derived in round `13` and the solver uses `16` answers, so an adversary within `12`
online rounds has hiding advantage at most
`2 (Q_on / 2^192 + Q_pre / 2^320 + ((Q_pre + Q_on) (16 + 2 Q_enc) + (16 + 2 Q_enc)²) / 2^256
+ Q_enc² / 2^129 + Adv^PRF)`. -/
theorem hidingAdvantage_byteScheme_24_3_2_le
    {adv : HidingAdversary byteSpec (Puzzle 24 3) Plaintext ByteArray} {Qpre Qon qEnc : ℕ}
    (hadv : adv.IsQueryBound Qpre (12, Qon)) (henc : adv.MakesAtMostQueries qEnc) :
    hidingAdvantage (byteScheme 24 3 2) (byteEnvelope 24 3 2) plaintextLength adv ≤
      2 * ((Qon : ℝ≥0∞) / 2 ^ 192 + Qpre / 2 ^ 320 +
        ((Qpre + Qon) * (16 + 2 * qEnc) + (16 + 2 * qEnc : ℝ≥0∞) ^ 2) / 2 ^ 256 +
        (qEnc : ℝ≥0∞) ^ 2 / 2 ^ 129 +
        prfAdvantage (hmacPRF.multiKey (Fin (2 * qEnc)))
          (byteHidingDistinguisher valid_24_3_2.le_32 valid_24_3_2.lt_two_pow_32 2 qEnc adv)) := by
  have hP : solvePoints 3 2 = 16 := rfl
  have hK : keyRound 3 2 - 1 = 12 := rfl
  have h := hidingAdvantage_byteScheme_le_of_valid valid_24_3_2 (hK ▸ hadv) henc
  simpa [hP] using h

/--
info: 'VCVioTest.PointerChainPuzzle.LeanSealHiding.hidingAdvantage_byteScheme_24_3_2_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hidingAdvantage_byteScheme_24_3_2_le

end VCVioTest.PointerChainPuzzle.LeanSealHiding

/-! ## Hiding theorem statements -/

namespace PointerChainPuzzle.LeanSeal

variable {b n : ℕ}

recall hidingAdvantage_byteScheme_eq (hb : b ≤ 32) (hn : n < 2 ^ 32) (m : ℕ) [NeZero n]
    (adv : HidingAdversary byteSpec (Puzzle b n) Plaintext ByteArray) :
    hidingAdvantage (byteScheme b n m) (byteEnvelope b n m) plaintextLength adv =
      hidingAdvantage (typedSealScheme b n m) (typedSealDEM b n m) plaintextLength
        ((sealEncoding hb hn).adaptHidingAdversary adv)

recall hidingAdvantage_byteScheme_le (hb : b ≤ 32) (hn : n < 2 ^ 32) (m : ℕ) [NeZero n]
    {adv : HidingAdversary byteSpec (Puzzle b n) Plaintext ByteArray} {Qpre Qon qEnc : ℕ}
    (hadv : adv.IsQueryBound Qpre (keyRound n m - 1, Qon)) (henc : adv.MakesAtMostQueries qEnc) :
    hidingAdvantage (byteScheme b n m) (byteEnvelope b n m) plaintextLength adv ≤
      2 * ((if 2 ≤ n then (Qon : ℝ≥0∞) / 2 ^ (8 * b) else 0) + Qpre / 2 ^ (128 + 8 * b) +
        ((Qpre + Qon) * (solvePoints n m + 2 * qEnc) +
            ((solvePoints n m + 2 * qEnc : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ 256 +
        (qEnc : ℝ≥0∞) ^ 2 / 2 ^ 129 +
        prfAdvantage (hmacPRF.multiKey (Fin (2 * qEnc)))
          (byteHidingDistinguisher hb hn m qEnc adv))

recall hidingSecureAgainst_byteScheme (hb : b ≤ 32) (hn : n < 2 ^ 32) (m : ℕ) [NeZero n]
    (Qpre Qon qEnc : ℕ) {ε : ℝ≥0∞}
    (Admissible : HidingAdversary byteSpec (Puzzle b n) Plaintext ByteArray → Prop)
    (PRFAdmissible : PRFScheme.PRFAdversary (Fin (2 * qEnc) × ByteArray) (Bytes 32) → Prop)
    (hreduce : ∀ adv, Admissible adv → adv.IsQueryBound Qpre (keyRound n m - 1, Qon) →
      adv.MakesAtMostQueries qEnc → PRFAdmissible (byteHidingDistinguisher hb hn m qEnc adv))
    (hε : ∀ D, PRFAdmissible D → prfAdvantage (hmacPRF.multiKey (Fin (2 * qEnc))) D ≤ ε) :
    HidingSecureAgainst Admissible (byteScheme b n m) (byteEnvelope b n m) plaintextLength Qpre
      (keyRound n m - 1, Qon) qEnc
      (2 * ((if 2 ≤ n then (Qon : ℝ≥0∞) / 2 ^ (8 * b) else 0) + Qpre / 2 ^ (128 + 8 * b) +
        ((Qpre + Qon) * (solvePoints n m + 2 * qEnc) +
            ((solvePoints n m + 2 * qEnc : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ 256 +
        (qEnc : ℝ≥0∞) ^ 2 / 2 ^ 129 + ε))

recall cappedHidingAdvantage_byteScheme_le (hb : b ≤ 32) (hn : n < 2 ^ 32) (m : ℕ) [NeZero n]
    {adv : HidingAdversary byteSpec (Puzzle b n) Plaintext ByteArray} {Qpre Qon : ℕ} (qEnc : ℕ)
    (hadv : adv.IsQueryBound Qpre (keyRound n m - 1, Qon)) :
    (byteScheme b n m).cappedHidingAdvantage (byteEnvelope b n m) plaintextLength qEnc adv ≤
      2 * ((if 2 ≤ n then (Qon : ℝ≥0∞) / 2 ^ (8 * b) else 0) + Qpre / 2 ^ (128 + 8 * b) +
        ((Qpre + Qon) * (solvePoints n m + 2 * qEnc) +
            ((solvePoints n m + 2 * qEnc : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ 256 +
        (qEnc : ℝ≥0∞) ^ 2 / 2 ^ 129 +
        prfAdvantage (hmacPRF.multiKey (Fin (2 * qEnc)))
          (byteHidingDistinguisher hb hn m qEnc (adv.capChallenges plaintextLength qEnc)))

recall hidingAdvantage_byteScheme_le_of_valid {m : ℕ} [NeZero n] (hv : Valid b n m)
    {adv : HidingAdversary byteSpec (Puzzle b n) Plaintext ByteArray} {Qpre Qon qEnc : ℕ}
    (hadv : adv.IsQueryBound Qpre (keyRound n m - 1, Qon)) (henc : adv.MakesAtMostQueries qEnc) :
    hidingAdvantage (byteScheme b n m) (byteEnvelope b n m) plaintextLength adv ≤
      2 * ((if 2 ≤ n then (Qon : ℝ≥0∞) / 2 ^ (8 * b) else 0) + Qpre / 2 ^ (128 + 8 * b) +
        ((Qpre + Qon) * (solvePoints n m + 2 * qEnc) +
            ((solvePoints n m + 2 * qEnc : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ 256 +
        (qEnc : ℝ≥0∞) ^ 2 / 2 ^ 129 +
        prfAdvantage (hmacPRF.multiKey (Fin (2 * qEnc)))
          (byteHidingDistinguisher hv.le_32 hv.lt_two_pow_32 m qEnc adv))

recall hidingSecureAgainst_byteScheme_of_valid {m : ℕ} [NeZero n] (hv : Valid b n m)
    (Qpre Qon qEnc : ℕ) {ε : ℝ≥0∞}
    (Admissible : HidingAdversary byteSpec (Puzzle b n) Plaintext ByteArray → Prop)
    (PRFAdmissible : PRFScheme.PRFAdversary (Fin (2 * qEnc) × ByteArray) (Bytes 32) → Prop)
    (hreduce : ∀ adv, Admissible adv → adv.IsQueryBound Qpre (keyRound n m - 1, Qon) →
      adv.MakesAtMostQueries qEnc →
        PRFAdmissible (byteHidingDistinguisher hv.le_32 hv.lt_two_pow_32 m qEnc adv))
    (hε : ∀ D, PRFAdmissible D → prfAdvantage (hmacPRF.multiKey (Fin (2 * qEnc))) D ≤ ε) :
    HidingSecureAgainst Admissible (byteScheme b n m) (byteEnvelope b n m) plaintextLength Qpre
      (keyRound n m - 1, Qon) qEnc
      (2 * ((if 2 ≤ n then (Qon : ℝ≥0∞) / 2 ^ (8 * b) else 0) + Qpre / 2 ^ (128 + 8 * b) +
        ((Qpre + Qon) * (solvePoints n m + 2 * qEnc) +
            ((solvePoints n m + 2 * qEnc : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ 256 +
        (qEnc : ℝ≥0∞) ^ 2 / 2 ^ 129 + ε))

recall cappedHidingAdvantage_byteScheme_le_of_valid {m : ℕ} [NeZero n] (hv : Valid b n m)
    {adv : HidingAdversary byteSpec (Puzzle b n) Plaintext ByteArray} {Qpre Qon : ℕ} (qEnc : ℕ)
    (hadv : adv.IsQueryBound Qpre (keyRound n m - 1, Qon)) :
    (byteScheme b n m).cappedHidingAdvantage (byteEnvelope b n m) plaintextLength qEnc adv ≤
      2 * ((if 2 ≤ n then (Qon : ℝ≥0∞) / 2 ^ (8 * b) else 0) + Qpre / 2 ^ (128 + 8 * b) +
        ((Qpre + Qon) * (solvePoints n m + 2 * qEnc) +
            ((solvePoints n m + 2 * qEnc : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ 256 +
        (qEnc : ℝ≥0∞) ^ 2 / 2 ^ 129 +
        prfAdvantage (hmacPRF.multiKey (Fin (2 * qEnc)))
          (byteHidingDistinguisher hv.le_32 hv.lt_two_pow_32 m qEnc
            (adv.capChallenges plaintextLength qEnc)))

end PointerChainPuzzle.LeanSeal
