/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.Schemes.PointerChainPuzzle.HidingTheorem

/-!
# Time-lock encryption with the pointer-chain puzzle: checks of the hiding theorem

Checks through the public API:

* the four hiding theorems depend on the standard axioms only;
* the hiding theorem with the paper's constants, for two chains of one step (`n = 2`, `m = 1`,
  so `P = 9`) with one-byte links (`b = 1`), over `S = Fin (2^256)`, `L = Fin (2^8)`,
  `Salt = Ctx = N = Fin (2^128)`, PRF keys `K = Fin 7` and a toy PRF, at a concrete adversary with
  no preprocessing, no round and one challenge query: its hiding advantage is at most
  `2 (11² / 2^256 + 1 / 2^129 + ε)`, with `ε` the PRF advantage of its distinguisher.

The answer types are sampled through `SampleableType.Fin`, so loading this module enumerates no
type.
-/

public section

open OracleComp OracleSpec PointerChainPuzzle PointerChainPuzzle.LeanSeal
  PointerChainPuzzle.LeanSeal.Envelope PRFScheme
open scoped ENNReal

namespace VCVioTest.PointerChainPuzzle.HidingTheorem

/-! ## Axioms -/

-- `#print axioms` of the four theorems: the standard axioms only.

/--
info: 'PointerChainPuzzle.hidingAdvantage_sealScheme_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hidingAdvantage_sealScheme_le

/--
info: 'PointerChainPuzzle.hidingAdvantage_sealScheme_le_paper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hidingAdvantage_sealScheme_le_paper

/--
info: 'PointerChainPuzzle.hidingSecureAgainst_sealScheme' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hidingSecureAgainst_sealScheme

/--
info: 'PointerChainPuzzle.cappedHidingAdvantage_sealScheme_le_paper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cappedHidingAdvantage_sealScheme_le_paper

/-! ## The paper's constants at a concrete adversary -/

/-- States are `Fin (2^256)`. -/
abbrev S := Fin (2 ^ 256)

/-- Links are one byte, `Fin (2^8)`. -/
abbrev L := Fin (2 ^ (8 * 1))

/-- Salts and contexts are `Fin (2^128)`. -/
abbrev Salt := Fin (2 ^ 128)

/-- Nonces are `Fin (2^128)`. -/
abbrev N := Fin (2 ^ 128)

/-- PRF keys are `Fin 7`. -/
abbrev K := Fin 7

/-- The oracles with subkeys at these parameters. -/
abbrev spec := sealSpec 2 S L Salt Salt N K

/-- A toy PRF: byte `i` of `eval k x` is `k + |x| + i`. -/
@[expose]
def toyPRF : PRFScheme K ByteArray (Bytes 32) where
  keygen := $ᵗ K
  eval k x := ⟨Vector.ofFn fun i => (k.val + x.size + i.val).toUInt8⟩

/-- The toy PRF draws its key uniformly. -/
theorem toyPRF_uniformKey : toyPRF.UniformKey :=
  rfl

/-- The initial accumulator of a context: the context itself, as a state. -/
def initAcc (ctx : Salt) : S := Fin.castLE (Nat.pow_le_pow_right (by decide) (by decide)) ctx

/-- The one-byte message `[1]`. -/
@[expose]
def msgA : Plaintext := ⟨⟨#[1]⟩, by decide⟩

/-- The one-byte message `[2]`. -/
@[expose]
def msgB : Plaintext := ⟨⟨#[2]⟩, by decide⟩

/-- No preprocessing; the online phase asks one challenge on `msgA` and `msgB`, submits no round,
and guesses whether the first byte of the ciphertext is even. -/
def hidingAdv : TimeLockPuzzle.HidingAdversary spec (Puzzle 2 S L Salt) Plaintext ByteArray where
  State := Unit
  preprocess := pure ()
  online _ _ := do
    let c ← liftM (((unifSpec + LeftOrRight.spec Plaintext ByteArray) + spec.batch).query
      (.inl (.inr (msgA, msgB))))
    return ((c.getD ByteArray.empty).data.toList.headD 0).toNat % 2 == 0

/-- The adversary makes no preprocessing query and no round; the challenge is free. -/
lemma hidingAdv_isQueryBound : hidingAdv.IsQueryBound 0 (keyRound 2 1 - 1, 0) :=
  ⟨OracleComp.isQueryBoundP_pure _ _ _, fun _ _ =>
    (isOnlineQueryBound_query_bind_inl_iff _ _ _).2 fun _ =>
    isOnlineQueryBound_pure _ _⟩

/-- The adversary makes one challenge query. -/
lemma hidingAdv_makesAtMostQueries : hidingAdv.MakesAtMostQueries 1 := by
  intro σ puzzle
  simp [hidingAdv]

variable {w : ℕ} (codec : FixedCodec N w) (encodePuzzle : Puzzle 2 S L Salt → ByteArray)

/-- **The hiding theorem with the paper's constants at small parameters.** With `P = 9`, `b = 1`,
no preprocessing query, no online point and one challenge query, `P' = 11` and the hiding
advantage of `hidingAdv` is at most `2 (11² / 2^256 + 1 / 2^129 + ε)`. -/
theorem hidingAdvantage_hidingAdv_le :
    TimeLockPuzzle.hidingAdvantage (sealScheme 2 1 id initAcc N K)
        (sealDEM toyPRF codec encodePuzzle) plaintextLength hidingAdv ≤
      2 * (11 ^ 2 / 2 ^ 256 + 1 / 2 ^ 129 +
        prfAdvantage (toyPRF.multiKey (Fin (2 * 1)))
          (hidingDistinguisher 1 codec encodePuzzle 1 id initAcc hidingAdv)) := by
  have h := hidingAdvantage_sealScheme_le_paper (m := 1) toyPRF codec encodePuzzle
    toyPRF_uniformKey id initAcc Function.injective_id (b := 1) (Fintype.card_fin _)
    (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _) hidingAdv_isQueryBound
    hidingAdv_makesAtMostQueries
  have hP : solvePoints 2 1 + 2 * 1 = 11 := rfl
  simpa [hP] using h

end VCVioTest.PointerChainPuzzle.HidingTheorem

/-! ## Hiding theorem statements -/

open TimeLockPuzzle

namespace PointerChainPuzzle

variable {n m : ℕ} {S L Salt Ctx N K : Type}

variable (prf : PRFScheme K ByteArray (Bytes 32)) {w : ℕ} (codec : FixedCodec N w)
  (encodePuzzle : Puzzle n S L Salt → ByteArray)

variable [NeZero n] [AddCommGroup L] [DecidableEq S] [DecidableEq L] [DecidableEq Salt]
  [DecidableEq Ctx] [DecidableEq N] [SampleableType S] [SampleableType Salt] [SampleableType L]
  [SampleableType N] [SampleableType K]

recall hidingAdvantage_sealScheme_le [Finite Ctx] [Fintype S] [Fintype L] [Fintype Salt]
    [Fintype N] (hprf : prf.UniformKey) (mkCtx : Salt → Ctx) (initAcc : Ctx → S)
    (hctx : Function.Injective mkCtx)
    {adv : HidingAdversary (sealSpec n S L Salt Ctx N K) (Puzzle n S L Salt) Plaintext ByteArray}
    {Qpre Qon qEnc : ℕ} (hadv : adv.IsQueryBound Qpre (keyRound n m - 1, Qon))
    (henc : adv.MakesAtMostQueries qEnc) :
    hidingAdvantage (sealScheme n m mkCtx initAcc N K) (sealDEM prf codec encodePuzzle)
        plaintextLength adv ≤
      2 * ((if 2 ≤ n then (Qon : ℝ≥0∞) / Fintype.card L else 0) +
        Qpre / (Fintype.card Salt * Fintype.card L) +
          ((Qpre + Qon) * (solvePoints n m + 1) + (solvePoints n m : ℝ≥0∞) ^ 2) /
            Fintype.card S +
          (qEnc : ℝ≥0∞) ^ 2 / (2 * Fintype.card N) +
          prfAdvantage (prf.multiKey (Fin (2 * qEnc)))
            (hidingDistinguisher m codec encodePuzzle qEnc mkCtx initAcc adv))

recall hidingAdvantage_sealScheme_le_paper [Finite Ctx] [Fintype S] [Fintype L] [Fintype Salt]
    [Fintype N] (hprf : prf.UniformKey) (mkCtx : Salt → Ctx) (initAcc : Ctx → S)
    (hctx : Function.Injective mkCtx) {b : ℕ} (hS : Fintype.card S = 2 ^ 256)
    (hL : Fintype.card L = 2 ^ (8 * b)) (hSalt : Fintype.card Salt = 2 ^ 128)
    (hN : Fintype.card N = 2 ^ 128)
    {adv : HidingAdversary (sealSpec n S L Salt Ctx N K) (Puzzle n S L Salt) Plaintext ByteArray}
    {Qpre Qon qEnc : ℕ} (hadv : adv.IsQueryBound Qpre (keyRound n m - 1, Qon))
    (henc : adv.MakesAtMostQueries qEnc) :
    hidingAdvantage (sealScheme n m mkCtx initAcc N K) (sealDEM prf codec encodePuzzle)
        plaintextLength adv ≤
      2 * ((if 2 ≤ n then (Qon : ℝ≥0∞) / 2 ^ (8 * b) else 0) + Qpre / 2 ^ (128 + 8 * b) +
        ((Qpre + Qon) * (solvePoints n m + 2 * qEnc) +
            ((solvePoints n m + 2 * qEnc : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ 256 +
        (qEnc : ℝ≥0∞) ^ 2 / 2 ^ 129 +
        prfAdvantage (prf.multiKey (Fin (2 * qEnc)))
          (hidingDistinguisher m codec encodePuzzle qEnc mkCtx initAcc adv))

recall hidingSecureAgainst_sealScheme [Finite Ctx] [Fintype S] [Fintype L] [Fintype Salt]
    [Fintype N] (hprf : prf.UniformKey) (mkCtx : Salt → Ctx) (initAcc : Ctx → S)
    (hctx : Function.Injective mkCtx) (Qpre Qon qEnc : ℕ) {ε : ℝ≥0∞}
    (Admissible :
      HidingAdversary (sealSpec n S L Salt Ctx N K) (Puzzle n S L Salt) Plaintext ByteArray → Prop)
    (PRFAdmissible : PRFAdversary (Fin (2 * qEnc) × ByteArray) (Bytes 32) → Prop)
    (hreduce : ∀ adv, Admissible adv → adv.IsQueryBound Qpre (keyRound n m - 1, Qon) →
      adv.MakesAtMostQueries qEnc →
        PRFAdmissible (hidingDistinguisher m codec encodePuzzle qEnc mkCtx initAcc adv))
    (hε : ∀ D, PRFAdmissible D → prfAdvantage (prf.multiKey (Fin (2 * qEnc))) D ≤ ε) :
    HidingSecureAgainst Admissible (sealScheme n m mkCtx initAcc N K)
      (sealDEM prf codec encodePuzzle) plaintextLength Qpre (keyRound n m - 1, Qon) qEnc
      (2 * ((if 2 ≤ n then (Qon : ℝ≥0∞) / Fintype.card L else 0) +
        Qpre / (Fintype.card Salt * Fintype.card L) +
          ((Qpre + Qon) * (solvePoints n m + 1) + (solvePoints n m : ℝ≥0∞) ^ 2) /
            Fintype.card S +
          (qEnc : ℝ≥0∞) ^ 2 / (2 * Fintype.card N) + ε))

recall cappedHidingAdvantage_sealScheme_le_paper [Finite Ctx] [Fintype S] [Fintype L]
    [Fintype Salt] [Fintype N] (hprf : prf.UniformKey) (mkCtx : Salt → Ctx) (initAcc : Ctx → S)
    (hctx : Function.Injective mkCtx) {b : ℕ} (hS : Fintype.card S = 2 ^ 256)
    (hL : Fintype.card L = 2 ^ (8 * b)) (hSalt : Fintype.card Salt = 2 ^ 128)
    (hN : Fintype.card N = 2 ^ 128)
    {adv : HidingAdversary (sealSpec n S L Salt Ctx N K) (Puzzle n S L Salt) Plaintext ByteArray}
    {Qpre Qon : ℕ} (qEnc : ℕ) (hadv : adv.IsQueryBound Qpre (keyRound n m - 1, Qon)) :
    (sealScheme n m mkCtx initAcc N K).cappedHidingAdvantage (sealDEM prf codec encodePuzzle)
        plaintextLength qEnc adv ≤
      2 * ((if 2 ≤ n then (Qon : ℝ≥0∞) / 2 ^ (8 * b) else 0) + Qpre / 2 ^ (128 + 8 * b) +
        ((Qpre + Qon) * (solvePoints n m + 2 * qEnc) +
            ((solvePoints n m + 2 * qEnc : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ 256 +
        (qEnc : ℝ≥0∞) ^ 2 / 2 ^ 129 +
        prfAdvantage (prf.multiKey (Fin (2 * qEnc)))
          (hidingDistinguisher m codec encodePuzzle qEnc mkCtx initAcc
            (adv.capChallenges plaintextLength qEnc)))

end PointerChainPuzzle
