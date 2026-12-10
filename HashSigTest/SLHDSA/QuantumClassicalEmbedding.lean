/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.ClassicalWindow
public import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.QuantumStrongUnforgeability
public import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.StrongUnforgeability
import HashSig.SLHDSA.SHAKE128s.Bridge.Wire.QueryBudget

/-!
# Classical adversaries in the quantum SHAKE-128s game

`QuantumGame.boundedEmbedding` applies the concrete quantum benchmark `slhDsa_qrom_sufCma_27`
to a classical adversary that satisfies only the two syntactic query caps. The direct
classical bound `slhDsa_sufCma_le` gives a smaller bound under the same hypotheses.
-/

public section

open OracleComp SignatureAlg
open scoped ENNReal

namespace SLHDSA.SHAKE128s

-- The quantum benchmark holds for every classical adversary with the two caps.
example (a : Game.Adversary FIPS205.Answer (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (hashCap : ∀ pk, IsQueryBoundP (a.main pk)
      (IsHashQuery (hs := RandomOracleModel.HashSpec Bytes FIPS205.Answer)
        (M := Message) (S := Option Bytes)) q)
    (signCap : ∀ pk, IsQueryBoundP (a.main pk)
      (IsSignQuery (hs := RandomOracleModel.HashSpec Bytes FIPS205.Answer)
        (M := Message) (S := Option Bytes)) s)
    (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64) :
    (Game.securityGame FIPS205.scheme).advantage () a < (1 : ℝ≥0∞) / 2 ^ 27 := by
  rw [← QuantumGame.advantage_boundedEmbedding]
  exact slhDsa_qrom_sufCma_27 (E := Quantum.QReg.of Unit) _
    (fun pk => QuantumGame.within_boundedEmbedding a (hashCap pk) (signCap pk)) hq hs

-- Under the same hypotheses the classical theorem gives `2⁻⁶²`.
example (a : Game.Adversary FIPS205.Answer (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (hashCap : ∀ pk, IsQueryBoundP (a.main pk)
      (IsHashQuery (hs := RandomOracleModel.HashSpec Bytes FIPS205.Answer)
        (M := Message) (S := Option Bytes)) q)
    (signCap : ∀ pk, IsQueryBoundP (a.main pk)
      (IsSignQuery (hs := RandomOracleModel.HashSpec Bytes FIPS205.Answer)
        (M := Message) (S := Option Bytes)) s)
    (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64) :
    (Game.securityGame FIPS205.scheme).advantage () a < (1 : ℝ≥0∞) / 2 ^ 62 := by
  have bounds := Game.almostSure_bounds FIPS205.scheme a (fun pk => ⟨hashCap pk, signCap pk⟩)
    (fun pk forgery => Bridge.isTotalQueryBound_FIPS205_verify pk forgery.message forgery.signature)
  refine (slhDsa_sufCma_le a _ (bounds.1 hs) bounds.2).trans_lt ?_
  by_cases low : q + s + Bridge.verifierCap < 569
  · rw [jointWorkBound_of_lt_569 low]
    exact (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp (by norm_num)
  have work : q + s + Bridge.verifierCap ≤ 2 ^ 48 + 2 ^ 64 + 3929 := by
    rw [Bridge.verifierCap_eq]
    omega
  have high : q + s + Bridge.verifierCap < 2 ^ 127 := work.trans_lt (by norm_num)
  refine (jointWorkBound_lt_of_middle (Nat.le_of_not_gt low) high).trans_le ?_
  calc
    _ ≤ ((2 ^ 48 + 2 ^ 64 + 3929 : ℕ) : ℝ≥0∞) / 2 ^ 127 := by gcongr
    _ ≤ _ := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num

end SLHDSA.SHAKE128s
