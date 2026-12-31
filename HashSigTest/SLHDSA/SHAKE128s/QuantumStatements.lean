/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.QuantumStrongUnforgeability
import HashSig.SLHDSA.SHAKE128s.Quantum.ClassicalWindow
import HashSig.SLHDSA.SHAKE128s.Quantum.Runtime.Observer

/-!
# The QROM bound, classical embedding and evaluator

The statements below fix the hypotheses, named reductions and numerical conclusions
independently of the proof modules.
-/

namespace SLHDSA.SHAKE128s

open Quantum
open scoped ENNReal

recall slhDsa_qrom_sufCma_le_closed {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    let reserve : ℝ := 5 * (q : ℝ) / 2 ^ 128
    let fors := (Real.sqrt reserve + ((q : ℝ) * Real.sqrt 12 + 1) *
      Real.sqrt (2 * (20732504062 / 2 ^ 168) + 5 * (q : ℝ) / 2 ^ 219)) ^ 2 +
        (2 / 2 ^ 60 + reserve)
    let queryRoot := 2 * (q : ℝ≥0∞) / 2 ^ 64
    let verify := (3824 : ℝ≥0∞) / 2 ^ 128
    QuantumGame.advantage a ≤
      ((ENNReal.ofReal fors + (verify ^ (2⁻¹ : ℝ) + queryRoot) ^ (2 : ℕ) +
          verify + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) + queryRoot) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞))

end SLHDSA.SHAKE128s

namespace SLHDSA.SHAKE128s.QuantumGame

open OracleComp OracleSpec
open scoped ENNReal

recall advantage_boundedEmbedding
    (a : Game.Adversary FIPS205.Answer (PublicKeyCore FIPS205.core)) :
    advantage (boundedEmbedding a) = (Game.securityGame FIPS205.scheme).advantage () a

end SLHDSA.SHAKE128s.QuantumGame

namespace SLHDSA.SHAKE128s.QuantumGame.Runtime

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal

variable {B : ℕ} {E : QReg}
attribute [local instance] answerXorGroup

recall advantage_eq_qromEvalDist₂ (adv : Adversary B E (SLHDSA.PublicKeyCore FIPS205.core)) :
    letI : MeasurableSpace Result := ⊤
    advantage adv = qromEvalDist₂ .instruments (compile FIPS205.scheme adv) adv.initial
      {z | Game.Wins z.1}

end SLHDSA.SHAKE128s.QuantumGame.Runtime
