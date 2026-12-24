/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.TTransformBound

/-!
# An instance of the OW-PCVA bound for the T transform

A scheme and an adversary that satisfy the hypotheses of `TTransform.OW_PCVA_Advantage_le` with a
bound below one. The scheme is correct and `1 / 4`-spread. The adversary makes one validity query
and guesses `true`, so the bound is `1 / 4` for the query plus `1 / 2` for the reduction. The
second term is the advantage of the named reduction at this adversary: the scheme hides nothing, so
a bound by the best OW-CPA advantage would be at least one.
-/

public section

open OracleComp OracleSpec ENNReal

namespace FujisakiOkamotoTTransformTest

/-- Encryption of a bit as itself beside a uniform pad of four values. The public key `false`, which
key generation never outputs, drops the pad. -/
@[expose, simps]
def padPKE : AsymmEncAlg.ExplicitCoins ProbComp Bool Bool Unit (Fin 4) (Bool × Fin 4) where
  keygen := pure (true, ())
  encrypt pk msg r := (msg, if pk then r else 0)
  decrypt _ c := some c.1

lemma padPKE_deltaCorrect : padPKE.deltaCorrect 0 := by
  simp [AsymmEncAlg.ExplicitCoins.deltaCorrect]

/-- The bound fails at the key `false`, so this needs `gammaSpread` to range over generated keys. -/
lemma padPKE_gammaSpread : padPKE.gammaSpread (1 / 4) := by
  rintro ks hks msg ⟨m, c⟩
  obtain rfl : ks = (true, ()) := by simpa using hks
  by_cases h : msg = m <;> simp [h, Finset.filter_eq']

example : Pr{let r ← $ᵗ Fin 4}[padPKE.encrypt false true r = (true, 0)] = 1 := by
  simp [ENNReal.div_self]

/-- The T transform of `padPKE`. -/
abbrev padTT := TTransform (m := OracleComp (TTransform.oracleSpec Bool (Fin 4))) padPKE

/-- Ask whether the challenge message under another pad is valid, then guess `true`. -/
@[expose]
def shiftAdv : OW_PCVA_Adversary padTT := fun _ c => do
  let _ ← (OW_PCVA_oracleSpec padTT).query (.inr (.inr (c.1, c.2 + 1)))
  return true

lemma shiftAdv_queries : TTransform.OW_PCVA_Adversary.MakesAtMostQueries shiftAdv 0 0 1 := by
  intro pk c
  simp [shiftAdv]

/-- The reduction guesses `true` whatever the challenge, so it wins half of the time. -/
lemma OW_CPA_Advantage_owCpaReduction_shiftAdv :
    padPKE.OW_CPA_Advantage (TTransform.owCpaReduction padPKE 0 0 shiftAdv) = 2⁻¹ := by
  rw [TTransform.OW_CPA_Advantage_owCpaReduction]
  simp [TTransform.simRun, TTransform.simImpl, shiftAdv, prEvent_bind_of_discrete,
    MeasureTheory.lintegral_fintype, ENNReal.mul_inv_cancel]

/-- The bound of HHK17, Theorem 3.1, is `3 / 4` for this adversary: `1 / 4` for its validity query
and `1 / 2` for the reduction. -/
example : OW_PCVA_Advantage TTransform.runtime shiftAdv ≤ 3 / 4 := by
  refine (TTransform.OW_PCVA_Advantage_le padPKE 0 0 1 shiftAdv shiftAdv_queries
    padPKE_deltaCorrect padPKE_gammaSpread).trans_eq ?_
  rw [OW_CPA_Advantage_owCpaReduction_shiftAdv, ← ENNReal.toReal_eq_toReal_iff' (by simp)
    (by finiteness), ENNReal.toReal_add (by simp) (by simp)]
  norm_num

end FujisakiOkamotoTTransformTest
