/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module
public import VCVio.CryptoFoundations.FujisakiOkamoto.Defs
public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.OneTime
public import VCVio.OracleComp.EvalDist.Sum

/-!
# OW-CPA is bounded by one-time IND-CPA

Let `pke` be an explicit-coins scheme over a finite message space `M`. An OW-CPA adversary yields a
one-time IND-CPA adversary `owToIndCpaReduction`. Its advantage bounds the OW-CPA advantage up to
the guessing term `1 / |M|`:
`OW_CPA_Advantage adv ≤ IND_CPA_OneTime_Advantage (owToIndCpaReduction adv) + 1 / |M|`.

The reduction chooses two independent uniform messages `m₀` and `x`. It challenges with `m₀` in the
`true` branch, where the experiment is exactly OW-CPA on `m₀` (the message `x` is discarded). In the
`false` branch it challenges with `x`, which is independent of `m₀`, so the adversary's guess equals
`m₀` with probability at most `1 / |M|`. The bound is the boolean distance of the two branches with
coefficient `1`, the normalization of `boolBias`/`boolDist` in
`ToMathlib/MeasureTheory/Measure/Bool.lean`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace AsymmEncAlg.ExplicitCoins

variable {M PK SK R C : Type} (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)

/-- A guess event on the output of `Z` against the independent point `x` has the probability that
`Z` outputs `x`. -/
theorem prEvent_guess_bridge {M : Type} [DecidableEq M] (Z : ProbComp M) (x : M) :
    prEvent (Z >>= fun g => (pure (decide (g = x) = true) : ProbComp Prop)) =
      Pr{let g ← Z}[g = x] := by
  rw [prEvent_bind_eq_tsum_prEvent]
  have h : ∀ g : M, prEvent (pure (decide (g = x) = true) : ProbComp Prop) =
      if g = x then 1 else 0 := fun g => by
    by_cases hg : g = x <;> simp [hg]
  simp only [h, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single x (fun g hg => ite_eq_right_iff.mpr (fun h => absurd h hg))]
  simp

/-- The probability that a uniform `x` equals the output of an independent `Z` is at most
`1 / |M|`. -/
theorem prEvent_guess_le {M : Type} [_root_.Fintype M] [SampleableType M] [DecidableEq M]
    (Z : ProbComp M) :
    prEvent (($ᵗ M : ProbComp M) >>= fun x => Z >>= fun g =>
      (pure (decide (g = x) = true) : ProbComp Prop)) ≤ 1 / (Fintype.card M : ℝ≥0∞) := by
  rw [prEvent_bind_eq_tsum_prEvent]
  simp only [prEvent_guess_bridge, SampleableType.prEvent_uniformSample_eq_singleton]
  rw [ENNReal.tsum_mul_left, OracleComp.tsum_prEvent_eq_one, mul_one, one_div]

section OWToIND

variable [SampleableType M] [SampleableType R] [DecidableEq M]

/-- The one-time IND-CPA adversary obtained from an OW-CPA adversary. It chooses the challenge
pair `(m₀, x)` of independent uniform messages and keeps `m₀` with the public key as its state.
It returns `true` exactly when the OW-CPA adversary recovers `m₀` from the challenge ciphertext. -/
@[expose]
def owToIndCpaReduction (adv : pke.OW_CPA_Adversary) :
    AsymmEncAlg.IND_CPA_OneTime_Adversary (pke.toAsymmEncAlg ProbCompRuntime.probComp) where
  State := PK × M
  chooseMessages pk := do
    let m₀ ← $ᵗ M
    let x ← $ᵗ M
    pure (m₀, x, (pk, m₀))
  distinguish st c := do
    let g ← simulateQ (pke.OW_CPA_queryImpl st.1) (adv st.1 c)
    pure (decide (g = st.2))

/-- The OW-CPA advantage is at most the one-time IND-CPA advantage of `owToIndCpaReduction` plus
`1 / |M|`. -/
theorem OW_CPA_Advantage_le_IND_CPA [Fintype M] (adv : pke.OW_CPA_Adversary) :
    pke.OW_CPA_Advantage adv ≤
      AsymmEncAlg.IND_CPA_OneTime_Advantage (pke.toAsymmEncAlg ProbCompRuntime.probComp)
        ProbCompRuntime.probComp (pke.owToIndCpaReduction adv) +
        1 / (Fintype.card M : ℝ≥0∞) := by
  -- The `true` branch is the OW-CPA experiment after discarding `x`.
  have hdis : 𝒟[AsymmEncAlg.IND_CPA_OneTime_Experiment (pke.owToIndCpaReduction adv) true] =
      𝒟[pke.OW_CPA_Experiment adv] := by
    simp only [AsymmEncAlg.IND_CPA_OneTime_Experiment, owToIndCpaReduction,
      AsymmEncAlg.ExplicitCoins.toAsymmEncAlg, OW_CPA_Experiment,
      ProbCompRuntime.probComp_liftProbComp, ↓reduceIte, monad_norm]
    refine evalDist_bind_congr _ _ _ fun ks => ?_
    refine evalDist_bind_congr _ _ _ fun m₀ => ?_
    change 𝒟[(($ᵗ M : ProbComp M) >>= fun _ => _ : ProbComp Bool)] = _
    convert OracleComp.evalDist_bind_const (β := Bool) ($ᵗ M : ProbComp M)
      (_ : ProbComp Bool) using 3
    rfl
  -- The `false` branch guesses the independent message `m₀` with probability at most `1 / |M|`.
  have hF : 𝒟[AsymmEncAlg.IND_CPA_OneTime_Experiment (pke.owToIndCpaReduction adv) false] {true}
      ≤ 1 / (Fintype.card M : ℝ≥0∞) := by
    rw [← prEvent_eq_evalDist_singleton]
    simp only [AsymmEncAlg.IND_CPA_OneTime_Experiment, owToIndCpaReduction,
      AsymmEncAlg.ExplicitCoins.toAsymmEncAlg, ProbCompRuntime.probComp_liftProbComp,
      ↓reduceIte, Bool.false_eq_true, monad_norm]
    rw [prEvent_bind_eq_tsum_prEvent]
    calc _ ≤ ∑' ks, Pr{let z ← pke.keygen}[z = ks] * (1 / (Fintype.card M : ℝ≥0∞)) := by
          gcongr with ks
          convert prEvent_guess_le
            (($ᵗ M : ProbComp M) >>= fun y => ($ᵗ R : ProbComp R) >>= fun r =>
              simulateQ (pke.OW_CPA_queryImpl ks.1) (adv ks.1 (pke.encrypt ks.1 y r))) using 2
          simp only [bind_assoc, Function.comp_apply]
      _ = (∑' ks, Pr{let z ← pke.keygen}[z = ks]) * (1 / (Fintype.card M : ℝ≥0∞)) :=
          ENNReal.tsum_mul_right
      _ = 1 / (Fintype.card M : ℝ≥0∞) := by rw [OracleComp.tsum_prEvent_eq_one, one_mul]
  rw [AsymmEncAlg.IND_CPA_OneTime_Advantage_eq_boolDist, OW_CPA_Advantage, ← hdis]
  calc 𝒟[AsymmEncAlg.IND_CPA_OneTime_Experiment (pke.owToIndCpaReduction adv) true] {true}
      ≤ 𝒟[AsymmEncAlg.IND_CPA_OneTime_Experiment (pke.owToIndCpaReduction adv) false] {true} +
          𝒟[AsymmEncAlg.IND_CPA_OneTime_Experiment (pke.owToIndCpaReduction adv) true].boolDist
            𝒟[AsymmEncAlg.IND_CPA_OneTime_Experiment (pke.owToIndCpaReduction adv) false] :=
        MeasureTheory.Measure.apply_true_le_add_boolDist _ _
    _ ≤ 1 / (Fintype.card M : ℝ≥0∞) +
          𝒟[AsymmEncAlg.IND_CPA_OneTime_Experiment (pke.owToIndCpaReduction adv) true].boolDist
            𝒟[AsymmEncAlg.IND_CPA_OneTime_Experiment (pke.owToIndCpaReduction adv) false] :=
        add_le_add hF le_rfl
    _ = _ := add_comm _ _

end OWToIND

end AsymmEncAlg.ExplicitCoins

end
