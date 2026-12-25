/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Unforgeability
public import HashSigTest.GXMSS.ActiveSecurity
import all HashSigTest.GXMSS.ChainPrograms
import all HashSigTest.GXMSS.ChainHybrid

/-!
# Interval endpoint and exact coefficient controls

The singleton nonmaximum encoding reaches the complete interval endpoint through the actual
all-request adversary. Full-range height-three coefficients are 48/144 and relax to 64/256.
On an interior two-epoch interval the power-of-two bound exceeds the exact bound by two.
-/

public section
namespace GXMSS.IntervalUnforgeabilityProbe
open ENNReal GXMSS.IntervalMerkle GXMSS.Interval.Unforgeability
open SyncSignatureAlg

/-- The interval theorem applies to a singleton code with no two-codeword witness. -/
theorem singleton_endpoint :
    strongUnforgeableAdvantage (GXMSS.Interval.intervalScheme ActiveSecurityProbe.hash
      ActiveSecurityProbe.encoding 1 ActiveSecurityProbe.whole)
      ProbCompRuntime.probComp ActiveSecurityProbe.adversary ≤
      strongUnforgeabilityBound ActiveSecurityProbe.hash ActiveSecurityProbe.encoding 1 1
        ActiveSecurityProbe.whole (by decide) (by decide) ActiveSecurityProbe.adversary := by
  exact strong_unforgeability_reduction_bound _ _ 1 1 _ (by decide) (by decide)
    ActiveSecurityProbe.singleton_nonmaximum _ ActiveSecurityProbe.one_request

/-- Exact positive-position coefficients and their relaxed values remain distinct. -/
theorem full_coefficients :
    GXMSS.Interval.activeChainPositionCount (⊤ : NonemptyInterval (Fin (2 ^ 3))) 2 2 = 48 ∧
      GXMSS.Interval.activeChainPositionCount (⊤ : NonemptyInterval (Fin (2 ^ 3))) 2 2 *
        (2 ^ 2 - 1) = 144 ∧
      activeEpochCount (⊤ : NonemptyInterval (Fin (2 ^ 3))) * 2 * 2 ^ 2 = 64 ∧
      activeEpochCount (⊤ : NonemptyInterval (Fin (2 ^ 3))) * 2 * (2 ^ 2) ^ 2 = 256 := by decide

/-- `simp` evaluates the full-range count at height three; this fails if
`activeChainPositionCount_full` stops matching after `simp` normalises the `2 ^ 3` in the type of
`⊤`. -/
example :
    GXMSS.Interval.activeChainPositionCount (⊤ : NonemptyInterval (Fin (2 ^ 3))) 2 2 = 48 := by
  simp

/-- A proper interval includes both endpoints in the selector factor. -/
def interior : NonemptyInterval (Fin (2 ^ 3)) := ⟨(2, 5), by decide⟩

/-- Interior and height-zero intervals retain their exact inclusive lengths. -/
theorem endpoint_coefficients :
    GXMSS.Interval.activeChainPositionCount interior 2 2 = 24 ∧
      GXMSS.Interval.activeChainPositionCount interior 2 2 * (2 ^ 2 - 1) = 72 ∧
      activeEpochCount interior * 2 * 2 ^ 2 = 32 ∧
      activeEpochCount interior * 2 * (2 ^ 2) ^ 2 = 128 ∧
      GXMSS.Interval.activeChainPositionCount (⊤ : NonemptyInterval (Fin (2 ^ 0))) 2 2 = 6 := by
    decide

open OracleComp OracleSpec TweakableHash
open GXMSS.Interval.Reductions.Chain GXMSS.SplicedViewProbe GXMSS.FilteredViewProbe

/-- On four active epochs at width two the PRE coefficient rises from 24 to 32 and the
UD coefficient rises from 72 to 128. All eight other advantages cancel from the comparison. -/
private theorem interior_bound_gap {PP T X H M R : Type}
    [SampleableType H] [SampleableType R] [DecidableEq T] [DecidableEq X]
    [DecidableEq H] [DecidableEq M] [DecidableEq R] [DecidableEq (GXMSS.Signature R H 3 2)]
    (P : HashInstance PP T X H 3 2 2) (enc : IncomparableEncoding PP M R (Fin 8) 2 4)
    (K qs : ℕ) (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin 8) M
      (GXMSS.Signature R H 3 2)) :
    powerOfTwoStrongUnforgeabilityBound P enc K qs interior (by decide) (by decide) A =
      strongUnforgeabilityBound P enc K qs interior (by decide) (by decide) A +
        8 * SM_DT_PRE_Advantage
          (chainPreimageReduction P enc K interior (by decide) (by decide) A) +
        56 * SM_DT_UD_Advantage
          (chainUndetectabilityReduction P enc K interior (by decide) (by decide) A) := by
  unfold powerOfTwoStrongUnforgeabilityBound strongUnforgeabilityBound
  norm_num [GXMSS.Interval.activeChainPositionCount, activeEpochCount, interior]
  ring

private theorem one_step_ud :
    SM_DT_UD_Advantage (chainUndetectabilityReduction hash lowEncoding 1 middle
      (by decide) (by decide) adversary) = 0 := by
  let ud := chainUndetectabilityReduction hash lowEncoding 1 middle
    (by decide) (by decide) adversary
  have h (world : SM_DT_UD_World) : 𝒟[SM_DT_UD_Experiment world ud] =
      𝒟[(pure false : ProbComp Bool)] := by
    unfold SM_DT_UD_Experiment
    change 𝒟[(pure () : ProbComp Unit) >>= _] = _
    rw [pure_bind]
    let setup := (simulateQ (SM_DT_UD_oracles world (GXMSS.Reductions.chainUDProblem
      SplicedViewProbe.hash) ()) ud.pick).run ([], [])
    trans 𝒟[setup >>= fun _ => (pure false : ProbComp Bool)]
    · apply congrArg (fun p : ProbComp Bool => 𝒟[p])
      apply bind_congr
      intro st
      exact ChainProgramProbe.one_position_ud st.1
    · exact OracleComp.evalDist_bind_const _ _
  exact (congrArg₂ MeasureTheory.Measure.boolDist (h .real) (h .ideal)).trans
    (MeasureTheory.Measure.boolDist_self _)

private theorem two_unit_gap :
    powerOfTwoStrongUnforgeabilityBound hash lowEncoding 1 4 middle
        (by decide) (by decide) adversary =
      strongUnforgeabilityBound hash lowEncoding 1 4 middle
        (by decide) (by decide) adversary + 2 := by
  unfold powerOfTwoStrongUnforgeabilityBound strongUnforgeabilityBound
  rw [ChainHybridProbe.fixed_native_win, one_step_ud]
  norm_num [GXMSS.Interval.activeChainPositionCount, IntervalMerkle.activeEpochCount, middle]
  ring

private theorem relaxed_bound_strict :
    strongUnforgeabilityBound hash lowEncoding 1 4 middle
        (by decide) (by decide) adversary <
      powerOfTwoStrongUnforgeabilityBound hash lowEncoding 1 4 middle
        (by decide) (by decide) adversary := by
  rw [two_unit_gap]
  have hf : strongUnforgeabilityBound hash lowEncoding 1 4 middle
      (by decide) (by decide) adversary ≠ ⊤ := by
    unfold strongUnforgeabilityBound SM_DT_TCR_Advantage
      IncomparableEncoding.TargetCollisionResistance.advantage SM_DT_PRE_Advantage
      SM_DT_UD_Advantage
    simp [MeasureTheory.Measure.boolDist_ne_top, ENNReal.mul_ne_top]
  exact ENNReal.lt_add_right hf (by norm_num)

end GXMSS.IntervalUnforgeabilityProbe
