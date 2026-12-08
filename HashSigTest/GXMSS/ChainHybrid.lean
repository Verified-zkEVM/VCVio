/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.ChainHybrid
public import HashSigTest.GXMSS.ChainPrograms
import all HashSig.GXMSS.Security.Interval.Reductions.ChainHybrid
import all HashSig.GXMSS.Security.Interval.Reductions.ChainPrograms
import HashSig.GXMSS.Security.Interval.Reductions.SplicedView
import HashSig.GXMSS.Security.Auxiliary.ChainSelection
import HashSigTest.GXMSS.SplicedView

/-!
# Native PRE fallback and unconditioned winning controls

The two preimage strategies read different fallback coordinates. With a constant hash, the native
game accepts every candidate, even when the forgery fails to encode and the selected event has
probability zero.
-/

public section
namespace GXMSS.ChainHybridProbe
open ENNReal GXMSS.Reductions GXMSS.Interval.Reductions GXMSS.Interval.Reductions.Chain
open GXMSS.IntervalMerkle GXMSS.SplicedViewProbe GXMSS.FilteredViewProbe
open OracleComp OracleSpec TweakableHash SyncSignatureAlg

private def variedStarts (ep : Fin 8) (_ : Fin 1) : Bool := decide (ep = 3)

private def refused : ChainPREState Bool 3 1 1 middle :=
  ⟨((0 : Fin 2), (0 : Fin 1), (⟨0, by decide⟩ : Fin (2 ^ 1 - 1))),
    none, variedStarts, fillers⟩

/-- A refused selected-coordinate strategy returns starts at the selected epoch. -/
private theorem selected_fallback :
    (selectedChainPreimageReduction hash lowEncoding 1 middle (by decide) (by decide)
      adversary).invert refused () = pure (0, true) := rfl

/-- The separate public fixed-coordinate strategy returns starts at epoch zero. -/
private theorem fixed_fallback :
    (chainPreimageReduction hash lowEncoding 1 middle (by decide) (by decide)
      adversary).invert refused () = pure (0, false) := rfl

private theorem constant_hash_win (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool)
    (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1)) :
    SM_DT_PRE_Advantage
      (selectedChainPreimageReduction hash lowEncoding 1 middle (by decide) (by decide)
        A) = 1 := by
  let : NeZero (2 ^ 1 - 1) := ⟨by decide⟩
  unfold SM_DT_PRE_Advantage
  rw [chainPREExperiment_eq_explicit hash lowEncoding 1 middle (by decide) (by decide) A]
  rw [← prEvent_eq_evalDist_singleton]
  apply OracleComp.prEvent_eq_one_of_forall_mem_support
  intro b hb
  simp only [chainPREExplicitProgram, mem_support_bind_iff] at hb
  rcases hb with ⟨pp, _, selector, _, starts, _, fillers, _, hidden, _, out, _, hb⟩
  simpa [GXMSS.SplicedViewProbe.hash, eq_comm] using hb

/-- The native selected PRE experiment wins with probability one on the adaptive fixture. -/
theorem selected_native_win :
    SM_DT_PRE_Advantage
      (selectedChainPreimageReduction hash lowEncoding 1 middle (by decide) (by decide)
        adversary) = 1 :=
  constant_hash_win adversary

/-- Every candidate wins the fixed-fallback preimage game for the constant hash. -/
private theorem fixed_native_win (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool)
    (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1)) :
    SM_DT_PRE_Advantage
      (chainPreimageReduction hash lowEncoding 1 middle (by decide) (by decide)
        A) = 1 := by
  let : NeZero (2 ^ 1 - 1) := ⟨by decide⟩
  unfold SM_DT_PRE_Advantage
  rw [fixedFallbackPREExperiment_eq_explicit hash lowEncoding 1 middle
    (by decide) (by decide) A]
  rw [← prEvent_eq_evalDist_singleton]
  apply OracleComp.prEvent_eq_one_of_forall_mem_support
  intro b hb
  simp only [chainPREExplicitProgram, mem_support_bind_iff] at hb
  rcases hb with ⟨pp, _, selector, _, starts, _, fillers, _, hidden, _, out, _, hb⟩
  simpa [GXMSS.SplicedViewProbe.hash, eq_comm] using hb

/-- This adversary makes no signing requests and forges a message whose encoding fails. -/
private def unencodedForgery : UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool)
    (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1) where
  forge _ := pure (3, false, ⟨(), fun _ => false, fun _ => false⟩)

/-- The selected terminal event has mass zero, while every returned preimage hashes correctly. -/
private theorem unencoded_fallback :
    𝒟[selectedPreimageExperiment hash lowEncoding 1 middle (by decide) (by decide)
      unencodedForgery] {true} = 0 ∧
    SM_DT_PRE_Advantage (selectedChainPreimageReduction hash lowEncoding 1 middle
      (by decide) (by decide) unencodedForgery) = 1 ∧
    SM_DT_PRE_Advantage (chainPreimageReduction hash lowEncoding 1 middle
      (by decide) (by decide) unencodedForgery) = 1 := by
  refine ⟨?_, constant_hash_win unencodedForgery, fixed_native_win unencodedForgery⟩
  rw [← prEvent_eq_evalDist_singleton]
  apply prEvent_eq_zero_of_forall_mem_support
  rintro _ hb rfl
  simp only [selectedPreimageExperiment, chainPRESelectedProgram, mem_support_bind_iff] at hb
  rcases hb with ⟨pp, _, selector, _, starts, _, fillers, _, hidden, _, out, hout, hb⟩
  change out ∈ support (pure ⟨_, _, (3, false, ⟨(), fun _ => false, fun _ => false⟩),
    emptyHistory⟩ : ProbComp (ChainSpliceResult Unit Bool Bool Unit 3 1)) at hout
  rw [eq_of_mem_support_pure _ hout] at hb
  simp [intervalSelectedChainObservation, intervalSelectedCut, emptyHistory, lowEncoding] at hb

end GXMSS.ChainHybridProbe
