/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.EncodingInstances
public import HashSigTest.GXMSS.ActiveSecurity
import HashSigTest.GXMSS.EncodingCompleteness

/-!
# Singleton encoding-hash bridge application

A one-word global code with a nonmaximum digit reaches the actual complete hash-composition core.
Its source adversary makes one signing request with a budget of two draws and returns a different
valid signature at the recorded message/randomizer pair. The concrete Winternitz and Target Sum
applications use a separate message-hash tweak type.
-/

public section
namespace GXMSS.EncodingCompositionProbe
open ENNReal IncomparableEncoding GXMSS.IntervalMerkle GXMSS.Reductions
open GXMSS.Interval.Unforgeability GXMSS.Interval.Reductions GXMSS.Interval.Reductions.Chain
open GXMSS.Unforgeability GXMSS.Unforgeability.SpecificEncoding
open OracleComp OracleSpec TweakableHash SyncSignatureAlg

/-- A constant unit message hash gives the same singleton code as the admitted source encoding. -/
@[expose] def bridge : TargetCollisionReduction.Bridge Unit Unit Unit (Fin 1)
    Unit Unit 1 2 where
  enc := ActiveSecurityProbe.encoding
  th := ⟨(do let _ ← (unifSpec.query 0 : ProbComp _); pure ()), fun _ _ _ => ()⟩
  epochToTweak := fun _ => ()
  epochToTweak_injective := fun _ _ _ => Subsingleton.elim _ _
  accepts := fun _ => true
  word := fun _ _ => 0
  word_injective := fun _ _ _ => Subsingleton.elim _ _
  encode_eq := fun _ _ _ _ => rfl

private theorem seed_programs_differ :
    ActiveSecurityProbe.hash.thf.seedGen ≠ bridge.th.seedGen := by
  intro heq
  have := congrArg OracleComp.isPure heq
  change true = false at this
  contradiction

/-- The bridge code cannot meet a two-codeword premise. -/
theorem one_word :
    ¬ ∃ x y : Codeword 1 2, x ∈ bridge.enc.code ∧ y ∈ bridge.enc.code ∧ x ≠ y :=
  ActiveSecurityProbe.singleton_not_two

/-- The actual complete endpoint uses the pointwise core and its six native named strategies. -/
theorem native_bound :
    strongUnforgeableAdvantage (GXMSS.scheme ActiveSecurityProbe.hash bridge.enc 2)
      ProbCompRuntime.probComp ActiveSecurityProbe.adversary ≤
      reductionBound 0 1 1
        (SM_DT_TCR_Advantage (merkleTargetCollisionAdversary ActiveSecurityProbe.hash bridge.enc
          2 (Interval.full 0) ActiveSecurityProbe.adversary))
        (SM_DT_RTCR_Advantage (encodingHashTargetCollisionReduction ActiveSecurityProbe.hash bridge
          1 2 (Interval.full 0) ActiveSecurityProbe.adversary))
        (SM_DT_TCR_Advantage (sameMessageRandomizerChainTargetCollisionReduction
          ActiveSecurityProbe.hash bridge.enc 2 (Interval.full 0) ActiveSecurityProbe.adversary))
        (SM_DT_TCR_Advantage (chainCutTargetCollisionReduction ActiveSecurityProbe.hash bridge.enc
          2 (Interval.full 0) ActiveSecurityProbe.adversary))
        (SM_DT_UD_Advantage (chainUndetectabilityReduction ActiveSecurityProbe.hash bridge.enc
          2 (Interval.full 0) (by decide) (by decide) ActiveSecurityProbe.adversary))
        (SM_DT_PRE_Advantage (chainPreimageReduction ActiveSecurityProbe.hash bridge.enc
          2 (Interval.full 0) (by decide) (by decide) ActiveSecurityProbe.adversary)) := by
  exact strong_unforgeability_bound_of_bridge ActiveSecurityProbe.hash bridge
    (EvalDistEq.bind_const _ _).symm 2 1
    (by decide) (by decide) ActiveSecurityProbe.singleton_nonmaximum ActiveSecurityProbe.adversary
    ActiveSecurityProbe.one_request

/-- The composed message-hash reduction has one record slot and two draws per query. -/
private noncomputable def oneRecordTwoRetries :
    SM_DT_RTCR_Adversary (TargetCollisionReduction.hashProblem bridge 1 2) :=
  encodingHashTargetCollisionReduction ActiveSecurityProbe.hash bridge 1 2 (Interval.full 0)
    ActiveSecurityProbe.adversary

/-- The challenge oracle uses the first argument for records and the second for retries. -/
private theorem hash_game_budgets :
    let p := TargetCollisionReduction.hashProblem bridge 1 2
    p.numTargets = 1 ∧ p.numRetries = 2 := ⟨rfl, rfl⟩

private def parameters (target : ℕ) (digit : Fin 4) :
    TargetSum.Parameters Unit PUnit Bool (Fin 1) Unit 3 2 target where
  thf := ⟨(do let _ ← (unifSpec.query 0 : ProbComp _); pure ()), fun _ _ _ _ => digit⟩
  epochToTweak := fun _ => ()

/-- The middle target exceeds every individual digit and is attained by the hash. -/
private theorem middle_word :
    (TargetSum.encoding (parameters 6 2)).encode () PUnit.unit false 0 = some (fun _ => 2) := by
  decide

/-- Zero is a singleton accepted code and occurs for this hash. -/
private theorem zero_singleton : TargetSum.acceptedCount 3 2 0 = 1 := by decide
private theorem zero_word :
    (TargetSum.encoding (parameters 0 0)).encode () PUnit.unit false 0 = some (fun _ => 0) := by
  decide

private theorem zero_nonmaximum : (TargetSum.encoding (parameters 0 0)).NoMaximumOutput :=
  TargetSum.noMaximumOutput_of_target_ne_max _ (by decide)

/-- At the excluded upper endpoint, all-max can actually be emitted. -/
private theorem maximum_word : ¬ (TargetSum.encoding (parameters 9 3)).NoMaximumOutput := by
  intro h
  obtain ⟨i, hi⟩ := h () PUnit.unit false 0 (fun _ => 3) (by decide)
  norm_num at hi

private noncomputable def composedBound {v : ℕ} {U Y : Type} [DecidableEq U] [DecidableEq Y]
    (b : TargetCollisionReduction.Bridge Unit PUnit Bool (Fin 1) U Y v 4) (hv : 0 < v)
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool) (Fin 1) PUnit
      (GXMSS.Signature Bool Bool 0 v)) : ℝ≥0∞ :=
  let H := EncodingCompletenessTest.hash 0 2 v
  let I := Interval.full 0
  reductionBound 0 2 v
    (SM_DT_TCR_Advantage (merkleTargetCollisionAdversary H b.enc 2 I A))
    (SM_DT_RTCR_Advantage (encodingHashTargetCollisionReduction H b 1 2 I A))
    (SM_DT_TCR_Advantage (sameMessageRandomizerChainTargetCollisionReduction H b.enc 2 I A))
    (SM_DT_TCR_Advantage (chainCutTargetCollisionReduction H b.enc 2 I A))
    (SM_DT_UD_Advantage (chainUndetectabilityReduction H b.enc 2 I hv (by decide) A))
    (SM_DT_PRE_Advantage (chainPreimageReduction H b.enc 2 I hv (by decide) A))

private theorem winternitz_bound
    (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool) (Fin 1) PUnit
      (GXMSS.Signature Bool Bool 0 EncodingCompletenessTest.winternitzLength))
    (hq : SigningQueryBound 1 A) :
    strongUnforgeableAdvantage (EncodingCompletenessTest.winternitzScheme 0 2)
        ProbCompRuntime.probComp A ≤
      composedBound (Winternitz.bridge (EncodingCompletenessTest.winternitzParameters 0)
        (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _)) (by decide) A := by
  exact winternitz_strong_unforgeability_bound
    (EncodingCompletenessTest.hash 0 2 EncodingCompletenessTest.winternitzLength)
    (EncodingCompletenessTest.winternitzParameters 0) (by decide) (by decide)
    (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _) EvalDistEq.rfl 2 1 A hq

private abbrev TargetAdversary := UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool)
  (Fin 1) PUnit (GXMSS.Signature Bool Bool 0 3)

private def TargetSumBound (target : ℕ) (digit : Fin 4) (A : TargetAdversary) : Prop :=
  strongUnforgeableAdvantage
      (GXMSS.scheme (EncodingCompletenessTest.hash 0 2 3) (TargetSum.encoding
        (parameters target digit)) 2) ProbCompRuntime.probComp A ≤
    composedBound (TargetSum.bridge (parameters target digit)
      (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _)) (by decide) A

/-- Both the singleton code and the middle sum give bounds at one record and two retry draws. -/
private theorem target_sum_bounds (A : TargetAdversary) (hq : SigningQueryBound 1 A) :
    TargetSumBound 0 0 A ∧ TargetSumBound 6 2 A := by
  have bound (target : ℕ) (digit : Fin 4) (hne : target ≠ 3 * (2 ^ 2 - 1)) :
      TargetSumBound target digit A :=
    target_sum_strong_unforgeability_bound_of_target_ne_max (EncodingCompletenessTest.hash 0 2 3)
      (parameters target digit) (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
      (EvalDistEq.bind_const _ _).symm 2 1 (by decide) (by decide) hne A hq
  exact ⟨bound 0 0 (by decide), bound 6 2 (by decide)⟩

end GXMSS.EncodingCompositionProbe
