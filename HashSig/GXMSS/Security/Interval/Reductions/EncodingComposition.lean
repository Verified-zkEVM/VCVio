/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.EncodingSimulation
public import VCVio.CryptoFoundations.IncomparableEncoding.TargetCollisionReduction

/-!
# Interval encoding-hash target collision composition

Equality of the seed distributions identifies the winning probabilities of the interval encoding
game and the generic bridge, even when the two hashes use different tweak types.
The composed adversary retains the complete challenge transcript, including exhausted retries.
-/

public section

namespace GXMSS.Interval.Reductions

open IncomparableEncoding GXMSS.Reductions GXMSS.IntervalMerkle
open OracleComp OracleSpec SyncSignatureAlg TweakableHash ENNReal

variable {PP T U X H M R Y : Type} {h w v : ℕ}

/-- Seed-sampler agreement identifies the scheme's encoding game with the bridge game. -/
theorem encoding_problem_eq [SampleableType R]
    (hash : HashInstance PP T X H h w v)
    (bridge : TargetCollisionReduction.Bridge PP M R (Fin (2 ^ h)) U Y v (2 ^ w))
    (qs K : ℕ) (hseed : hash.thf.seedGen = bridge.th.seedGen) :
    encodingTCRProblem hash bridge.enc qs K =
      TargetCollisionReduction.encodingProblem bridge qs K := by
  simp [encodingTCRProblem, TargetCollisionReduction.encodingProblem, hseed]

/-- The hash-game adversary obtained from the scheme's encoding-game adversary. -/
@[expose] noncomputable def encodingHashTargetCollisionReduction
    [SampleableType H] [SampleableType R]
    [DecidableEq M] [DecidableEq R]
    (hash : HashInstance PP T X H h w v)
    (bridge : TargetCollisionReduction.Bridge PP M R (Fin (2 ^ h)) U Y v (2 ^ w))
    (qs K : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    SM_DT_RTCR_Adversary (TargetCollisionReduction.hashProblem bridge qs K) :=
  TargetCollisionReduction.reduction bridge qs K
    ⟨(encodingTargetCollisionReduction hash bridge.enc qs K I adv).find⟩

/-- The scheme's encoding target-collision advantage is bounded by the composed hash
advantage when the public-seed laws agree. -/
theorem encodingTargetCollisionAdvantage_le_hash
    [SampleableType H] [SampleableType R]
    [DecidableEq U] [DecidableEq M] [DecidableEq R] [DecidableEq Y]
    (hash : HashInstance PP T X H h w v)
    (bridge : TargetCollisionReduction.Bridge PP M R (Fin (2 ^ h)) U Y v (2 ^ w))
    (hseed : hash.thf.seedGen =ᵈ bridge.th.seedGen) (qs K : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    TargetCollisionResistance.advantage
        (encodingTargetCollisionReduction hash bridge.enc qs K I adv) ≤
      SM_DT_RTCR_Advantage (encodingHashTargetCollisionReduction hash bridge qs K I adv) := by
  let source := encodingTargetCollisionReduction hash bridge.enc qs K I adv
  let source' : TargetCollisionResistance.Adversary
      (TargetCollisionReduction.encodingProblem bridge qs K) := ⟨source.find⟩
  have hgame : TargetCollisionResistance.experiment source =ᵈ
      TargetCollisionResistance.experiment source' := by
    unfold TargetCollisionResistance.experiment
    exact hseed.bind_left _
  exact (congrArg (fun μ => μ {true}) hgame.evalDist_eq).le.trans
    (TargetCollisionReduction.advantage_le_hash bridge qs K source')

end GXMSS.Interval.Reductions
