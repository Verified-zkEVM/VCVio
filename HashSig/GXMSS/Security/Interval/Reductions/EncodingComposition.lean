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

Exact seed-sampler agreement identifies the actual interval encoding game with the generic bridge.
The composed adversary retains the complete challenge transcript, including exhausted retries.
-/

public section

namespace GXMSS.Interval.Reductions

open IncomparableEncoding GXMSS.Reductions GXMSS.IntervalMerkle
open OracleComp OracleSpec SyncSignatureAlg TweakableHash ENNReal

variable {PP T X H M R Y : Type} {h w v : ℕ}

/-- Seed-sampler agreement identifies the scheme's encoding game with the bridge game. -/
theorem encoding_problem_eq [SampleableType R]
    (hash : HashInstance PP T X H h w v)
    (bridge : TargetCollisionReduction.Bridge PP M R (Fin (2 ^ h)) T Y v (2 ^ w))
    (qs K : ℕ) (hseed : hash.thf.seedGen = bridge.th.seedGen) :
    encodingTCRProblem hash bridge.enc qs K =
      TargetCollisionReduction.encodingProblem bridge qs K := by
  simp [encodingTCRProblem, TargetCollisionReduction.encodingProblem, hseed]

private theorem advantage_eq_transport
    [DecidableEq M] [DecidableEq R]
    {P Q : TargetCollisionResistance.Problem PP M R (Fin (2 ^ h)) v (2 ^ w)}
    (heq : P = Q) (source : TargetCollisionResistance.Adversary P) :
    TargetCollisionResistance.advantage source =
      TargetCollisionResistance.advantage (heq ▸ source) := by
  cases heq
  rfl

/-- The hash-game adversary obtained from the scheme's encoding-game adversary. -/
@[expose] noncomputable def encodingHashTargetCollisionReduction
    [SampleableType H] [SampleableType R]
    [DecidableEq M] [DecidableEq R]
    (hash : HashInstance PP T X H h w v)
    (bridge : TargetCollisionReduction.Bridge PP M R (Fin (2 ^ h)) T Y v (2 ^ w))
    (hseed : hash.thf.seedGen = bridge.th.seedGen) (qs K : ℕ) (I : Interval h)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    SM_DT_RTCR_Adversary (TargetCollisionReduction.hashProblem bridge qs K) :=
  TargetCollisionReduction.reduction bridge qs K
    ((encoding_problem_eq hash bridge qs K hseed) ▸
      encodingTargetCollisionReduction hash bridge.enc qs K I adv)

/-- The scheme's encoding target-collision advantage is bounded by the composed hash
advantage under the same public-seed sampler. -/
theorem encodingTargetCollisionAdvantage_le_hash
    [SampleableType H] [SampleableType R]
    [DecidableEq T] [DecidableEq M] [DecidableEq R] [DecidableEq Y]
    (hash : HashInstance PP T X H h w v)
    (bridge : TargetCollisionReduction.Bridge PP M R (Fin (2 ^ h)) T Y v (2 ^ w))
    (hseed : hash.thf.seedGen = bridge.th.seedGen) (qs K : ℕ) (I : Interval h)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :
    TargetCollisionResistance.advantage
        (encodingTargetCollisionReduction hash bridge.enc qs K I adv) ≤
      SM_DT_RTCR_Advantage (encodingHashTargetCollisionReduction hash bridge hseed qs K I adv) := by
  let source := encodingTargetCollisionReduction hash bridge.enc qs K I adv
  let source' := (encoding_problem_eq hash bridge qs K hseed) ▸ source
  calc
    TargetCollisionResistance.advantage source =
        TargetCollisionResistance.advantage source' :=
      advantage_eq_transport (encoding_problem_eq hash bridge qs K hseed) source
    _ ≤ _ := TargetCollisionReduction.advantage_le_hash bridge qs K source'

end GXMSS.Interval.Reductions
