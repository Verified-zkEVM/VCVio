/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.Scheme
public import VCVio.CryptoFoundations.SyncSignatureAlg.Unforgeability

/-!
# Full-range signing interactions

Projecting the full-range secret preserves the actual common signing handler, adaptive interaction
and the complete Boolean unforgeability experiment, including failed and repeated requests.
-/

public section

namespace GXMSS.Interval

open SyncSignatureAlg IncomparableEncoding OracleSpec OracleComp GXMSS.IntervalMerkle

variable {PP T X H M R : Type} {h w v : ℕ}

/-- The signing handlers agree after projecting a full-range interval secret. Used epochs
still reject before calling either signer, and a failed fresh request is recorded in both. -/
theorem signingOracle_full [SampleableType H] [SampleableType R] [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (sk : IntervalSecretKey PP H h v (Interval.full h)) :
    signingOracle (intervalScheme hash enc K (Interval.full h)) sk =
      signingOracle (scheme hash enc K) sk.complete := by
  have hsign : (intervalScheme hash enc K (Interval.full h)).sign sk =
      (scheme hash enc K).sign sk.complete := by
    funext ep msg
    exact intervalSign_full hash enc K sk ep msg
  change signingKernelOracle _ = signingKernelOracle _
  rw [hsign]

/-- Full-range interval interaction and complete interaction agree as oracle programs,
including duplicate requests and fresh requests whose signer returns failure. -/
theorem interaction_full [SampleableType H] [SampleableType R] [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H)
      (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) :
    interaction (intervalScheme hash enc K (Interval.full h)) adv =
      interaction (scheme hash enc K) adv := by
  rw [interaction_eq_keygen_bind, interaction_eq_keygen_bind]
  change intervalKeygen hash (Interval.full h) >>= _ = keygen hash >>= _
  rw [← intervalKeygen_full hash, bind_map_left]
  apply bind_congr
  intro ks
  unfold interactionWithKeys runWithSigningOracle
  have hs : (intervalScheme hash enc K (Interval.full h)).sign ks.2 =
      (scheme hash enc K).sign ks.2.complete := by
    funext ep msg
    exact intervalSign_full hash enc K ks.2 ep msg
  rw [hs]

/-- The interval and complete schemes run the same Boolean strong-unforgeability experiment
when every epoch is active. -/
theorem strongUnforgeableExperiment_full [SampleableType H] [SampleableType R]
    [DecidableEq H] [DecidableEq M] [DecidableEq (GXMSS.Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (adv : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H)
      (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) :
    strongUnforgeableExperiment (intervalScheme hash enc K (Interval.full h)) adv =
      strongUnforgeableExperiment (scheme hash enc K) adv := by
  unfold strongUnforgeableExperiment
  rw [interaction_full]
  rfl

end GXMSS.Interval
