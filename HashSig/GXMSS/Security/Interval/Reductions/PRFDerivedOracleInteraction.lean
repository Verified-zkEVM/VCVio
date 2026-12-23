/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.PRFDerived.OracleQueries
public import VCVio.CryptoFoundations.SyncSignatureAlg.PRFSimulation

/-!
# The PRF reduction for PRF-derived generalized XMSS with an active interval

`prfReduction` turns a strong-unforgeability adversary against the PRF-derived scheme
(`GXMSS.Interval.PRFDerived.scheme`) into a PRF distinguisher. It samples the public parameter
with the hash's seed generator, as the scheme does. It fetches the chain starts, the fillers and
the signing randomizers from the PRF function oracle, runs the adversary against the resulting
scheme `oracleScheme`, and outputs whether the adversary forged.

- `prfRealExperiment_prfReduction`: against the real PRF the distinguisher is exactly the strong
  unforgeability experiment of the PRF-derived scheme.
- `prfReduction_functionQuery_bound`: it makes at most `functionQueryCount I v qs budget`
  function queries when the adversary makes at most `qs` signing queries.

What the distinguisher does against the ideal PRF is not in this file.
-/

public section
namespace GXMSS.Interval.PRFDerived.Unforgeability
open OracleComp OracleSpec IncomparableEncoding ENNReal GXMSS GXMSS.IntervalMerkle
open ProbabilityTheory MeasureTheory
open PRFScheme
variable {Key PP T X H M R Response : Type} {h w v : ℕ}

/-- Signing with the randomizers fetched from the function oracle. At an active epoch it queries
all `budget` retry inputs and then runs the first-success search on the answers; at an inactive
epoch it returns `none` without a query. -/
@[expose] def oracleSign (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (projection : GXMSS.Interval.PRFDerived.Interpretation H R Response)
    (budget : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) (core : IntervalSecretKey PP H h v I)
    (epoch : Fin (2 ^ h)) (message : M) :
    OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query M h v) Response)
      (Option (Signature R H h v)) :=
  if epoch ∈ I then do
    let randomizers ← retryQueries projection budget epoch message
    pure (GXMSS.Interval.PRFDerived.signResult hash enc I core epoch message randomizers).output
  else pure none

/-- One signing call makes at most `budget` function queries. -/
theorem oracleSign_bound (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.Interval.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h))) (core : IntervalSecretKey PP H h v I)
    (epoch : Fin (2 ^ h)) (message : M) :
    IsTotalQueryBound (oracleSign hash enc p budget I core epoch message) budget := by
  unfold oracleSign
  split
  · simpa only [Nat.add_zero] using isTotalQueryBound_bind
      (retryQueries_bound p budget epoch message)
      (fun randomizers => (show IsTotalQueryBound (pure
        (GXMSS.Interval.PRFDerived.signResult hash enc I core epoch message randomizers).output :
          OracleComp (PRFScheme.PRFOracleSpec
            (GXMSS.Interval.PRFDerived.Query M h v) Response) _) 0 from trivial))
  · trivial

/-- At an inactive epoch one signing call makes no function query. -/
theorem oracleSign_bound_of_not_isActive (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.Interval.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h))) (core : IntervalSecretKey PP H h v I)
    (epoch : Fin (2 ^ h)) (message : M) (hinactive : epoch ∉ I) :
    IsTotalQueryBound (oracleSign hash enc p budget I core epoch message) 0 := by
  unfold oracleSign
  simp only [hinactive, ↓reduceIte]
  trivial

/-- With the function queries answered by the real PRF at `key`, `oracleSign` under the secret
key that `key` and the public parameter `pp` stand for is the signer of the PRF-derived scheme at
the secret key `(key, pp)`. -/
theorem oracleSign_real
    (prf : PRFScheme Key (GXMSS.Interval.PRFDerived.Query M h v) Response)
    (projection : GXMSS.Interval.PRFDerived.Interpretation H R Response)
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (key : Key) (pp : PP) (budget : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
    (epoch : Fin (2 ^ h)) (message : M) :
    simulateQ (prf.prfRealQueryImpl key)
      (oracleSign hash enc projection budget I
        (GXMSS.Interval.PRFDerived.transientCore hash I prf.eval projection key pp)
        epoch message) =
    GXMSS.Interval.PRFDerived.sign hash enc prf.eval projection budget I (key, pp) epoch
      message := by
  unfold oracleSign GXMSS.Interval.PRFDerived.sign GXMSS.Interval.PRFDerived.run
  by_cases he : epoch ∈ I
  · simp only [ite_eq_left he, simulateQ_bind]
    rw [retryQueries_real]
    rfl
  · simp [he, VCVio.Algorithms.FirstSuccess.Result.output]

/-- Generalized XMSS with an active interval over the PRF function oracle: key generation samples
the public parameter with the hash's seed generator, makes the setup queries `keyMaterialQueries`
and keeps the resulting secret key, and signing is `oracleSign`. Answering the function oracle
with the real PRF gives the PRF-derived scheme (`prfRealExperiment_prfReduction`). -/
@[expose] def oracleScheme [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (projection : GXMSS.Interval.PRFDerived.Interpretation H R Response)
    (budget : ℕ) (I : NonemptyInterval (Fin (2 ^ h))) :
    SyncSignatureAlg
      (OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query M h v) Response))
      M (PublicKey PP H) (IntervalSecretKey PP H h v I)
        (Signature R H h v) (Fin (2 ^ h)) where
  keygen := do
    let pp ← (liftM (HashInstance.thf hash).seedGen :
      OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query M h v) Response) PP)
    (fun material => intervalKeys hash I pp material.1 material.2) <$>
      keyMaterialQueries I projection
  sign := oracleSign hash enc projection budget I
  verify := GXMSS.verify hash enc

/-- The unforgeability interaction of `oracleScheme` with the function oracle left open: run its
key generation, then run the adversary with its uniform sampling forwarded and its signing
queries answered by `oracleSign`. -/
@[expose] def oracleInteraction [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (projection : GXMSS.Interval.PRFDerived.Interpretation H R Response)
    (budget : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query M h v) Response)
      (SyncSignatureAlg.ExperimentResult
        (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) := do
  let keys ← (oracleScheme hash enc projection budget I).keygen
  let outcome ← (simulateQ (SyncSignatureAlg.PRFSimulation.signingHandler
    (oracleScheme hash enc projection budget I) keys.2) (adv.forge keys.1)).run
      SyncSignatureAlg.emptyHistory
  pure (keys.1, outcome.1, outcome.2)

/-- The PRF distinguisher built from a strong-unforgeability adversary: run `oracleInteraction`
against the function oracle and output whether the adversary forged. It never sees the PRF key;
the public key it hands the adversary is computed from oracle answers. -/
@[expose] def prfReduction [DecidableEq H] [DecidableEq M]
    [DecidableEq (Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (projection : GXMSS.Interval.PRFDerived.Interpretation H R Response)
    (budget : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    PRFScheme.PRFAdversary (GXMSS.Interval.PRFDerived.Query M h v) Response :=
  ((oracleScheme hash enc projection budget I).strongValid <$>
    oracleInteraction hash enc projection budget I adv :
      OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query M h v) Response)
        Bool)

/-- Against the real PRF, `prfReduction` is the strong unforgeability experiment of the
PRF-derived scheme. This is an equality of programs, for every `prf`. -/
theorem prfRealExperiment_prfReduction [DecidableEq H]
    [DecidableEq M] [DecidableEq (Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.Interval.PRFDerived.Query M h v) Response)
    (projection : GXMSS.Interval.PRFDerived.Interpretation H R Response)
    (budget : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    prf.prfRealExperiment (prfReduction hash enc projection budget I adv) =
      (GXMSS.Interval.PRFDerived.scheme hash enc prf projection budget
        I).strongUnforgeableExperiment adv := by
  unfold PRFScheme.prfRealExperiment prfReduction oracleInteraction
    SyncSignatureAlg.strongUnforgeableExperiment SyncSignatureAlg.interaction
  have hparam : ∀ key, simulateQ (prf.prfRealQueryImpl key)
      (liftM (HashInstance.thf hash).seedGen : OracleComp
        (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query M h v) Response) PP) =
      (HashInstance.thf hash).seedGen :=
    fun key => simulateQ_prfRealQueryImpl_liftComp prf key _
  simp only [GXMSS.Interval.PRFDerived.scheme, oracleScheme, simulateQ_map, simulateQ_bind,
    hparam, keyMaterialQueries_real, map_pure, pure_bind, map_bind, bind_assoc]
  refine bind_congr fun key => bind_congr fun pp => ?_
  have hrun := SyncSignatureAlg.PRFSimulation.simulateQ_prfReal_signingHandler_run prf key
    (oracleScheme hash enc projection budget I)
    (GXMSS.Interval.PRFDerived.transientCore hash I prf.eval projection key pp)
    (GXMSS.Interval.PRFDerived.scheme hash enc prf projection budget I) (key, pp)
    (fun ep msg => oracleSign_real prf projection hash enc key pp budget I ep msg)
    (adv.forge (GXMSS.Interval.PRFDerived.keys hash I prf.eval projection key pp).1)
    SyncSignatureAlg.emptyHistory
  simp only [oracleScheme, GXMSS.Interval.PRFDerived.transientCore,
    GXMSS.Interval.PRFDerived.keys] at hrun
  rw [hrun]
  rfl

/-- If the adversary makes at most `qs` signing queries, `prfReduction` makes at most
`functionQueryCount I v qs budget` function queries: the setup queries and `budget` for each of
at most `min qs (activeEpochCount I)` signing queries. Sampling the public parameter makes none.
Only the first signing query at an active epoch makes function queries. A signing query at a used
or inactive epoch makes none. -/
theorem prfReduction_functionQuery_bound [DecidableEq H] [DecidableEq M]
    [DecidableEq (Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (projection : GXMSS.Interval.PRFDerived.Interpretation H R Response)
    (qs budget : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hbound : SyncSignatureAlg.SigningQueryBound qs adv) :
    IsQueryBoundP (prfReduction hash enc projection budget I adv)
      (fun query => query.isRight = true)
      (functionQueryCount I v qs budget) := by
  unfold functionQueryCount prfReduction oracleInteraction
  apply (isQueryBoundP_map_iff _ _ _).mpr
  have hkeygen : IsQueryBoundP (oracleScheme hash enc projection budget I).keygen
      (fun query => query.isRight = true) (keyMaterialQueryCount I v) := by
    rw [← Nat.zero_add (keyMaterialQueryCount I v)]
    exact isQueryBoundP_bind (isQueryBoundP_liftM_isRight _)
      (fun pp _ => (isQueryBoundP_map_iff _ _ _).mpr
        (keyMaterialQueries_bound (M := M) I projection).isQueryBoundP)
  apply isQueryBoundP_bind hkeygen
  intro keys _
  have hcard : (Finset.Icc I.fst I.snd).card = activeEpochCount I := by
    have hordered := Fin.le_def.mp I.fst_le_snd
    rw [Fin.card_Icc, activeEpochCount]
    omega
  have hrun := isQueryBoundP_bind
    (SyncSignatureAlg.PRFSimulation.signingHandler_run_query_bound_min
      (oracleScheme hash enc projection budget I) keys.2 budget qs (Finset.Icc I.fst I.snd)
      (fun ep msg => by
        split_ifs with hactive
        · exact (oracleSign_bound hash enc projection budget I keys.2 ep msg).isQueryBoundP
        · exact (oracleSign_bound_of_not_isActive hash enc projection budget I keys.2 ep msg
            (fun hep => hactive (Finset.mem_Icc.mpr hep))).isQueryBoundP)
      (adv.forge keys.1) (hbound keys.1) SyncSignatureAlg.emptyHistory)
    (fun outcome _ => (show IsQueryBoundP
      (pure (keys.1, outcome.1, outcome.2) : OracleComp
        (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query M h v) Response)
          (SyncSignatureAlg.ExperimentResult (PublicKey PP H) (Fin (2 ^ h)) M
            (Signature R H h v)))
      (fun query => query.isRight = true) 0 from isQueryBoundP_pure _ _ _))
  rw [Nat.add_zero, hcard] at hrun
  exact hrun

end GXMSS.Interval.PRFDerived.Unforgeability
