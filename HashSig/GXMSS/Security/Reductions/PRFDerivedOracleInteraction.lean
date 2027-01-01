/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.PRFDerivedOracleInteraction
public import VCVio.CryptoFoundations.PRF.DomainTransport

/-!
# Complete-tree PRF interaction

The full-range interval program uses only complete coordinates. Its retraction to the
complete-tree interface preserves entire programs and native experiments, with no filler law.
The retraction sends a filler input to a retry input built from a default message; the
full-range program issues no filler input, so this input is never queried.
-/

public section
namespace GXMSS.PRFDerived.Unforgeability
open OracleComp OracleSpec GXMSS GXMSS.IntervalMerkle
open PRFScheme.DomainTransport
variable {Key PP T X H M R Response : Type} {h w v : ℕ}

/-- Keep complete coordinates; frontier coordinates retract to the retry coordinate of epoch zero,
the default message and attempt zero. The full-range program never queries a frontier coordinate
(`fullRange_interaction_complete`), so that retry input is never queried in its place. -/
@[expose] def projectQuery [Inhabited M] : GXMSS.Interval.PRFDerived.Query M h v →
    GXMSS.PRFDerived.Query M h v
  | .complete query => query
  | .filler .. => .retry 0 default 0

/-- An auxiliary frontier projection; full range never observes it. -/
@[expose] def intervalProjection (p : GXMSS.PRFDerived.Interpretation H R Response) :
    GXMSS.Interval.PRFDerived.Interpretation H R Response where
  toComplete := p
  fillerDigest := p.chainStart

private def completeQuery :
    (ℕ ⊕ GXMSS.Interval.PRFDerived.Query M h v) → Prop
  | .inl _ => True
  | .inr (.complete _) => True
  | .inr (.filler ..) => False

private theorem startQueries_complete (p : GXMSS.PRFDerived.Interpretation H R Response) :
    AllQueriesSatisfy
      (GXMSS.Interval.PRFDerived.Unforgeability.startQueries (M := M) (v := v)
        (⊤ : NonemptyInterval (Fin (2 ^ h))) (intervalProjection p)) completeQuery := by
  unfold GXMSS.Interval.PRFDerived.Unforgeability.startQueries PRFScheme.responseQueriesOfEquiv
  simp only [allQueriesSatisfy_map_iff]
  apply allQueriesSatisfy_fin_mOfFn _ completeQuery
  intro index
  unfold PRFScheme.functionQuery
  rw [allQueriesSatisfy_map_iff, allQueriesSatisfy_query_iff]
  trivial

private theorem oracleSign_complete (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (core : GXMSS.Interval.IntervalSecretKey PP H h v ⊤)
    (ep : Fin (2 ^ h)) (message : M) :
    AllQueriesSatisfy
      (GXMSS.Interval.PRFDerived.Unforgeability.oracleSign hash enc (intervalProjection p)
        budget ⊤ core ep message) completeQuery := by
  unfold GXMSS.Interval.PRFDerived.Unforgeability.oracleSign
  split
  · apply allQueriesSatisfy_bind _ (fun _ => allQueriesSatisfy_pure _ _)
    unfold GXMSS.Interval.PRFDerived.Unforgeability.retryQueries
      PRFScheme.responseQueries
    rw [allQueriesSatisfy_map_iff]
    apply allQueriesSatisfy_fin_mOfFn _ completeQuery
    intro attempt
    unfold PRFScheme.functionQuery
    rw [allQueriesSatisfy_map_iff, allQueriesSatisfy_query_iff]
    trivial
  · exact allQueriesSatisfy_pure _ _

private theorem handler_complete [DecidableEq H] (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (core : GXMSS.Interval.IntervalSecretKey PP H h v ⊤)
    (query : (unifSpec + SyncSignatureAlg.signingSpec (Fin (2 ^ h)) M
      (Signature R H h v)).Domain)
    (history : SyncSignatureAlg.History (Fin (2 ^ h)) M (Signature R H h v)) :
    AllQueriesSatisfy
      ((SyncSignatureAlg.PRFSimulation.signingHandler
        (GXMSS.Interval.PRFDerived.Unforgeability.oracleScheme hash enc
          (intervalProjection p) budget ⊤) core query).run history)
      completeQuery := by
  cases query with
  | inl n =>
      simp [SyncSignatureAlg.PRFSimulation.signingHandler, QueryImpl.liftTarget_apply,
        OracleComp.liftM_eq_liftM_liftM (spec := unifSpec), completeQuery]
  | inr request =>
      rcases request with ⟨ep, message⟩
      change AllQueriesSatisfy (SyncSignatureAlg.signingOracle
        (GXMSS.Interval.PRFDerived.Unforgeability.oracleScheme hash enc
          (intervalProjection p) budget ⊤) core (ep, message) history)
        completeQuery
      cases hused : history ep with
      | some previous =>
          rcases previous with ⟨first, answer⟩
          rw [SyncSignatureAlg.signingOracle_used (h := hused)]
          exact allQueriesSatisfy_pure _ _
      | none =>
          rw [SyncSignatureAlg.signingOracle_unused (h := hused)]
          apply allQueriesSatisfy_bind (oracleSign_complete hash enc p budget core ep message)
            (fun _ => allQueriesSatisfy_pure _ _)

/-- The full adaptive program issues no frontier query, without a signing-budget premise. -/
theorem fullRange_interaction_complete [DecidableEq H] [Inhabited M]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    AllQueriesSatisfy
      (GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction hash enc
        (intervalProjection p) budget ⊤ adv)
      (fun query => ∀ input, query = Sum.inr input →
        GXMSS.Interval.PRFDerived.Query.complete (projectQuery input) = input) := by
  suffices hcomplete : AllQueriesSatisfy
      (GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction hash enc
        (intervalProjection p) budget ⊤ adv) completeQuery by
    apply hcomplete.mono
    rintro (n | input) hquery input' heq
    · cases heq
    · cases input with
      | complete query =>
          cases heq
          rfl
      | filler level index => exact hquery.elim
  unfold GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction
  apply allQueriesSatisfy_bind
  · change AllQueriesSatisfy (_ >>= fun pp => _ <$>
      GXMSS.Interval.PRFDerived.Unforgeability.keyMaterialQueries (M := M) ⊤
        (intervalProjection p)) completeQuery
    have hparam := (isQueryBoundP_zero_iff _ (fun query => query.isLeft = true)).mp
      ((isQueryBoundP_congr_pred fun query => by cases query <;> simp).mp
        (isQueryBoundP_liftM_isRight (hs := GXMSS.Interval.PRFDerived.Query M h v →ₒ Response)
          (HashInstance.thf hash).seedGen))
    apply allQueriesSatisfy_bind (hparam.mono fun query hleft => by
      cases query with
      | inl n => trivial
      | inr input => cases hleft)
    intro pp
    rw [allQueriesSatisfy_map_iff]
    unfold GXMSS.Interval.PRFDerived.Unforgeability.keyMaterialQueries
    apply allQueriesSatisfy_bind (startQueries_complete p)
    intro starts
    simp only [GXMSS.Interval.PRFDerived.Unforgeability.fillerQueries_full, pure_bind]
    exact allQueriesSatisfy_pure _ _
  intro keys
  apply allQueriesSatisfy_bind _ (fun _ => allQueriesSatisfy_pure _ _)
  apply (allQueriesSatisfy_of_forall (fun _ => True.intro) _).simulateQ_run
  intro query _ history
  exact handler_complete hash enc p budget _ query history

/-- The complete interaction uses the complete-tree PRF interface. -/
@[expose] def adaptiveInteraction [DecidableEq H] [Inhabited M]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :=
  simulateQ (inputMap projectQuery)
    (GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction hash enc
      (intervalProjection p) budget ⊤ adv)

/-- Embedding the complete interaction recovers the entire full-range interval program. -/
theorem adaptiveInteraction_fullRange [DecidableEq H] [Inhabited M]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    simulateQ (inputMap GXMSS.Interval.PRFDerived.Query.complete)
      (adaptiveInteraction hash enc p budget adv) =
    GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction hash enc
      (intervalProjection p) budget ⊤ adv := by
  exact inputMap_roundtrip _ _ _ (fullRange_interaction_complete hash enc p budget adv)

/-- A Boolean observation of the complete-tree interaction. -/
@[expose] def randgenPRFReduction [DecidableEq H] [DecidableEq M] [Inhabited M]
    [DecidableEq (Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    PRFScheme.PRFAdversary (GXMSS.PRFDerived.Query M h v) Response :=
  let run := adaptiveInteraction hash enc p budget adv
  ((SyncSignatureAlg.strongValid
    (GXMSS.Interval.PRFDerived.Unforgeability.oracleScheme hash enc
      (intervalProjection p) budget ⊤)) <$> run :
      OracleComp (PRFScheme.PRFOracleSpec (GXMSS.PRFDerived.Query M h v) Response) Bool)

/-- Embedding the native complete-tree distinguisher recovers its full-range interval program. -/
theorem randgenPRFReduction_fullRange [DecidableEq H] [DecidableEq M] [Inhabited M]
    [DecidableEq (Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    simulateQ (inputMap GXMSS.Interval.PRFDerived.Query.complete)
      (randgenPRFReduction hash enc p budget adv) =
    GXMSS.Interval.PRFDerived.Unforgeability.prfReduction hash enc
      (intervalProjection p) budget ⊤ adv := by
  let observe := SyncSignatureAlg.strongValid
    (GXMSS.Interval.PRFDerived.Unforgeability.oracleScheme hash enc
      (intervalProjection p) budget ⊤)
  change simulateQ (inputMap GXMSS.Interval.PRFDerived.Query.complete)
      (observe <$> adaptiveInteraction hash enc p budget adv) =
    observe <$> GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction hash enc
      (intervalProjection p) budget ⊤ adv
  rw [simulateQ_map, adaptiveInteraction_fullRange]

/-- Retraction of the interval distinguisher is exactly the original-domain distinguisher. -/
theorem randgenPRFReduction_project [DecidableEq H] [DecidableEq M] [Inhabited M]
    [DecidableEq (Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    randgenPRFReduction hash enc p budget adv =
      simulateQ (inputMap projectQuery)
        (GXMSS.Interval.PRFDerived.Unforgeability.prfReduction hash enc
          (intervalProjection p) budget ⊤ adv) := by
  let observe := SyncSignatureAlg.strongValid
    (GXMSS.Interval.PRFDerived.Unforgeability.oracleScheme hash enc
      (intervalProjection p) budget ⊤)
  change observe <$> simulateQ (inputMap projectQuery)
      (GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction hash enc
        (intervalProjection p) budget ⊤ adv) =
    simulateQ (inputMap projectQuery)
      (observe <$> GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction hash enc
        (intervalProjection p) budget ⊤ adv)
  exact (simulateQ_map _ _ _).symm

/-- The original-domain ideal game is the full-range interval ideal game as a whole program. -/
theorem randgenPRFReduction_ideal_fullRange [DecidableEq H] [DecidableEq M] [Inhabited M]
    [DecidableEq (Signature R H h v)] [SampleableType Response]
    [DecidableEq (GXMSS.PRFDerived.Query M h v)]
    [DecidableEq (GXMSS.Interval.PRFDerived.Query M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    PRFScheme.prfIdealExperiment (randgenPRFReduction hash enc p budget adv) =
      PRFScheme.prfIdealExperiment
        (GXMSS.Interval.PRFDerived.Unforgeability.prfReduction hash enc
          (intervalProjection p) budget ⊤ adv) := by
  have hmap := ideal_experiment GXMSS.Interval.PRFDerived.Query.complete
    GXMSS.Interval.PRFDerived.Query.complete_injective
    (randgenPRFReduction hash enc p budget adv)
  rw [randgenPRFReduction_fullRange] at hmap
  exact hmap.symm

/-- The complete PRF-derived scheme agrees with its full-range interval assembly. -/
theorem scheme_fullRange [DecidableEq H] [Inhabited M] (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.PRFDerived.Query M h v) Response)
    (p : GXMSS.PRFDerived.Interpretation H R Response) (budget : ℕ) :
    GXMSS.Interval.PRFDerived.scheme hash enc (pullback prf projectQuery) (intervalProjection p)
        budget ⊤ =
      GXMSS.PRFDerived.scheme hash enc prf p budget := by
  exact GXMSS.Interval.PRFDerived.scheme_full hash enc (pullback prf projectQuery)
    (intervalProjection p) budget

/-- The native real game uses the original evaluator and its captured key generator. -/
theorem randgenPRFReduction_real_strong [DecidableEq H] [DecidableEq M] [Inhabited M]
    [DecidableEq (Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.PRFDerived.Query M h v) Response)
    (p : GXMSS.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    prf.prfRealExperiment (randgenPRFReduction hash enc p budget adv) =
      (GXMSS.PRFDerived.scheme hash enc prf p budget).strongUnforgeableExperiment adv := by
  rw [randgenPRFReduction_project, real_experiment]
  rw [GXMSS.Interval.PRFDerived.Unforgeability.prfRealExperiment_prfReduction]
  rw [scheme_fullRange]

/-- Native PRF advantages agree under the explicit full-range query embedding. -/
theorem randgenPRFReduction_advantage_fullRange [DecidableEq H] [DecidableEq M] [Inhabited M]
    [DecidableEq (Signature R H h v)] [SampleableType Response]
    [DecidableEq (GXMSS.PRFDerived.Query M h v)]
    [DecidableEq (GXMSS.Interval.PRFDerived.Query M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.Interval.PRFDerived.Query M h v) Response)
    (p : GXMSS.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    prf.prfAdvantage
        (GXMSS.Interval.PRFDerived.Unforgeability.prfReduction hash enc
          (intervalProjection p) budget ⊤ adv) =
      (pullback prf GXMSS.Interval.PRFDerived.Query.complete).prfAdvantage
        (randgenPRFReduction hash enc p budget adv) := by
  rw [← randgenPRFReduction_fullRange]
  exact advantage prf _ GXMSS.Interval.PRFDerived.Query.complete_injective _

/-- Every complete-tree start and the full retry budget for each of at most `min qs (2 ^ h)`
signing requests: only the first request at an epoch runs the signer. -/
@[expose] def functionQueryCount (h v qs budget : ℕ) : ℕ :=
  2 ^ h * v + min qs (2 ^ h) * budget

/-- Full range removes all frontier calls from the named interval count, including height zero. -/
theorem functionQueryCount_fullRange (h v qs budget : ℕ) :
    GXMSS.Interval.PRFDerived.Unforgeability.functionQueryCount
        (⊤ : NonemptyInterval (Fin (2 ^ h))) v qs budget = functionQueryCount h v qs budget := by
  exact GXMSS.Interval.PRFDerived.Unforgeability.functionQueryCount_full h v qs budget

/-- The cap counts setup once and a full retry budget for the first signing request at each
epoch, of which there are at most `min qs (2 ^ h)`. Repeated requests at an already used epoch
issue no retry queries. -/
theorem randgenPRFReduction_functionQuery_bound [DecidableEq H] [DecidableEq M] [Inhabited M]
    [DecidableEq (Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.PRFDerived.Interpretation H R Response) (budget qs : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v))
    (hbound : SyncSignatureAlg.SigningQueryBound qs adv) :
    IsQueryBoundP (randgenPRFReduction hash enc p budget adv)
      (fun query => query.isRight = true) (functionQueryCount h v qs budget) := by
  rw [randgenPRFReduction_project, functionQuery_bound_iff]
  rw [← functionQueryCount_fullRange]
  exact GXMSS.Interval.PRFDerived.Unforgeability.prfReduction_functionQuery_bound
    hash enc (intervalProjection p) qs budget ⊤ adv hbound

/-- The whole full-range interaction is independent of its unused filler projection. -/
theorem adaptiveInteraction_fullRange_projection [DecidableEq H]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.Interval.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction hash enc p budget
        ⊤ adv =
      GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction hash enc
        (intervalProjection p.toComplete) budget ⊤ adv := by
  unfold GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction
  simp only [GXMSS.Interval.PRFDerived.Unforgeability.oracleScheme, bind_map_left, bind_assoc]
  unfold GXMSS.Interval.PRFDerived.Unforgeability.keyMaterialQueries
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  intro pp
  apply bind_congr
  intro starts
  simp only [GXMSS.Interval.PRFDerived.Unforgeability.fillerQueries_full, pure_bind]
  rfl

/-- The actual interval distinguisher at full range is the embedded complete-tree program. -/
theorem randgenPRFReduction_fullRange_projection [DecidableEq H] [DecidableEq M] [Inhabited M]
    [DecidableEq (Signature R H h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (p : GXMSS.Interval.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    simulateQ (inputMap GXMSS.Interval.PRFDerived.Query.complete)
        (randgenPRFReduction hash enc p.toComplete budget adv) =
      GXMSS.Interval.PRFDerived.Unforgeability.prfReduction hash enc p
        budget ⊤ adv := by
  rw [randgenPRFReduction_fullRange]
  let observe := SyncSignatureAlg.strongValid
    (GXMSS.Interval.PRFDerived.Unforgeability.oracleScheme hash enc p budget ⊤)
  change observe <$> GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction hash enc
      (intervalProjection p.toComplete) budget ⊤ adv =
    observe <$> GXMSS.Interval.PRFDerived.Unforgeability.oracleInteraction hash enc p
      budget ⊤ adv
  rw [adaptiveInteraction_fullRange_projection hash enc p]

/-- Full-range native advantage transport for an arbitrary interval response interpretation. -/
theorem randgenPRFReduction_advantage_fullRange_projection [DecidableEq H] [DecidableEq M]
    [Inhabited M]
    [DecidableEq (Signature R H h v)] [SampleableType Response]
    [DecidableEq (GXMSS.PRFDerived.Query M h v)]
    [DecidableEq (GXMSS.Interval.PRFDerived.Query M h v)]
    (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (prf : PRFScheme Key (GXMSS.Interval.PRFDerived.Query M h v) Response)
    (p : GXMSS.Interval.PRFDerived.Interpretation H R Response) (budget : ℕ)
    (adv : SyncSignatureAlg.UnforgeableAdversary unifSpec
      (PublicKey PP H) (Fin (2 ^ h)) M (Signature R H h v)) :
    prf.prfAdvantage
        (GXMSS.Interval.PRFDerived.Unforgeability.prfReduction hash enc p
          budget ⊤ adv) =
      (pullback prf GXMSS.Interval.PRFDerived.Query.complete).prfAdvantage
        (randgenPRFReduction hash enc p.toComplete budget adv) := by
  rw [← randgenPRFReduction_fullRange_projection]
  exact advantage prf _ GXMSS.Interval.PRFDerived.Query.complete_injective _

end GXMSS.PRFDerived.Unforgeability
