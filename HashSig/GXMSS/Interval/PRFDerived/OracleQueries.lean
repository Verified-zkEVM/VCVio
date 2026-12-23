/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.PRFDerivedScheme
public import HashSig.GXMSS.PRFDerived.SamplingLaws
public import VCVio.CryptoFoundations.PRF.ResponseQueries

/-!
# Setup and retry queries of interval generalized XMSS to a PRF function oracle

The programs that fetch the key material of `GXMSS.Interval.PRFDerived.scheme` from a PRF
function oracle: `publicSeedQuery`, `startQueries` (one query per active epoch and chain),
`fillerQueries` (one per frontier node), together `keyMaterialQueries`, and `retryQueries` for
the randomizers of one signing call. Each has a bound on its number of function queries and its
value when the oracle is the real PRF at a key (`…_real`), which is what the scheme derives from
that key. `startQueries` and `fillerQueries` are `PRFScheme.responseQueriesOfEquiv`, over the
pairs of active epoch and chain reindexed by `finProdFinEquiv` and over the frontier nodes. The
frontier nodes are taken in the order of the list `GXMSS.IntervalMerkle.Subtree.frontierNodes`
(`GXMSS.IntervalMerkle.Subtree.FrontierNode.finEnum`), the order in which
`GXMSS.IntervalMerkle.sampleFillers` draws the fillers. This order is the executable frontier of
Matthias Meijers and Devon Tuma's prototype in dtumad/VCVio, commit `78ea4325`. All of these
programs are computable. Their bounds and values come from the lemmas of
`PRFScheme.responseQueriesOfEquiv`. The `…SamplingLaw` predicates say that a uniform response is
read as a public parameter, chain start, filler or randomizer with the distribution the direct
scheme samples; they are the hypotheses of the step that replaces the PRF by a random function.
-/

public section
namespace GXMSS.Interval.PRFDerived.Unforgeability
open OracleComp OracleSpec IncomparableEncoding ENNReal GXMSS GXMSS.IntervalMerkle
open ProbabilityTheory MeasureTheory PRFScheme
variable {Key PP T X H M R Response : Type} {h w v : ℕ}

/-- Setup queries one seed, each active chain start and each inactive frontier root. -/
@[expose] def keyMaterialQueryCount (I : NonemptyInterval (Fin (2 ^ h))) (v : ℕ) : ℕ :=
  1 + activeEpochCount I * v + Fintype.card (Subtree.FrontierNode I)

/-- The setup queries and the full eager retry budget `K` for each of at most
`min qs (activeEpochCount I)` signing requests: only the first request at an active epoch makes
function queries, so both the number `qs` of signing requests and the number `activeEpochCount I` of
active epochs bound the charged requests. -/
@[expose] def functionQueryCount (I : NonemptyInterval (Fin (2 ^ h))) (v qs K : ℕ) : ℕ :=
  keyMaterialQueryCount I v + min qs (activeEpochCount I) * K

/-- At the full interval there are no fillers: the count is one for the public parameter, one per
chain start and `K` for each of at most `min qs (2 ^ h)` signing requests. -/
theorem functionQueryCount_full (h v qs K : ℕ) :
    functionQueryCount (⊤ : NonemptyInterval (Fin (2 ^ h))) v qs K =
      1 + 2 ^ h * v + min qs (2 ^ h) * K := by
  have hc : Fintype.card (Subtree.FrontierNode (⊤ : NonemptyInterval (Fin (2 ^ h)))) = 0 :=
    Fintype.card_eq_zero
  simp only [functionQueryCount, keyMaterialQueryCount, activeEpochCount_full, hc, Nat.add_zero]

/-- A uniform response read as a public parameter has the distribution of the hash's seed
generator. -/
@[expose] def PublicSeedSamplingLaw [SampleableType Response]
    (hash : HashInstance PP T X H h w v)
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) : Prop :=
  GXMSS.PRFDerived.Unforgeability.PublicSeedSamplingLaw hash projection.toComplete

/-- A uniform response read as a chain start is uniform. -/
@[expose] def ChainStartSamplingLaw [SampleableType Response] [SampleableType H]
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) : Prop :=
  GXMSS.PRFDerived.Unforgeability.ChainStartSamplingLaw projection.toComplete

/-- A function-oracle query for the public parameter. -/
@[expose] def publicSeedQuery
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) :
    OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query PP M h v)
      Response) PP :=
  projection.publicParameter <$> PRFScheme.functionQuery .publicSeed

/-- A function-oracle query for one start under the derived public parameter. -/
@[expose] def startQuery
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) (pp : PP)
    (epoch : Fin (2 ^ h)) (chain : Fin v) :
    OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query PP M h v)
      Response) H :=
  projection.chainStart <$> PRFScheme.functionQuery (.start pp epoch chain)

/-- Setup queries one start per active epoch and chain, with a deterministic inactive extension. -/
@[expose] def startQueries (I : NonemptyInterval (Fin (2 ^ h)))
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) (pp : PP) :
    OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
      (Fin (2 ^ h) → Fin v → H) :=
  (fun active => GXMSS.Interval.extendStarts I (fun i chain => active (i, chain))) <$>
    responseQueriesOfEquiv finProdFinEquiv projection.chainStart
      (fun index : Fin (activeEpochCount I) × Fin v =>
        .start pp (GXMSS.Interval.activeEpoch I index.1) index.2)

/-- A frontier query uses its level and index, without serializing the interval. -/
@[expose] def fillerQuery
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) (pp : PP)
    {I : NonemptyInterval (Fin (2 ^ h))} (node : Subtree.FrontierNode I) :
    OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query PP M h v) Response) H :=
  projection.fillerDigest <$> PRFScheme.functionQuery (.filler pp node.val.1 node.val.2)

/-- One query per frontier node, in the order of `Subtree.frontierNodes`, the order in which
`sampleFillers` draws the fillers. -/
@[expose] def fillerQueries (I : NonemptyInterval (Fin (2 ^ h)))
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) (pp : PP) :
    OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
      (Fillers I H) :=
  responseQueriesOfEquiv (@FinEnum.equiv _ (Subtree.FrontierNode.finEnum I))
    projection.fillerDigest (fun node : Subtree.FrontierNode I => .filler pp node.val.1 node.val.2)

/-- A uniform response read as a filler is uniform. -/
@[expose] def FillerSamplingLaw [SampleableType Response] [SampleableType H]
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) : Prop :=
  projection.fillerDigest <$> ($ᵗ Response) =ᵈ ($ᵗ H : ProbComp H)

/-- The public-seed coordinate incurs one function-oracle call. -/
theorem publicSeedQuery_bound
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) :
    IsTotalQueryBound (publicSeedQuery (M := M) (h := h) (v := v) projection) 1 := by
  unfold publicSeedQuery
  exact (isQueryBound_map_iff _ _ _ _ _).mpr
    (isTotalQueryBound_functionQuery (S := Response)
      (GXMSS.Interval.PRFDerived.Query.publicSeed :
        GXMSS.Interval.PRFDerived.Query PP M h v))

/-- One start response consumes one PRF-function query. -/
theorem startQuery_bound
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) (pp : PP)
    (epoch : Fin (2 ^ h)) (chain : Fin v) :
    IsTotalQueryBound (startQuery (M := M) projection pp epoch chain) 1 := by
  unfold startQuery
  exact (isQueryBound_map_iff _ _ _ _ _).mpr
    (isTotalQueryBound_functionQuery (S := Response)
      (GXMSS.Interval.PRFDerived.Query.start pp epoch chain :
        GXMSS.Interval.PRFDerived.Query PP M h v))

/-- The start queries make at most one function query per active epoch and chain. -/
theorem startQueries_bound (I : NonemptyInterval (Fin (2 ^ h)))
    (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) (pp : PP) :
    IsTotalQueryBound (startQueries (M := M) (v := v) I p pp)
    (activeEpochCount I * v) := by
  unfold startQueries
  apply (isQueryBound_map_iff _ _ _ _ _).mpr
  simpa only [IsTotalQueryBound] using
    isTotalQueryBound_responseQueriesOfEquiv finProdFinEquiv p.chainStart
      (fun index : Fin (activeEpochCount I) × Fin v => (.start pp
        (GXMSS.Interval.activeEpoch I index.1) index.2 :
          GXMSS.Interval.PRFDerived.Query PP M h v))

/-- Setup makes one function call for every maximal inactive frontier node. -/
theorem fillerQueries_bound (I : NonemptyInterval (Fin (2 ^ h)))
    (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) (pp : PP) :
    IsTotalQueryBound (fillerQueries (M := M) (v := v) I p pp)
      (Fintype.card (Subtree.FrontierNode I)) := by
  rw [Fintype.card_congr (@FinEnum.equiv _ (Subtree.FrontierNode.finEnum I)), Fintype.card_fin]
  exact isTotalQueryBound_responseQueriesOfEquiv _ p.fillerDigest
    (fun node : Subtree.FrontierNode I =>
      (.filler pp node.val.1 node.val.2 : GXMSS.Interval.PRFDerived.Query PP M h v))

/-- The full interval has no frontier nodes, so the filler sampler makes no queries. -/
theorem fillerQueries_full (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (pp : PP) :
    fillerQueries (M := M) (v := v)
    (⊤ : NonemptyInterval (Fin (2 ^ h))) p pp = pure isEmptyElim := by
  have hzero := fillerQueries_bound (M := M) (v := v) (⊤ : NonemptyInterval (Fin (2 ^ h))) p pp
  rw [Fintype.card_of_isEmpty] at hzero
  obtain ⟨fillers, hfillers⟩ := isTotalQueryBound_zero_iff.mp hzero
  exact hfillers.trans (congrArg pure (Subsingleton.elim fillers _))

/-- With the real PRF at `key`, the start queries return the starts the scheme derives from
`key`. -/
theorem startQueries_real
    (prf : PRFScheme Key (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (key : Key) (pp : PP) :
    simulateQ (prf.prfRealQueryImpl key) (startQueries I p pp) =
      pure (GXMSS.Interval.PRFDerived.starts I prf.eval p key pp) := by
  unfold startQueries
  rw [simulateQ_map, simulateQ_prfRealQueryImpl_responseQueriesOfEquiv, map_pure]
  rfl

/-- With the real PRF at `key`, the filler queries return the fillers the scheme derives from
`key`. -/
theorem fillerQueries_real
    (prf : PRFScheme Key (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (key : Key) (pp : PP) :
    simulateQ (prf.prfRealQueryImpl key) (fillerQueries I p pp) =
      pure (GXMSS.Interval.PRFDerived.fillers I prf.eval p key pp) := by
  unfold fillerQueries
  rw [simulateQ_prfRealQueryImpl_responseQueriesOfEquiv]
  rfl

/-- Query the ordered retry coordinates and project every response to a randomizer. -/
@[expose] def retryQueries (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (budget : ℕ) (pp : PP) (epoch : Fin (2 ^ h)) (message : M) :
    OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
      (List R) :=
  responseQueries projection.retryRandomizer budget
    (fun attempt => GXMSS.Interval.PRFDerived.Query.retry pp epoch message attempt.val)

/-- Every reached retry input consumes one function-oracle call. -/
theorem retryQueries_bound
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (budget : ℕ) (pp : PP) (epoch : Fin (2 ^ h)) (message : M) :
    IsTotalQueryBound (retryQueries (v := v) projection budget pp epoch message) budget := by
  exact isTotalQueryBound_responseQueries projection.retryRandomizer budget
    (fun attempt => GXMSS.Interval.PRFDerived.Query.retry pp epoch message attempt.val)

/-- Independent projected responses for one eligible signing call's finite retry budget. -/
@[expose] def projectedRetries [SampleableType Response]
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (budget : ℕ) : ProbComp (List R) :=
  List.ofFn <$> Fin.mOfFn budget (fun _ => projection.retryRandomizer <$> ($ᵗ Response))

/-- A uniform response read as a randomizer is uniform. -/
@[expose] def RetrySamplingLaw [SampleableType Response] [SampleableType R]
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) : Prop :=
  GXMSS.PRFDerived.Unforgeability.RetrySamplingLaw projection.toComplete

/-- Seed, active starts and frontier roots, kept together for the complete interaction. -/
@[expose] def keyMaterialQueries (I : NonemptyInterval (Fin (2 ^ h)))
    (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) :
    OracleComp (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
      (PP × (Fin (2 ^ h) → Fin v → H) × Fillers I H) := do
  let pp ← publicSeedQuery p
  let starts ← startQueries I p pp
  let fillers ← fillerQueries I p pp
  pure (pp, starts, fillers)

/-- The setup program charges its seed, active starts and complete frontier. -/
theorem keyMaterialQueries_bound (I : NonemptyInterval (Fin (2 ^ h)))
    (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) :
    IsTotalQueryBound (keyMaterialQueries (M := M) (h := h) (v := v) I p)
      (keyMaterialQueryCount I v) := by
  unfold keyMaterialQueryCount
  unfold keyMaterialQueries
  rw [Nat.add_assoc]
  apply isTotalQueryBound_bind (publicSeedQuery_bound p)
  intro pp
  apply isTotalQueryBound_bind (startQueries_bound I p pp)
  intro starts
  simpa only [Nat.add_zero] using isTotalQueryBound_bind (fillerQueries_bound I p pp)
    (fun fillers => (show IsTotalQueryBound (pure (pp, starts, fillers) : OracleComp
      (PRFScheme.PRFOracleSpec (GXMSS.Interval.PRFDerived.Query PP M h v) Response) _) 0
      from trivial))

/-- With the real PRF at `key`, the retry queries return the randomizers the scheme derives from
`key`. -/
theorem retryQueries_real
    (prf : PRFScheme Key (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
    (projection : GXMSS.Interval.PRFDerived.Interpretation PP H R Response)
    (key : Key) (budget : ℕ) (pp : PP) (epoch : Fin (2 ^ h)) (message : M) :
    simulateQ (prf.prfRealQueryImpl key)
      (retryQueries projection budget pp epoch message) =
    pure (GXMSS.Interval.PRFDerived.retryRandomizers budget prf.eval
      projection
      key pp epoch message) := by
  unfold retryQueries
  rw [simulateQ_prfRealQueryImpl_responseQueries]
  rfl

/-- With the function queries answered by the real PRF at `key`, the setup queries return the
public parameter, the chain starts and the fillers that the PRF-derived scheme derives from
`key`. -/
theorem keyMaterialQueries_real
    (prf : PRFScheme Key (GXMSS.Interval.PRFDerived.Query PP M h v) Response)
    (I : NonemptyInterval (Fin (2 ^ h)))
    (p : GXMSS.Interval.PRFDerived.Interpretation PP H R Response) (key : Key) :
    simulateQ (prf.prfRealQueryImpl key) (keyMaterialQueries I p) =
      pure (GXMSS.Interval.PRFDerived.publicSeed prf.eval p key,
        GXMSS.Interval.PRFDerived.starts I prf.eval p key
          (GXMSS.Interval.PRFDerived.publicSeed prf.eval p key),
        GXMSS.Interval.PRFDerived.fillers I prf.eval p key
          (GXMSS.Interval.PRFDerived.publicSeed prf.eval p key)) := by
  unfold keyMaterialQueries
  simp only [simulateQ_bind, publicSeedQuery, simulateQ_map,
    PRFScheme.simulateQ_prfRealQueryImpl_functionQuery, map_pure, pure_bind, startQueries_real,
    fillerQueries_real, simulateQ_pure]
  rfl

end GXMSS.Interval.PRFDerived.Unforgeability
