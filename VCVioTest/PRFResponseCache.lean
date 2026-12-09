/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.PRF.ResponseQueries
public import VCVio.CryptoFoundations.SyncSignatureAlg.PRFSimulation

/-!
# Full-response PRF cache controls

The first tests query one input twice and read a different field of the response each time. The
ideal handler draws one pair, caches it whole, and answers the second query from the cache, so the
second field comes from the same draw as the first. The query count still charges both calls.

The next tests run `responseQueriesOfEquiv` over the index types `Bool` and `Unit`: its query count
at `Bool` is two and not one, its relation to `responseQueries` at the inputs `false, true`, its
real value under a PRF that pairs a bit with its negation, its ideal distribution at one fresh
input, its ideal run at the two fresh inputs `false, true` (two independent draws, as a program and
as a product measure), and the input it never queries.

The last tests run a small signer that queries the PRF at its epoch, through `idealHandler`. A
repeated epoch returns `none` without running the signer, so it makes no PRF query and leaves the
cache unchanged. A failed signature still uses up its epoch: a later request there returns `none`
even when it would have succeeded.

`threeRequests_query_bound` applies `signingHandler_run_query_bound_min` to that signer: three
signing requests at the two epochs make at most two function queries, not three.
`threeRequests_query_bound_used` applies `signingHandler_run_query_bound_min_unused` from a history
in which epoch `true` is used: the same requests make at most one function query.

`ideal_matches_direct` applies `idealHandler_run_evalDistEq` to that signer and the direct signer
that samples the response itself. `signingHandler_matches_direct` applies
`simulateQ_prfIdeal_signingHandler_run'_evalDistEq` to the same pair, from any history and cache
in which no unused epoch is cached.
-/

public section
namespace VCVioTest.PRFResponseCache
open OracleComp OracleSpec PRFScheme SyncSignatureAlg SyncSignatureAlg.PRFSimulation

private theorem one {D S R : Type} (project : S → R) (input : Fin 1 → D) :
    responseQueries project 1 input =
      (fun r => [project r]) <$> PRFScheme.functionQuery (input 0) := by
  simp [responseQueries, Fin.mOfFn, List.ofFn_succ, List.ofFn_zero,
    map_eq_bind_pure_comp]

/-- Read the first field of the response at `()`, then the second field at the same input. -/
@[expose] def program :
    OracleComp (PRFScheme.PRFOracleSpec Unit (Bool × Bool)) (List Bool × List Bool) := do
  let left ← responseQueries Prod.fst 1 (fun _ => ())
  let right ← responseQueries Prod.snd 1 (fun _ => ())
  pure (left, right)

/-- The ideal handler draws one pair. The second query reads the second field of that cached pair,
which the first query did not return. -/
theorem full_cache :
    (simulateQ (PRFScheme.prfIdealQueryImpl (D := Unit) (R := Bool × Bool)) program).run ∅ =
      (fun r : Bool × Bool =>
        (([r.1], [r.2]), (∅ : (Unit →ₒ (Bool × Bool)).QueryCache).cacheQuery () r)) <$>
          ($ᵗ (Bool × Bool)) := by
  simp [program, one, PRFScheme.simulateQ_prfIdealQueryImpl_functionQuery,
    StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]

/-- The query count charges both calls, although the second is answered from the cache: the program
makes at most two queries and is not bounded by one. -/
theorem two_calls : IsTotalQueryBound program 2 ∧ ¬ IsTotalQueryBound program 1 := by
  refine ⟨?_, fun h => ?_⟩
  · unfold program
    apply isTotalQueryBound_bind (n₂ := 1)
      (isTotalQueryBound_responseQueries Prod.fst 1 (fun _ => ()))
    intro left
    apply isTotalQueryBound_bind (n₂ := 0)
      (isTotalQueryBound_responseQueries Prod.snd 1 (fun _ => ()))
    intro right
    trivial
  · simp only [program, one, PRFScheme.functionQuery, map_eq_bind_pure_comp, bind_assoc] at h
    rw [isTotalQueryBound_query_bind_iff] at h
    have h' := h.2 (false, false)
    simp only [Function.comp_apply, pure_bind] at h'
    rw [isTotalQueryBound_query_bind_iff] at h'
    exact absurd h'.1 (by decide)

/-- Over `Bool`, indexed by `finTwoEquiv.symm`, `responseQueriesOfEquiv` makes at most two queries
and is not bounded by one. -/
theorem ofEquiv_two_queries :
    IsTotalQueryBound (responseQueriesOfEquiv finTwoEquiv.symm (S := Bool × Bool) Prod.fst
      (id : Bool → Bool)) 2 ∧
      ¬ IsTotalQueryBound (responseQueriesOfEquiv finTwoEquiv.symm (S := Bool × Bool) Prod.fst
        (id : Bool → Bool)) 1 := by
  refine ⟨isTotalQueryBound_responseQueriesOfEquiv _ _ _, fun h => ?_⟩
  unfold responseQueriesOfEquiv IsTotalQueryBound at h
  rw [isQueryBound_map_iff] at h
  change IsTotalQueryBound _ 1 at h
  simp only [Fin.mOfFn, PRFScheme.functionQuery, map_eq_bind_pure_comp, bind_assoc] at h
  rw [isTotalQueryBound_query_bind_iff] at h
  have h' := h.2 (false, false)
  simp only [Function.comp_apply, pure_bind] at h'
  rw [isTotalQueryBound_query_bind_iff] at h'
  exact absurd h'.1 (by decide)

/-- Over `Bool`, indexed by `finTwoEquiv.symm`, `responseQueries` at the inputs `false, true` is
`responseQueriesOfEquiv` with its result read as the list of the values at `false` and `true`. -/
theorem responseQueries_eq_map_ofEquiv :
    responseQueries (S := Bool × Bool) Prod.fst 2 finTwoEquiv =
      (fun f => [f false, f true]) <$>
        responseQueriesOfEquiv finTwoEquiv.symm Prod.fst (id : Bool → Bool) := by
  refine (responseQueries_eq_map_responseQueriesOfEquiv finTwoEquiv.symm Prod.fst
    (id : Bool → Bool)).trans ?_
  congr 1

/-- A PRF with one key that answers input `b` with the pair `(b, !b)`. -/
@[expose] def negPairPRF : PRFScheme Unit Bool (Bool × Bool) where
  keygen := pure ()
  eval _ b := (b, !b)

/-- Under the real `negPairPRF`, reading the second field at every input returns negation. -/
theorem ofEquiv_real :
    simulateQ (negPairPRF.prfRealQueryImpl ())
      (responseQueriesOfEquiv finTwoEquiv.symm Prod.snd (id : Bool → Bool)) = pure not := by
  rw [simulateQ_prfRealQueryImpl_responseQueriesOfEquiv]
  rfl

/-- Over `Unit`, from the empty cache, the ideal handler returns the first field of one uniform
pair as a constant function. -/
theorem ofEquiv_ideal_unit :
    (simulateQ (PRFScheme.prfIdealQueryImpl (D := Unit) (R := Bool × Bool))
      (responseQueriesOfEquiv finOneEquiv.symm Prod.fst (fun _ : Unit => ()))).run' ∅ =
      (fun b (_ : Unit) => b) <$> (Prod.fst <$> ($ᵗ (Bool × Bool))) := by
  rw [run'_simulateQ_prfIdealQueryImpl_responseQueriesOfEquiv_of_fresh _ _ _
    (Function.injective_of_subsingleton _) ∅ (fun _ => QueryCache.empty_apply _)]
  simp only [Fin.mOfFn, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rfl

/-- Over `Bool`, indexed by `finTwoEquiv.symm`, from the empty cache, the ideal handler draws two
uniform pairs, one after the other, and returns the first field of the first draw at `false` and
the first field of the second draw at `true`. -/
theorem ofEquiv_ideal_bool :
    (simulateQ (PRFScheme.prfIdealQueryImpl (D := Bool) (R := Bool × Bool))
      (responseQueriesOfEquiv finTwoEquiv.symm Prod.fst (id : Bool → Bool))).run' ∅ =
      (do
        let a ← Prod.fst <$> ($ᵗ (Bool × Bool))
        let b ← Prod.fst <$> ($ᵗ (Bool × Bool))
        pure fun i => cond i b a) := by
  rw [run'_simulateQ_prfIdealQueryImpl_responseQueriesOfEquiv_of_fresh _ _ _
    Function.injective_id ∅ (fun _ => QueryCache.empty_apply _)]
  -- Unfold both sides to two binds over `$ᵗ (Bool × Bool)` that differ only in the final value.
  simp only [Fin.mOfFn, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  refine bind_congr fun x => bind_congr fun y => ?_
  congr 1
  funext i
  cases i <;> rfl

/-- Over `Bool`, from the empty cache, the distribution of the ideal handler's run is the product
of two copies of the distribution of the first field of a uniform pair: the values at `false` and
`true` are independent. -/
theorem ofEquiv_ideal_bool_evalDist :
    𝒟[(simulateQ (PRFScheme.prfIdealQueryImpl (D := Bool) (R := Bool × Bool))
      (responseQueriesOfEquiv finTwoEquiv.symm Prod.fst (id : Bool → Bool))).run' ∅] =
      MeasureTheory.Measure.pi fun _ : Bool => 𝒟[Prod.fst <$> ($ᵗ (Bool × Bool))] :=
  (run'_simulateQ_prfIdealQueryImpl_responseQueriesOfEquiv_evalDistEq_mPi_of_fresh _ _ _
    Function.injective_id ∅ (fun _ => QueryCache.empty_apply _)).evalDist_eq.trans
    (evalDist_mPi _)

/-- Queries at `some b` for both bits never reach the input `none`. -/
theorem ofEquiv_avoids_none :
    AllQueriesSatisfy (responseQueriesOfEquiv finTwoEquiv.symm (S := Bool × Bool) Prod.fst
      (some : Bool → Option Bool)) (Sum.elim (fun _ => True) (· ≠ none)) :=
  allQueriesSatisfy_responseQueriesOfEquiv finTwoEquiv.symm Prod.fst some none
    (fun _ => Option.some_ne_none _)

/-- Messages `true` fail. Message `false` signs at epoch `ep` with the first field of the PRF
response at `ep`. -/
@[expose] def scheme :
    SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec Bool (Bool × Bool)))
      Bool Unit Unit Bool Bool where
  keygen := pure ((), ())
  sign _ ep msg :=
    if msg then pure none else (fun r : Bool × Bool => some r.1) <$> PRFScheme.functionQuery ep
  verify _ _ _ _ := true

private theorem scheme_sign (sk : Unit) (ep msg : Bool) :
    scheme.sign sk ep msg =
      if msg then pure none else (fun r : Bool × Bool => some r.1) <$> PRFScheme.functionQuery ep :=
  rfl

/-- Send two signing requests and return both answers. -/
@[expose] def twoRequests (first second : Bool × Bool) :
    OracleComp (unifSpec + signingSpec Bool Bool Bool) (Option Bool × Option Bool) := do
  let a ← (unifSpec + signingSpec Bool Bool Bool).query (Sum.inr first)
  let b ← (unifSpec + signingSpec Bool Bool Bool).query (Sum.inr second)
  pure (a, b)

/-- Two successful-looking requests at epoch `true`. The signer runs only for the first. The second
returns `none`, and the history keeps the first request. The cache holds the one response drawn for
the first request. -/
theorem repeated_epoch :
    (simulateQ (idealHandler scheme ()) (twoRequests (true, false) (true, false))).run
      (emptyHistory, ∅) =
      (fun r : Bool × Bool => ((some r.1, none),
        (Function.update (emptyHistory : History Bool Bool Bool) true (some (false, some r.1)),
          (∅ : (Bool →ₒ (Bool × Bool)).QueryCache).cacheQuery true r))) <$>
        ($ᵗ (Bool × Bool)) := by
  have hsecond (r : Bool × Bool) (cache : (Bool →ₒ (Bool × Bool)).QueryCache) :=
    idealHandler_used scheme () true false
      (Function.update (emptyHistory : History Bool Bool Bool) true (some (false, some r.1)))
      cache false (some r.1) rfl
  simp [twoRequests, scheme_sign, idealHandler_unused _ _ _ _ emptyHistory _ rfl, StateT.run_bind,
    PRFScheme.simulateQ_prfIdealQueryImpl_functionQuery, hsecond]
  rfl

/-- The first request at epoch `false` fails. The second request there would succeed, but the
failed request has used up the epoch, so it returns `none`. The history records the failed first
request, and neither request queries the PRF. -/
theorem failure_uses_epoch :
    (simulateQ (idealHandler scheme ()) (twoRequests (false, true) (false, false))).run
      (emptyHistory, ∅) =
      pure ((none, none),
        (Function.update (emptyHistory : History Bool Bool Bool) false (some (true, none)),
          ∅)) := by
  have hsecond := idealHandler_used scheme () false false
    (Function.update (emptyHistory : History Bool Bool Bool) false (some (true, none)))
    ∅ true none rfl
  simp [twoRequests, scheme_sign, idealHandler_unused _ _ _ _ emptyHistory _ rfl, StateT.run_bind,
    hsecond]
  rfl

/-- Three signing requests: at epoch `true`, at epoch `false`, and again at epoch `true`. -/
@[expose] def threeRequests : OracleComp (unifSpec + signingSpec Bool Bool Bool) Unit := do
  let _ ← (unifSpec + signingSpec Bool Bool Bool).query (Sum.inr (true, false))
  let _ ← (unifSpec + signingSpec Bool Bool Bool).query (Sum.inr (false, false))
  let _ ← (unifSpec + signingSpec Bool Bool Bool).query (Sum.inr (true, false))
  pure ()

/-- Each call of `scheme` makes at most one function query, and there are two epochs, so the three
requests of `threeRequests` make at most two function queries. This fails if the bound charges
every signing query, as `signingHandler_run_query_bound` does (three). -/
theorem threeRequests_query_bound :
    IsQueryBoundP ((simulateQ (signingHandler scheme ()) threeRequests).run emptyHistory)
      (fun q => q.isRight = true) 2 := by
  simpa using signingHandler_run_query_bound_min scheme () 1 3 Finset.univ
    (fun ep msg => by cases msg <;> simp [scheme_sign, PRFScheme.isQueryBoundP_functionQuery])
    threeRequests (by simp [threeRequests]) emptyHistory

/-- From a history in which epoch `true` is already used, only the request at epoch `false` can
query the function, so `threeRequests` makes at most one function query. This fails if the bound
counts every epoch of `S` instead of the epochs unused in the history (two). -/
theorem threeRequests_query_bound_used :
    IsQueryBoundP ((simulateQ (signingHandler scheme ()) threeRequests).run
      (Function.update (emptyHistory : History Bool Bool Bool) true (some (false, none))))
      (fun q => q.isRight = true) 1 :=
  (signingHandler_run_query_bound_min_unused scheme () 1 3 Finset.univ
    (fun ep msg => by cases msg <;> simp [scheme_sign, PRFScheme.isQueryBoundP_functionQuery])
    threeRequests (by simp [threeRequests])
    (Function.update (emptyHistory : History Bool Bool Bool) true (some (false, none)))).mono
    (by decide)

/-- The direct signer for `scheme`: it samples the pair itself instead of querying a PRF. -/
@[expose] def directScheme : SyncSignatureAlg ProbComp Bool Unit Unit Bool Bool where
  keygen := pure ((), ())
  sign _ _ msg :=
    if msg then pure none else (fun r : Bool × Bool => some r.1) <$> ($ᵗ (Bool × Bool))
  verify _ _ _ _ := true

/-- The cache holds no response at an unused epoch. -/
@[expose] def unusedUncached (history : History Bool Bool Bool)
    (cache : (Bool →ₒ (Bool × Bool)).QueryCache) : Prop :=
  ∀ ep, history ep = none → cache ep = none

/-- At an unused epoch whose response is not cached, `scheme` under the ideal PRF has the
distribution of `directScheme`. -/
private theorem scheme_sign_ideal (ep msg : Bool) (history : History Bool Bool Bool)
    (cache : (Bool →ₒ (Bool × Bool)).QueryCache) (hfresh : unusedUncached history cache)
    (hunused : history ep = none) :
    (simulateQ PRFScheme.prfIdealQueryImpl (scheme.sign () ep msg)).run' cache =ᵈ
      directScheme.sign () ep msg := by
  have h : (simulateQ PRFScheme.prfIdealQueryImpl (scheme.sign () ep msg)).run' cache =
      directScheme.sign () ep msg := by
    cases msg
    · simp [scheme, directScheme, PRFScheme.simulateQ_prfIdealQueryImpl_functionQuery,
        hfresh ep hunused]
    · simp [scheme, directScheme]
  rw [h]

/-- A signing call of `scheme` at an unused epoch keeps `unusedUncached`. -/
private theorem scheme_preserves (ep msg : Bool) (history : History Bool Bool Bool)
    (cache : (Bool →ₒ (Bool × Bool)).QueryCache) (hfresh : unusedUncached history cache)
    (hunused : history ep = none)
    (result : Option Bool × (Bool →ₒ (Bool × Bool)).QueryCache)
    (hresult : result ∈ support
      ((simulateQ PRFScheme.prfIdealQueryImpl (scheme.sign () ep msg)).run cache)) :
    unusedUncached (Function.update history ep (some (msg, result.1))) result.2 := by
  intro ep' hep'
  have hne : ep' ≠ ep := by
    rintro rfl
    exact Option.some_ne_none _ ((Function.update_self ep' _ history).symm.trans hep')
  have hold : cache ep' = none :=
    hfresh ep' ((Function.update_of_ne hne _ history).symm.trans hep')
  cases msg
  · have hdrawn : ∃ r : Bool × Bool, result = (some r.1, cache.cacheQuery ep r) := by
      simpa [scheme, PRFScheme.simulateQ_prfIdealQueryImpl_functionQuery, hfresh ep hunused,
        eq_comm] using hresult
    obtain ⟨r, rfl⟩ := hdrawn
    exact (QueryCache.cacheQuery_of_ne cache r hne).trans hold
  · have hfailed : result = (none, cache) := by simpa [scheme] using hresult
    rw [hfailed]
    exact hold

/-- The hypotheses of `idealHandler_run_evalDistEq` hold for `scheme` and `directScheme` with the
invariant `unusedUncached`, so every program sees the same distribution from both signers. -/
theorem ideal_matches_direct {A : Type}
    (program : OracleComp (unifSpec + signingSpec Bool Bool Bool) A) :
    Prod.map id Prod.fst <$>
      (simulateQ (idealHandler scheme ()) program).run (emptyHistory, ∅) =ᵈ
      directScheme.runWithSigningOracle () program emptyHistory :=
  idealHandler_run_evalDistEq scheme directScheme () () unusedUncached scheme_sign_ideal
    scheme_preserves program _ _ (fun _ _ => rfl)

/-- Running a program with `signingHandler` for `scheme` and then answering its PRF queries with
the ideal handler, from a history and cache in which no unused epoch is cached, has the
distribution of running it against `directScheme`. -/
theorem signingHandler_matches_direct {A : Type}
    (program : OracleComp (unifSpec + signingSpec Bool Bool Bool) A)
    (history : History Bool Bool Bool) (cache : (Bool →ₒ (Bool × Bool)).QueryCache)
    (hfresh : unusedUncached history cache) :
    (simulateQ PRFScheme.prfIdealQueryImpl
      ((simulateQ (signingHandler scheme ()) program).run history)).run' cache =ᵈ
      directScheme.runWithSigningOracle () program history :=
  simulateQ_prfIdeal_signingHandler_run'_evalDistEq scheme directScheme () () unusedUncached
    scheme_sign_ideal scheme_preserves program history cache hfresh

end VCVioTest.PRFResponseCache
