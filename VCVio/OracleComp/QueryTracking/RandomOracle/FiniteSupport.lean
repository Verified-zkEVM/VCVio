/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.LoggedRun

/-!
# Finite random-oracle support with interleaved private sampling

Every finite computation with finite oracle responses can query only finitely many hash keys,
even when the hash-input domain is infinite. Restricting to these keys preserves the complete
execution: returned value, ordered hash-query log, and final cache. Private uniform queries are
left unchanged and remain fresh at each occurrence.

The restriction laws are equalities of computations, so they preserve joint distributions and
phase handoff without choosing a uniform answer table on an infinite domain. The distinct-query
charge is unchanged by reembedding the finite log. An optional failure is part of the returned
value, and therefore retains its log, cache, and charge.
-/

public section
open OracleComp OracleSpec MeasureTheory
namespace OracleComp
variable {D α : Type} {R : D → Type}

local instance [∀ d, Finite (R d)] : ∀ q, Finite ((unifSpec + ofFn R) q)
  | .inl n => inferInstanceAs (Finite (Fin (n + 1)))
  | .inr t => inferInstanceAs (Finite (R t))

/-- A finite set containing every possible hash key on every branch of an interleaved program. -/
@[expose] noncomputable def possibleRandomOracleKeys [DecidableEq D] [∀ d, Finite (R d)]
    (oa : OracleComp (unifSpec + ofFn R) α) : Finset D := by
  classical
  let all := possibleQueryKeys oa
  exact all.biUnion fun q => Sum.elim (fun _ => ∅) (fun t => {t}) q

@[simp] theorem mem_possibleRandomOracleKeys [DecidableEq D] [∀ d, Finite (R d)]
    (oa : OracleComp (unifSpec + ofFn R) α) (t : D) :
    t ∈ possibleRandomOracleKeys oa ↔ Sum.inr t ∈ possibleQueryKeys oa := by
  simp [possibleRandomOracleKeys]

theorem allQueriesSatisfy_possibleRandomOracleKeys [DecidableEq D]
    [∀ d, Finite (R d)] (oa : OracleComp (unifSpec + ofFn R) α) :
    AllQueriesSatisfy oa (Sum.elim (fun _ => True) (· ∈ possibleRandomOracleKeys oa)) := by
  refine (allQueriesSatisfy_possibleQueryKeys oa).mono ?_
  rintro (n | t) hq
  exacts [trivial, (mem_possibleRandomOracleKeys oa t).mpr hq]

/-- Restrict hash keys to a finite set containing every possible query;
keep private samples unchanged. -/
@[expose] noncomputable def restrictRandomOracleQueries (S : Finset D) :
    (oa : OracleComp (unifSpec + ofFn R) α) →
      AllQueriesSatisfy oa (Sum.elim (fun _ => True) (· ∈ S)) →
      OracleComp (unifSpec + ofFn (fun t : S => R t.val)) α
  | .pure a, _ => pure a
  | .queryBind (.inl n) k, h =>
      liftM ((unifSpec + ofFn (fun t : S => R t.val)).query (.inl n)) >>=
        fun u => restrictRandomOracleQueries S (k u)
          (((allQueriesSatisfy_query_bind_iff _ _ _).mp h).2 u)
  | .queryBind (.inr t) k, h =>
      liftM ((unifSpec + ofFn (fun t : S => R t.val)).query
        (.inr ⟨t, ((allQueriesSatisfy_query_bind_iff _ _ _).mp h).1⟩)) >>=
        fun u => restrictRandomOracleQueries S (k u)
          (((allQueriesSatisfy_query_bind_iff _ _ _).mp h).2 u)

@[simp] theorem restrictRandomOracleQueries_pure (S : Finset D) (a : α) (h) :
    restrictRandomOracleQueries S (pure a : OracleComp (unifSpec + ofFn R) α) h = pure a := rfl

@[simp] theorem restrictRandomOracleQueries_uniformQuery_bind (S : Finset D) (n : ℕ)
    (k : Fin (n + 1) → OracleComp (unifSpec + ofFn R) α) (h) :
    restrictRandomOracleQueries S (liftM ((unifSpec + ofFn R).query (.inl n)) >>= k) h =
      liftM ((unifSpec + ofFn (fun t : S => R t.val)).query (.inl n)) >>=
        fun u => restrictRandomOracleQueries S (k u)
          (((allQueriesSatisfy_query_bind_iff _ _ _).mp h).2 u) := rfl

@[simp] theorem restrictRandomOracleQueries_hashQuery_bind (S : Finset D) (t : D)
    (k : R t → OracleComp (unifSpec + ofFn R) α) (h) :
    restrictRandomOracleQueries S (liftM ((unifSpec + ofFn R).query (.inr t)) >>= k) h =
      liftM ((unifSpec + ofFn (fun t : S => R t.val)).query
        (.inr ⟨t, ((allQueriesSatisfy_query_bind_iff _ _ _).mp h).1⟩)) >>=
        fun u => restrictRandomOracleQueries S (k u)
          (((allQueriesSatisfy_query_bind_iff _ _ _).mp h).2 u) := rfl

/-- Reembed a restricted cache, preserving the supplied cache outside the finite key set. -/
@[expose] noncomputable def extendCache [DecidableEq D] (S : Finset D)
    (outside : (ofFn R).QueryCache) (inside : (ofFn (fun t : S => R t.val)).QueryCache) :
    (ofFn R).QueryCache :=
  QueryCache.ofFn fun t => if h : t ∈ S then inside ⟨t, h⟩ else outside t

@[simp] theorem extendCache_subtype [DecidableEq D] (S : Finset D)
    (outside : (ofFn R).QueryCache) (inside : (ofFn (fun t : S => R t.val)).QueryCache)
    (t : S) : extendCache S outside inside t.val = inside t := by
  simp [extendCache, t.property]

@[simp] theorem extendCache_restrictCache [DecidableEq D] (S : Finset D)
    (cache : (ofFn R).QueryCache) : extendCache S cache (restrictCache S cache) = cache := by
  ext t
  simp [extendCache, restrictCache]

theorem extendCache_update [DecidableEq D] (S : Finset D)
    (outside : (ofFn R).QueryCache) (inside : (ofFn (fun t : S => R t.val)).QueryCache)
    (t : S) (u : R t.val) :
    extendCache S outside (inside.cacheQuery t u) =
      (extendCache S outside inside).cacheQuery t.val u := by
  apply QueryCache.ext
  intro q
  by_cases hq : q = t.val
  · subst q
    simp
  · rw [QueryCache.cacheQuery_of_ne _ _ hq]
    simp only [extendCache, QueryCache.ofFn_apply]
    split_ifs with hs
    · exact QueryCache.cacheQuery_of_ne _ _ fun h => hq (congrArg Subtype.val h)
    · rfl

/-- Reembed the ordered hash-query log without changing its answers or multiplicities. -/
@[expose] noncomputable def extendLog (S : Finset D)
    (log : QueryLog (ofFn (fun t : S => R t.val))) : QueryLog (ofFn R) :=
  log.map fun q => ⟨q.1.val, q.2⟩

/-- Reembed the returned value, ordered log, and final cache together. -/
@[expose] noncomputable def extendLoggedResult [DecidableEq D] (S : Finset D)
    (outside : (ofFn R).QueryCache)
    (z : (α × QueryLog (ofFn (fun t : S => R t.val))) ×
      (ofFn (fun t : S => R t.val)).QueryCache) :
    (α × QueryLog (ofFn R)) × (ofFn R).QueryCache :=
  ((z.1.1, extendLog S z.1.2), extendCache S outside z.2)

/-- A passed-through uniform query adds nothing to the log and leaves the state unchanged. -/
private theorem run_simulateQ_passthrough_add_uniformQuery_bind {ι σ β : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (WriterT (QueryLog spec) (StateT σ ProbComp))) (n : ℕ)
    (k : Fin (n + 1) → OracleComp (unifSpec + spec) β) (s : σ) :
    ((simulateQ (unifSpec.passthrough + impl)
      (liftM ((unifSpec + spec).query (.inl n)) >>= k)).run).run s =
      (liftM (unifSpec.query n) : ProbComp _) >>= fun u =>
        ((simulateQ (unifSpec.passthrough + impl) (k u)).run).run s := by
  have hstep : (((unifSpec.passthrough + impl) (.inl n)).run).run s =
      (fun u => ((u, []), s)) <$> (liftM (unifSpec.query n) : ProbComp _) := rfl
  rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, StateT.run_bind, hstep,
    bind_map_left]
  simp

/-- Restriction preserves the logged run of every caching handler that answers the keys in `S` as
the restricted handler does. -/
private theorem loggedRun_restrict [DecidableEq D] (so : QueryImpl (ofFn R) ProbComp)
    (S : Finset D) (oa : OracleComp (unifSpec + ofFn R) α)
    (h : AllQueriesSatisfy oa (Sum.elim (fun _ => True) (· ∈ S)))
    (outside : (ofFn R).QueryCache) (inside : (ofFn (fun t : S => R t.val)).QueryCache) :
    extendLoggedResult S outside <$> ((simulateQ (unifSpec.passthrough +
        (QueryImpl.withCaching (spec := ofFn (fun t : S => R t.val))
          ⟨fun t => so t.val⟩).withLogging)
        (restrictRandomOracleQueries S oa h)).run).run inside =
      ((simulateQ (unifSpec.passthrough + so.withCaching.withLogging) oa).run).run
        (extendCache S outside inside) := by
  induction oa using OracleComp.inductionOn generalizing inside with
  | pure a => simp [extendLoggedResult, extendLog]
  | query_bind q k ih =>
    have hs := (allQueriesSatisfy_query_bind_iff _ _ _).mp h
    cases q with
    | inl n =>
      rw [restrictRandomOracleQueries_uniformQuery_bind,
        run_simulateQ_passthrough_add_uniformQuery_bind,
        run_simulateQ_passthrough_add_uniformQuery_bind, map_bind]
      exact bind_congr fun u => ih u (hs.2 u) inside
    | inr t =>
      have he : extendCache S outside inside t = inside ⟨t, hs.1⟩ :=
        extendCache_subtype S outside inside ⟨t, hs.1⟩
      have hu (u : R t) := extendCache_update S outside inside ⟨t, hs.1⟩ u
      rw [restrictRandomOracleQueries_hashQuery_bind]
      simp only [QueryImpl.passthrough_add] at ih ⊢
      cases hc : inside ⟨t, hs.1⟩ <;>
        simp [he, hc, ← hu, ← ih _ (hs.2 _), extendLoggedResult, extendLog]

/-- Restriction preserves the entire cached execution, including an arbitrary initial cache. -/
theorem randomOracleLoggedRun_restrict [DecidableEq D]
    [∀ d, SampleableType (R d)] (S : Finset D)
    (oa : OracleComp (unifSpec + ofFn R) α)
    (h : AllQueriesSatisfy oa (Sum.elim (fun _ => True) (· ∈ S)))
    (outside : (ofFn R).QueryCache)
    (inside : (ofFn (fun t : S => R t.val)).QueryCache) :
    extendLoggedResult S outside <$> randomOracleLoggedRun
      (restrictRandomOracleQueries S oa h) inside =
        randomOracleLoggedRun oa (extendCache S outside inside) :=
  loggedRun_restrict uniformSampleImpl S oa h outside inside

/-- Restriction also preserves the entire execution against a fixed answer assignment. -/
theorem fixedTableLoggedRun_restrict [DecidableEq D]
    (S : Finset D) (g : ∀ d, R d)
    (oa : OracleComp (unifSpec + ofFn R) α)
    (h : AllQueriesSatisfy oa (Sum.elim (fun _ => True) (· ∈ S)))
    (outside : (ofFn R).QueryCache)
    (inside : (ofFn (fun t : S => R t.val)).QueryCache) :
    extendLoggedResult S outside <$> fixedTableLoggedRun
      (restrictRandomOracleQueries S oa h) (fun t => g t.val) inside =
        fixedTableLoggedRun oa g (extendCache S outside inside) :=
  loggedRun_restrict ((QueryImpl.ofFn g).liftTarget ProbComp) S oa h outside inside

@[simp] theorem freshKeysOfLog_extendLog [DecidableEq D] (S : Finset D)
    (log : QueryLog (ofFn (fun t : S => R t.val))) :
    freshKeysOfLog (extendLog S log) =
      (freshKeysOfLog log).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext t
  simp [freshKeysOfLog, extendLog]

@[simp] theorem freshQueryCharge_extendLog [DecidableEq D] (S : Finset D)
    (error : D → ENNReal) (log : QueryLog (ofFn (fun t : S => R t.val))) :
    freshQueryCharge error (extendLog S log) =
      freshQueryCharge (fun t : S => error t.val) log := by
  simp [freshQueryCharge]

/-- The finite restriction preserves the actual initial cache, returned output, ordered log,
and final cache. Private samples remain interleaved and are never cached. -/
theorem randomOracleLoggedRun_restrictCache [DecidableEq D]
    [∀ d, SampleableType (R d)] (S : Finset D)
    (oa : OracleComp (unifSpec + ofFn R) α)
    (h : AllQueriesSatisfy oa (Sum.elim (fun _ => True) (· ∈ S)))
    (cache : (ofFn R).QueryCache) :
    extendLoggedResult S cache <$> randomOracleLoggedRun
      (restrictRandomOracleQueries S oa h) (restrictCache S cache) =
        randomOracleLoggedRun oa cache := by
  simpa only [extendCache_restrictCache] using
    randomOracleLoggedRun_restrict S oa h cache (restrictCache S cache)

/-- The same finite restriction preserves the joint fixed-table experiment. -/
theorem fixedTableLoggedRun_restrictCache [DecidableEq D]
    (S : Finset D) (g : ∀ d, R d)
    (oa : OracleComp (unifSpec + ofFn R) α)
    (h : AllQueriesSatisfy oa (Sum.elim (fun _ => True) (· ∈ S)))
    (cache : (ofFn R).QueryCache) :
    extendLoggedResult S cache <$> fixedTableLoggedRun
      (restrictRandomOracleQueries S oa h) (fun t => g t.val) (restrictCache S cache) =
        fixedTableLoggedRun oa g cache := by
  simpa only [extendCache_restrictCache] using
    fixedTableLoggedRun_restrict S g oa h cache (restrictCache S cache)

@[simp] theorem restrictCache_empty (S : Finset D) :
    restrictCache S (∅ : (ofFn R).QueryCache) = ∅ := by
  ext t
  simp [restrictCache]

/-- Restricting to possible hash keys preserves the expected distinct-query charge of the
actual empty-cache run, including optional failures returned as values. -/
theorem expectedFreshQueryCharge_restrict [DecidableEq D]
    [∀ d, SampleableType (R d)] (S : Finset D)
    (oa : OracleComp (unifSpec + ofFn R) α)
    (h : AllQueriesSatisfy oa (Sum.elim (fun _ => True) (· ∈ S)))
    (error : D → ENNReal) :
    expectedFreshQueryCharge (restrictRandomOracleQueries S oa h)
      (fun t : S => error t.val) = expectedFreshQueryCharge oa error := by
  let : MeasurableSpace ((α × QueryLog (ofFn R)) × (ofFn R).QueryCache) := ⊤
  let : MeasurableSpace ((α × QueryLog (ofFn (fun t : S => R t.val))) ×
    (ofFn (fun t : S => R t.val)).QueryCache) := ⊤
  rw [expectedFreshQueryCharge, expectedFreshQueryCharge,
    ← randomOracleLoggedRun_restrictCache S oa h ∅, restrictCache_empty,
    evalDist_map_of_discrete, lintegral_map Measurable.of_discrete Measurable.of_discrete]
  exact lintegral_congr fun z => (freshQueryCharge_extendLog S error z.1.2).symm

end OracleComp
