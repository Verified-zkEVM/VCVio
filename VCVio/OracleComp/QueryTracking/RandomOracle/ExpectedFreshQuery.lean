/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.QueryTracking.RandomOracle.LoggedRun

/-!
# Expected charges for distinct cached random-oracle queries
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-! ## Joint lazy-versus-eager execution with interleaved private sampling -/

namespace OracleComp

variable {D α : Type} {R : D → Type}

/-- Caching the answer that the cache already holds changes nothing. -/
private theorem cacheQuery_eq_self_of_eq_some [DecidableEq D] {c : (ofFn R).QueryCache} {t : D}
    {u : R t} (h : c t = some u) : c.cacheQuery t u = c := by
  ext t' : 1
  rcases eq_or_ne t' t with rfl | ht <;> simp [*]

/-- A private uniform query of a fixed-table run leaves the log and the cache as they are. -/
private theorem fixedTableLoggedRun_uniformQuery_bind [DecidableEq D] (n : ℕ)
    (k : Fin (n + 1) → OracleComp (unifSpec + ofFn R) α) (g : ∀ d, R d)
    (cache : (ofFn R).QueryCache) :
    fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inl n)) >>= k) g cache =
      (liftM (unifSpec.query n) : ProbComp _) >>= fun u => fixedTableLoggedRun (k u) g cache := by
  rw [fixedTableLoggedRun_bind, fixedTableLoggedRun_uniformQuery, bind_map_left]
  simp

/-- A hash query of a fixed-table run answers from the cache, or else from the table. It logs and
caches that answer. -/
private theorem fixedTableLoggedRun_hashQuery_bind [DecidableEq D] (t : D)
    (k : R t → OracleComp (unifSpec + ofFn R) α) (g : ∀ d, R d) (cache : (ofFn R).QueryCache) :
    fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inr t)) >>= k) g cache =
      (fun q => ((q.1.1, ⟨t, (cache t).getD (g t)⟩ :: q.1.2), q.2)) <$>
        fixedTableLoggedRun (k ((cache t).getD (g t))) g
          (cache.cacheQuery t ((cache t).getD (g t))) := by
  rw [fixedTableLoggedRun_bind, fixedTableLoggedRun_hashQuery, bind_map_left]
  rcases hc : cache t with _ | u
  · rw [QueryImpl.withCaching_run_none _ hc]
    exact (bind_map_left _ _ _).trans (pure_bind _ _)
  · rw [QueryImpl.withCaching_run_some _ hc, pure_bind]
    simp [cacheQuery_eq_self_of_eq_some hc]

/-- Sampling a finite complete answer assignment and then running fixed-table interleaved
execution gives the joint distribution of the actual cached run: output, ordered RO log, and
final cache. -/
theorem evalDist_randomOracleLoggedRun_eq_fixedTable_finite
    [DecidableEq D] [Finite D]
    [∀ d, SampleableType (R d)] [SampleableType (∀ d, R d)]
    [MeasurableSpace ((α × QueryLog (ofFn R)) × (ofFn R).QueryCache)]
    [DiscreteMeasurableSpace ((α × QueryLog (ofFn R)) × (ofFn R).QueryCache)]
    (oa : OracleComp (unifSpec + ofFn R) α)
    (cache : (ofFn R).QueryCache) :
    𝒟[randomOracleLoggedRun oa cache] =
      𝒟[($ᵗ (∀ d, R d)) >>= fun g =>
        fixedTableLoggedRun oa (completeTable cache g) cache] := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a => simp [randomOracleLoggedRun, fixedTableLoggedRun]
  | query_bind q k ih =>
    rcases q with n | t
    · rw [randomOracleLoggedRun_bind, randomOracleLoggedRun_uniformQuery, bind_map_left]
      simp_rw [fixedTableLoggedRun_uniformQuery_bind]
      let : MeasurableSpace (∀ d, R d) := ⊤
      rw [evalDist_bind_bind_swap_of_countable]
      exact evalDist_bind_congr _ _ _ fun u => by simpa using ih u cache
    · rw [randomOracleLoggedRun_bind, randomOracleLoggedRun_hashQuery, bind_map_left,
        randomOracle.run_eq]
      simp_rw [fixedTableLoggedRun_hashQuery_bind]
      have ih' (u : R t) (c : (ofFn R).QueryCache) :
          𝒟[(fun q => ((q.1.1, ⟨t, u⟩ :: q.1.2), q.2)) <$> randomOracleLoggedRun (k u) c] =
            𝒟[($ᵗ (∀ d, R d)) >>= fun g => (fun q => ((q.1.1, ⟨t, u⟩ :: q.1.2), q.2)) <$>
              fixedTableLoggedRun (k u) (completeTable c g) c] := by
        rw [evalDist_map_of_discrete, ih, ← evalDist_map_of_discrete, map_bind]
      rcases hc : cache t with _ | u
      · let : ∀ d, MeasurableSpace (R d) := fun _ => ⊤
        refine .trans ?_ (evalDist_bind_bind_update_dependent t ($ᵗ (R t)) _
          SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample _)
        simp only [bind_assoc, pure_bind]
        refine evalDist_bind_congr _ _ _ fun u => ?_
        simpa [completeTable_cacheQuery, completeTable_update_of_none cache _ hc,
          completeTable, hc] using ih' u (cache.cacheQuery t u)
      · simpa [hc, completeTable, cacheQuery_eq_self_of_eq_some hc] using ih' u cache

end OracleComp



/-! ## Query-occurrence invariance under one-cell resampling -/

namespace OracleComp

variable {D α : Type} {R : D → Type}

/-- The probability of ever querying a key is unaffected by changing that key's table answer,
even when private uniform draws are interleaved with hash queries. -/
theorem prEvent_fixedTableLoggedRun_queries_mem_update [DecidableEq D]
    (oa : OracleComp (unifSpec + ofFn R) α) (g : ∀ d, R d)
    (t : D) (u : R t) (cache : (ofFn R).QueryCache) :
    Pr{let z ← (fixedTableLoggedRun oa (Function.update g t u) cache)}[
      t ∈ freshKeysOfLog z.1.2] =
    Pr{let z ← (fixedTableLoggedRun oa g cache)}[t ∈ freshKeysOfLog z.1.2] := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a => simp [fixedTableLoggedRun]
  | query_bind q k ih =>
    rcases q with n | s
    · rw [fixedTableLoggedRun_uniformQuery_bind, fixedTableLoggedRun_uniformQuery_bind]
      exact prEvent_bind_congr _ _ _ _ _ fun x => ih x cache
    · rw [fixedTableLoggedRun_hashQuery_bind, fixedTableLoggedRun_hashQuery_bind, prEvent_map,
        prEvent_map]
      rcases eq_or_ne s t with rfl | hst
      · simp
      · simpa [hst, hst.symm] using ih _ _

end OracleComp

/-! ## Expected charge for interleaved private randomness -/

namespace OracleComp

variable {D α : Type} {R : D → Type}
variable [DecidableEq D] [Finite D]
  [∀ d, SampleableType (R d)] [SampleableType (∀ d, R d)]

/-- A newly sampled bad key is charged by its probability of appearing in the fixed-table log,
including interleaved private draws. The completed table retains the initial cache. -/
theorem prEvent_interleavedKey_bad_le_of_initialCache
    (oa : OracleComp (unifSpec + ofFn R) α)
    (cache : (ofFn R).QueryCache) (t : D) (hc : cache t = none)
    (bad : D → (∀ d, R d) → Prop) (error : D → ENNReal)
    (hbad : ∀ g, Pr{let u ← $ᵗ (R t)}[bad t
      (completeTable cache (Function.update g t u))] ≤ error t) :
    Pr{let g ← $ᵗ (∀ d, R d);
       let z ← (fixedTableLoggedRun oa (completeTable cache g) cache)}[
      t ∈ freshKeysOfLog z.1.2 ∧ bad t (completeTable cache g)] ≤
      Pr{let g ← $ᵗ (∀ d, R d);
         let z ← (fixedTableLoggedRun oa (completeTable cache g) cache)}[
        t ∈ freshKeysOfLog z.1.2] * error t := by
  let : ∀ d, MeasurableSpace (R d) := fun _ => ⊤
  let P (g : ∀ d, R d) : ProbComp Prop :=
    (fun z => t ∈ freshKeysOfLog z.1.2 ∧ bad t (completeTable cache g)) <$>
      fixedTableLoggedRun oa (completeTable cache g) cache
  have h : prEvent (($ᵗ (∀ d, R d)) >>= P) =
      prEvent (($ᵗ (∀ d, R d)) >>= fun g => ($ᵗ (R t)) >>= fun u => P (Function.update g t u)) := by
    rw [← prEvent_bind_bind_swap_of_uniform, prEvent_def, prEvent_def,
      evalDist_bind_bind_update_dependent t _ _ SampleableType.evalDist_uniformSample
        SampleableType.evalDist_uniformSample]
  have hcell (g : ∀ d, R d) : prEvent (($ᵗ (R t)) >>= fun u => P (Function.update g t u)) ≤
      Pr{let z ← fixedTableLoggedRun oa (completeTable cache g) cache}[
        t ∈ freshKeysOfLog z.1.2] * error t := by
    refine (prEvent_bind_and_eq_mul ($ᵗ (R t)) _ _ _ fun u => ?_).trans_le (by gcongr; exact hbad g)
    rw [← completeTable_update_of_none cache g hc u]
    exact prEvent_fixedTableLoggedRun_queries_mem_update oa _ t u cache
  let : MeasurableSpace (∀ d, R d) := ⊤
  have hint {β : Type} := prEvent_bind_eq_lintegral_of_discrete (β := β) ($ᵗ (∀ d, R d))
  refine h.trans_le ?_
  rw [← id_map (_ >>= _), hint, prEvent_bind_bind_eq_lintegral_of_discrete,
    ← lintegral_mul_const _ .of_discrete]
  exact lintegral_mono fun g => by simpa using hcell g

/-- A particular bad key is charged by its probability of appearing in the fixed-table log,
including all interleaved private draws. -/
theorem prEvent_interleavedFreshKey_bad_le
    (oa : OracleComp (unifSpec + ofFn R) α) (t : D)
    (bad : D → (∀ d, R d) → Prop) (error : D → ENNReal)
    (hbad : ∀ g, Pr{let u ← $ᵗ (R t)}[bad t (Function.update g t u)] ≤ error t) :
    Pr{let g ← $ᵗ (∀ d, R d); let z ← (fixedTableLoggedRun oa g ∅)}[
      t ∈ freshKeysOfLog z.1.2 ∧ bad t g] ≤
      Pr{let g ← $ᵗ (∀ d, R d); let z ← (fixedTableLoggedRun oa g ∅)}[
        t ∈ freshKeysOfLog z.1.2] * error t := by
  simpa only [completeTable_empty] using
    prEvent_interleavedKey_bad_le_of_initialCache oa ∅ t (by simp) bad error
      (by simpa only [completeTable_empty] using hbad)

end OracleComp

/-! ## Finite-table expected bad-query bound -/

namespace OracleComp

variable {D α : Type} {R : D → Type}

/-- A finite union of key-specific bad events is charged by the expected sum of the weights
of the keys that actually appear. -/
theorem prEvent_bad_in_freshKeys_le_expectedCharge
    {β : Type} [Finite D] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (mx : ProbComp β) (keys : β → Finset D) (bad : D → β → Prop)
    (error : D → ENNReal)
    (hkey : ∀ t, Pr{let a ← mx}[t ∈ keys a ∧ bad t a] ≤
      Pr{let a ← mx}[t ∈ keys a] * error t) :
    Pr{let a ← mx}[∃ t ∈ keys a, bad t a] ≤
      ∫⁻ a, ∑ t ∈ keys a, error t ∂𝒟[mx] := by
  classical
  let : Fintype D := Fintype.ofFinite D
  calc
    _ ≤ ∑ t, Pr{let a ← mx}[t ∈ keys a ∧ bad t a] :=
      prEvent_exists_le mx fun t a => t ∈ keys a ∧ bad t a
    _ ≤ ∑ t, Pr{let a ← mx}[t ∈ keys a] * error t := Finset.sum_le_sum fun t _ => hkey t
    _ = ∫⁻ a, ∑ t, ({x | t ∈ keys x}.indicator (fun _ => error t)) a ∂𝒟[mx] := by
      rw [lintegral_finsetSum _ fun t _ => measurable_const.indicator MeasurableSet.of_discrete]
      exact Finset.sum_congr rfl fun t _ => by
        rw [lintegral_indicator_const MeasurableSet.of_discrete, prEvent_eq_evalDist_of_discrete,
          mul_comm]
    _ = _ := by simp [Set.indicator_apply]

variable [DecidableEq D] [Finite D]
  [∀ d, SampleableType (R d)] [SampleableType (∀ d, R d)]

/-- A bad event at a particular queried key is charged only by the probability that the key
is queried. The query-occurrence event is unchanged by resampling that key's answer. -/
theorem prEvent_tableFreshKey_bad_le
    (oa : OracleComp (ofFn R) α) (t : D)
    (bad : D → (∀ d, R d) → Prop) (error : D → ENNReal)
    (hbad : ∀ g, Pr{let u ← $ᵗ (R t)}[bad t (Function.update g t u)] ≤ error t) :
    Pr{let g ← $ᵗ (∀ d, R d)}[t ∈ tableFreshKeys oa g ∧ bad t g] ≤
      Pr{let g ← $ᵗ (∀ d, R d)}[t ∈ tableFreshKeys oa g] * error t := by
  rw [prEvent_uniformTable_update t]
  simp_rw [tableFreshKeys_mem_update oa]
  rw [prEvent_bind_map_swap]
  simpa only [prEvent_norm, id_eq] using prEvent_bind_le_prEvent_mul_of_forall_le ($ᵗ (∀ d, R d))
    (fun g => (fun u => t ∈ tableFreshKeys oa g ∧ bad t (Function.update g t u)) <$> ($ᵗ (R t)))
    (t ∈ tableFreshKeys oa ·) id (fun g hg => by simpa [prEvent_map, hg] using hbad g)
    fun g hg => by simp [hg]

/-- Under independent uniform answer cells, a bad event at any adaptively queried key is
bounded by the expected weight of the distinct keys in the actual deterministic trace. -/
theorem prEvent_tableFresh_bad_le_expectedCharge
    [MeasurableSpace (∀ d, R d)] [DiscreteMeasurableSpace (∀ d, R d)]
    (oa : OracleComp (ofFn R) α)
    (bad : D → (∀ d, R d) → Prop) (error : D → ENNReal)
    (hbad : ∀ t g, Pr{let u ← $ᵗ (R t)}[bad t (Function.update g t u)] ≤ error t) :
    Pr{let g ← $ᵗ (∀ d, R d)}[∃ t ∈ tableFreshKeys oa g, bad t g] ≤
      ∫⁻ g, ∑ t ∈ tableFreshKeys oa g, error t ∂𝒟[$ᵗ (∀ d, R d)] :=
  prEvent_bad_in_freshKeys_le_expectedCharge ($ᵗ (∀ d, R d)) (tableFreshKeys oa) bad error
    fun t => prEvent_tableFreshKey_bad_le oa t bad error (hbad t)

end OracleComp

/-! ## Interleaved finite-domain expected fresh-query bound -/

namespace OracleComp

/-- A bad event witnessed by a genuinely queried key in every fixed-table trace is bounded by
the expected sum of per-key errors over the distinct keys in the actual cached run. -/
theorem prEvent_interleavedFreshBad_le_expectedCharge
    {D α : Type} {R : D → Type} [DecidableEq D] [Finite D]
    [∀ d, SampleableType (R d)] [SampleableType (∀ d, R d)]
    (oa : OracleComp (unifSpec + ofFn R) α)
    (event : α → Prop) (bad : D → (∀ d, R d) → Prop) (error : D → ENNReal)
    (htrace : ∀ g z, z ∈ support (fixedTableLoggedRun oa g ∅) →
      event z.1.1 → ∃ t ∈ freshKeysOfLog z.1.2, bad t g)
    (hbad : ∀ t g, Pr{let u ← $ᵗ (R t)}[bad t (Function.update g t u)] ≤ error t) :
    Pr{let z ← randomOracleLoggedRun oa ∅}[event z.1.1] ≤
      expectedFreshQueryCharge oa error := by
  let : MeasurableSpace ((α × QueryLog (ofFn R)) × (ofFn R).QueryCache) := ⊤
  let : MeasurableSpace ((∀ d, R d) ×
    ((α × QueryLog (ofFn R)) × (ofFn R).QueryCache)) := ⊤
  let mx : ProbComp ((∀ d, R d) ×
    ((α × QueryLog (ofFn R)) × (ofFn R).QueryCache)) := do
      let g ← $ᵗ (∀ d, R d)
      let z ← fixedTableLoggedRun oa g ∅
      pure (g, z)
  have heager : 𝒟[randomOracleLoggedRun oa ∅] = 𝒟[Prod.snd <$> mx] := by
    simp [evalDist_randomOracleLoggedRun_eq_fixedTable_finite oa ∅, mx, completeTable_empty]
  have hunion := prEvent_bad_in_freshKeys_le_expectedCharge mx
    (fun p => freshKeysOfLog p.2.1.2) (fun t p => bad t p.1) error fun t => by
      simpa only [mx, prEvent_norm] using
        prEvent_interleavedFreshKey_bad_le oa t bad error (hbad t)
  rw [(EvalDistEq.of_evalDist_eq heager).prEvent_eq fun z => event z.1.1, prEvent_map,
    expectedFreshQueryCharge, heager, evalDist_map_of_discrete,
    lintegral_map Measurable.of_discrete Measurable.of_discrete]
  refine (prEvent_mono_of_support _ _ _ fun p hp he => ?_).trans hunion
  simp only [mx, mem_support_bind_iff, mem_support_pure_iff] at hp
  obtain ⟨g, -, z, hz, rfl⟩ := hp
  exact htrace g z hz he

end OracleComp
