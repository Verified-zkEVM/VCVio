/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Moments
public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedBirthday
public import VCVio.OracleComp.QueryTracking.RandomOracle.InitialCacheExpectedQuery

/-!
# Generating polynomials of distinct new reads

Run the client with the lazy oracle and project the ordered log to the number of
distinct addresses absent from the starting cache. The resulting uniform program
has finitely many paths even on an infinite domain. Its first derivative at one
is the expected new-key charge at unit price. From an empty cache the second Hasse
derivative bounds the collision probability after division by the reply count.
-/

public section

open OracleSpec Polynomial MeasureTheory
open scoped ENNReal

namespace OracleComp
variable {D α : Type} {R : D → Type} [DecidableEq D] [∀ d, SampleableType (R d)]
    (p : OracleComp (unifSpec + ofFn R) α) (c : (ofFn R).QueryCache)

/-- The run returns just the number of distinct newly sampled addresses. -/
@[expose] def occupiedCountFrom : ProbComp ℕ :=
  (fun z => (newQueryKeys c z.1.2).card) <$> randomOracleLoggedRun p c

open PFunctor.FreeM in
/-- Each path contributes its mass at the number of new addresses on that path. -/
noncomputable def occupiedPolynomialFrom : ℝ≥0∞[X] :=
  let m := occupiedCountFrom p c
  let : MeasurableSpace (Path m) := ⊤
  pathPolynomial m (output m) (fun _ => 1)

/-- Generating polynomial of the final number of populated entries. -/
noncomputable def occupiedPolynomial : ℝ≥0∞[X] := occupiedPolynomialFrom p ∅

theorem occupiedPolynomialFrom_empty :
    occupiedPolynomialFrom p ∅ = occupiedPolynomial p := by rw [occupiedPolynomial]

open PFunctor.FreeM in
/-- The coefficient at degree n is the probability of populating n new entries. -/
theorem coeff_occupiedPolynomialFrom (n : ℕ) :
    (occupiedPolynomialFrom p c).coeff n =
      Pr{let z ← randomOracleLoggedRun p c}[(newQueryKeys c z.1.2).card = n] := by
  let m := occupiedCountFrom p c
  let : MeasurableSpace (Path m) := ⊤
  rw [← prEvent_map (randomOracleLoggedRun p c) (fun z => (newQueryKeys c z.1.2).card)
    (· = n), prEvent_eq_evalDist_singleton]
  change (pathPolynomial m (output m) (fun _ => 1)).coeff n = 𝒟[m] {n}
  rw [coeff_pathPolynomial_one, evalDist_eq_denote, ← map_output_pathMeasure,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  rfl

/-- The Hasse derivative averages the number of k-subsets of the new keys. -/
theorem hasseDeriv_occupiedPolynomialFrom (k : ℕ) :
    (hasseDeriv k (occupiedPolynomialFrom p c)).eval 1 =
      ∑' z, Pr{let y ← randomOracleLoggedRun p c}[y = z] *
        ((newQueryKeys c z.1.2).card.choose k : ℝ≥0∞) := by
  let m := occupiedCountFrom p c
  let : MeasurableSpace (PFunctor.FreeM.Path m) := ⊤
  rw [← tsum_prEvent_map_mul (randomOracleLoggedRun p c) (fun z => (newQueryKeys c z.1.2).card)
    (fun n => (n.choose k : ℝ≥0∞))]
  change _ = ∑' n, Pr{let y ← m}[y = n] * (n.choose k : ℝ≥0∞)
  rw [← lintegral_evalDist_eq_tsum, PFunctor.FreeM.evalDist_eq_denote,
    ← PFunctor.FreeM.map_output_pathMeasure, lintegral_map Measurable.of_discrete
      Measurable.of_discrete]
  simp only [occupiedPolynomialFrom, PFunctor.FreeM.hasseDeriv_pathPolynomial_eval_one, mul_one]
  rfl

/-- The ordinary derivative at one gives the expected distinct new reads. -/
theorem derivative_occupiedPolynomialFrom :
    (derivative (occupiedPolynomialFrom p c)).eval 1 = expectedNewQueryCharge p c (fun _ => 1) := by
  rw [← hasseDeriv_one, hasseDeriv_occupiedPolynomialFrom]
  simp [expectedNewQueryCharge, newQueryCharge, lintegral_evalDist_eq_tsum]

/-- The final cache contains the initial entries and all the logged keys. Its
size increases by the number of distinct newly sampled keys. -/
theorem cache_of_loggedRun {z} (hz : z ∈ support (randomOracleLoggedRun p c)) :
    z.2.enncard = c.enncard + (newQueryKeys c z.1.2).card ∧
    ∀ i, z.2 i = none ↔ c i = none ∧ i ∉ freshKeysOfLog z.1.2 := by
  induction p using OracleComp.inductionOn generalizing c z with
  | pure x =>
    simp [randomOracleLoggedRun] at hz
    subst z
    simp [newQueryKeys]
  | query_bind t f ih =>
    rw [randomOracleLoggedRun_bind, mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    rw [support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    cases t with
    | inl n =>
      rw [randomOracleLoggedRun_uniformQuery, support_map] at hx
      obtain ⟨u, _, rfl⟩ := hx
      exact ih u c hy
    | inr t =>
      rw [randomOracleLoggedRun_hashQuery, support_map] at hx
      obtain ⟨⟨u, d⟩, h, rfl⟩ := hx
      obtain ⟨hcard, hkeys⟩ := ih u d hy
      rw [randomOracle.run_eq] at h
      cases ht : c t with
      | some v =>
        simp only [ht, MonadAttach.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
        obtain ⟨_, hd⟩ := h
        subst d
        have e : newQueryKeys c (⟨t, u⟩ :: y.1.2) = newQueryKeys c y.1.2 := by
          ext i
          by_cases he : i = t <;> simp [he, ht]
        simp only [List.singleton_append, e, hcard, true_and, freshKeysOfLog_cons, hkeys]
        intro i
        by_cases he : i = t
        · subst i; simp [ht]
        · simp [he]
      | none =>
        simp only [ht, bind_pure_comp, MonadAttach.support_map, support_uniformSample,
          Set.image_univ, Set.mem_range, Prod.mk.injEq, exists_eq_left] at h
        subst d
        have e : newQueryKeys c (⟨t, u⟩ :: y.1.2) =
            insert t (newQueryKeys (c.cacheQuery t u) y.1.2) := by
          ext i
          by_cases he : i = t <;> simp [he, ht]
        constructor
        · simp only [List.singleton_append, e, hcard, QueryCache.enncard_cacheQuery c t u ht,
            Finset.card_insert_of_notMem (by simp : t ∉ newQueryKeys (c.cacheQuery t u) y.1.2),
            Nat.cast_add, Nat.cast_one]
          ac_rfl
        · intro i
          by_cases he : i = t
          · subst i; simp [hkeys]
          · simp [hkeys, he, and_comm]

/-- On a finite domain, count the populated entries by filtering the addresses. -/
@[expose] def occupied [Fintype D] (d : (ofFn R).QueryCache) : Finset D :=
  Finset.univ.filter fun i => (d i).isSome

/-- For a finite table, the log count is the increase in cache size. -/
theorem card_newQueryKeys_eq [Fintype D] {z} (h : z ∈ support (randomOracleLoggedRun p c)) :
    (newQueryKeys c z.1.2).card = (occupied z.2).card - (occupied c).card := by
  have hk := (cache_of_loggedRun p c h).2
  have eq : newQueryKeys c z.1.2 = occupied z.2 \ occupied c := by
    ext i
    simp only [mem_newQueryKeys, Finset.mem_sdiff, occupied, Finset.mem_filter,
      Finset.mem_univ, true_and, Option.isSome_iff_ne_none, ne_eq, hk]
    tauto
  rw [eq, Finset.card_sdiff_of_subset]
  intro i hi
  simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and,
    Option.isSome_iff_ne_none, ne_eq, hk] at hi ⊢
  tauto

/-- Summing by final cache gives the same polynomial when both types are finite. -/
theorem occupiedPolynomial_eq_countWith [Fintype D] :
    occupiedPolynomial p =
      (PFunctor.ofArity (fun d : (ofFn R).QueryCache => (occupied d).card)).countWith
        (fun d => Pr{let y ← Prod.snd <$> (simulateQ (ofFn R).romImpl p).run ∅}[y = d]) := by
  classical
  let := fun d => Fintype.ofFinite (R d)
  ext n
  rw [occupiedPolynomial, coeff_occupiedPolynomialFrom, ← randomOracleLoggedRun_project,
    Functor.map_map]
  have h : Pr{let z ← randomOracleLoggedRun p ∅}[(newQueryKeys ∅ z.1.2).card = n] =
      Pr{let d ← Prod.snd <$> randomOracleLoggedRun p ∅}[(occupied d).card = n] := by
    rw [prEvent_map]
    apply prEvent_congr_of_support
    intro z hz
    rw [card_newQueryKeys_eq p ∅ hz]
    simp [occupied]
  rw [h, prEvent_eq_tsum_ite, tsum_fintype]
  simp only [PFunctor.countWith_ofArity, finsetSum_coeff, coeff_monomial,
    Finsupp.single_apply]

/-- Each reply type has at least N values. Repeated reads and private draws add no pairs. -/
theorem prEvent_romImpl_collision_le_hasseDeriv_of_card {N : ℕ}
    (hN : ∀ t, N ≤ Nat.card (R t)) :
    Pr{let z ← (simulateQ (ofFn R).romImpl p).run ∅}[CacheHasCollision z.2] ≤
      (hasseDeriv 2 (occupiedPolynomial p)).eval 1 / N := by
  refine (prEvent_romImpl_collision_le_expected_pairs hN p).trans_eq ?_
  rw [← randomOracleLoggedRun_project, tsum_prEvent_map_mul, occupiedPolynomial,
    hasseDeriv_occupiedPolynomialFrom, ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ support (randomOracleLoggedRun p ∅)
  · have hc := (cache_of_loggedRun p ∅ hz).1
    rw [QueryCache.enncard_empty, zero_add] at hc
    rw [pairPotential_eq_choose_div hc, ENNReal.div_eq_inv_mul]
    ac_rfl
  · simp [prEvent_eq_zero_of_not_mem_support _ hz]

/-- The collision bound for one common reply type. -/
theorem prEvent_romImpl_collision_le_hasseDeriv {Y : Type} [SampleableType Y] [Fintype Y]
    (p : OracleComp (unifSpec + (D →ₒ Y)) α) :
    Pr{let z ← (simulateQ (D →ₒ Y).romImpl p).run ∅}[CacheHasCollision z.2] ≤
      (hasseDeriv 2 (occupiedPolynomial p)).eval 1 / Fintype.card Y :=
  prEvent_romImpl_collision_le_hasseDeriv_of_card p (by simp [Nat.card_eq_fintype_card])

section Bind

variable {β : Type} (f : α → OracleComp (unifSpec + ofFn R) β)
    (c : (ofFn R).QueryCache)

/-- The second run pays only for keys that were absent after the first run. -/
theorem card_newQueryKeys_append {z} (hz : z ∈ support (randomOracleLoggedRun p c))
    (l : QueryLog (ofFn R)) :
    (newQueryKeys c (z.1.2 ++ l)).card =
      (newQueryKeys c z.1.2).card + (newQueryKeys z.2 l).card := by
  have hk := (cache_of_loggedRun p c hz).2
  have hs : newQueryKeys c (z.1.2 ++ l) = newQueryKeys c z.1.2 ∪ newQueryKeys z.2 l := by
    ext i
    simp only [mem_newQueryKeys, Finset.mem_union, hk, freshKeysOfLog, List.map_append,
      List.toFinset_append]
    tauto
  rw [hs, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro i hi hj
  exact (hk i |>.mp ((mem_newQueryKeys ..).mp hj).2).2 ((mem_newQueryKeys ..).mp hi).1

private theorem coeff_shift (k n : ℕ) :
    (X ^ k * occupiedPolynomialFrom p c).coeff n =
      Pr{let z ← randomOracleLoggedRun p c}[
        k + (newQueryKeys c z.1.2).card = n] := by
  rw [coeff_X_pow_mul', coeff_occupiedPolynomialFrom]
  split_ifs
  · exact prEvent_congr_of_support _ _ _ fun _ _ => by omega
  · exact (prEvent_eq_zero_of_forall_not _ _ fun _ h => by omega).symm

/-- The prefix chooses both the continuation and its initial cache. Shift each suffix
distribution by the number of cells that the prefix has already populated. -/
theorem coeff_occupiedPolynomialFrom_bind (n : ℕ) :
    (occupiedPolynomialFrom (p >>= f) c).coeff n =
      ∑' z, Pr{let y ← randomOracleLoggedRun p c}[y = z] *
        (X ^ (newQueryKeys c z.1.2).card *
          occupiedPolynomialFrom (f z.1.1) z.2).coeff n := by
  rw [coeff_occupiedPolynomialFrom, randomOracleLoggedRun_bind, prEvent_bind_eq_tsum]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ support (randomOracleLoggedRun p c)
  · rw [coeff_shift, prEvent_map]
    simp only [card_newQueryKeys_append p c hz]
  · simp only [prEvent_eq_zero_of_not_mem_support _ hz, zero_mul]

private theorem coeff_occupiedPolynomialFrom_mul (Q : ℝ≥0∞[X]) (n : ℕ) :
    (occupiedPolynomialFrom p c * Q).coeff n =
      ∑' z, Pr{let y ← randomOracleLoggedRun p c}[y = z] *
        (X ^ (newQueryKeys c z.1.2).card * Q).coeff n := by
  refine Eq.trans ?_ (tsum_prEvent_map_mul (randomOracleLoggedRun p c)
    (fun z => (newQueryKeys c z.1.2).card) (fun i : ℕ => (X ^ i * Q).coeff n))
  have he (i : ℕ) : Pr{let k ← occupiedCountFrom p c}[k = i] =
      (occupiedPolynomialFrom p c).coeff i := by
    rw [occupiedCountFrom, prEvent_map, coeff_occupiedPolynomialFrom]
  change _ = ∑' i, Pr{let k ← occupiedCountFrom p c}[k = i] * (X ^ i * Q).coeff n
  simp_rw [he]
  rw [tsum_eq_sum (s := (occupiedPolynomialFrom p c).support)
    (fun i hi => by rw [notMem_support_iff.mp hi, zero_mul])]
  conv_lhs => rw [← sum_monomial_eq (occupiedPolynomialFrom p c)]
  simp only [Polynomial.sum, Finset.sum_mul, finsetSum_coeff, ← C_mul_X_pow_eq_monomial,
    mul_assoc, coeff_C_mul]

/-- Multiplication suffices if the suffix has the same distribution of new cells
at every reachable handoff. Its queries may overlap the prefix. -/
theorem occupiedPolynomialFrom_bind_of_constant (Q : ℝ≥0∞[X])
    (h : ∀ z ∈ support ((simulateQ (ofFn R).romImpl p).run c),
      occupiedPolynomialFrom (f z.1) z.2 = Q) :
    occupiedPolynomialFrom (p >>= f) c = occupiedPolynomialFrom p c * Q := by
  ext n
  rw [coeff_occupiedPolynomialFrom_bind, coeff_occupiedPolynomialFrom_mul]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ support (randomOracleLoggedRun p c)
  · have hz' : (z.1.1, z.2) ∈ support ((simulateQ (ofFn R).romImpl p).run c) := by
      rw [← randomOracleLoggedRun_project, support_map]
      exact ⟨z, hz, rfl⟩
    rw [h _ hz']
  · simp only [prEvent_eq_zero_of_not_mem_support _ hz, zero_mul]


/-- The probabilities of the possible increments sum to one. -/
@[simp] theorem occupiedPolynomialFrom_eval_one :
    (occupiedPolynomialFrom p c).eval 1 = 1 := by
  simp [occupiedPolynomialFrom]

/-- Count pairs within each phase and across the bind. The suffix counts only entries
added after the prefix, so a key read in both phases contributes just once. -/
theorem hasseDeriv_two_occupiedPolynomialFrom_bind_of_constant (Q : ℝ≥0∞[X])
    (h : ∀ z ∈ support ((simulateQ (ofFn R).romImpl p).run c),
      occupiedPolynomialFrom (f z.1) z.2 = Q) :
    let T := occupiedPolynomialFrom p c
    (hasseDeriv 2 (occupiedPolynomialFrom (p >>= f) c)).eval 1 =
      (hasseDeriv 2 T).eval 1 + (derivative T).eval 1 * (derivative Q).eval 1 +
        (hasseDeriv 2 Q).eval 1 := by
  obtain ⟨z, hz⟩ := support_nonempty ((simulateQ (ofFn R).romImpl p).run c)
  have hq : Q.eval 1 = 1 := by rw [← h z hz, occupiedPolynomialFrom_eval_one]
  rw [occupiedPolynomialFrom_bind_of_constant p f c Q h, hasseDeriv_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, hq, add_comm, add_left_comm]

/-- Returning immediately leaves the cache unchanged. -/
@[simp] theorem occupiedPolynomialFrom_pure (x : α) :
    occupiedPolynomialFrom (pure x) c = 1 := by
  ext n
  rw [coeff_occupiedPolynomialFrom, coeff_one]
  simp [randomOracleLoggedRun, newQueryKeys, eq_comm]

/-- A hit passes the stored answer to the continuation at zero cost. -/
theorem occupiedPolynomialFrom_hit (i : D) (g : R i → OracleComp (unifSpec + (ofFn R)) α)
    {u : R i} (h : c i = some u) :
    occupiedPolynomialFrom (liftM ((unifSpec + (ofFn R)).query (.inr i)) >>= g) c =
      occupiedPolynomialFrom (g u) c := by
  ext n
  rw [coeff_occupiedPolynomialFrom_bind, randomOracleLoggedRun_hashQuery,
    QueryImpl.withCaching_run_some _ h, tsum_prEvent_map_mul]
  apply tsum_prEvent_mul_of_const_on_support
  intro z hz
  rw [mem_support_pure_iff] at hz
  subst z
  simp [newQueryKeys, Finset.filter_singleton, h]

/-- A miss pays one and installs the sampled answer. To factor out X it suffices
that each continuation has the same polynomial in its own updated cache. -/
theorem occupiedPolynomialFrom_miss (i : D) (g : R i → OracleComp (unifSpec + (ofFn R)) α)
    (h : c i = none) (Q : ℝ≥0∞[X])
    (hg : ∀ u, occupiedPolynomialFrom (g u) (c.cacheQuery i u) = Q) :
    occupiedPolynomialFrom (liftM ((unifSpec + (ofFn R)).query (.inr i)) >>= g) c =
      X * Q := by
  ext n
  rw [coeff_occupiedPolynomialFrom_bind, randomOracleLoggedRun_hashQuery,
    tsum_prEvent_map_mul, randomOracle.run_eq, h]
  apply tsum_prEvent_mul_of_const_on_support
  intro z hz
  simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨u, _, rfl⟩ := hz
  simp [hg, newQueryKeys, Finset.filter_singleton, h]

private theorem logged_lift (m : ProbComp β) :
    randomOracleLoggedRun (liftM m) c =
      (fun u => ((u, ([] : QueryLog (ofFn R))), c)) <$> m := by
  induction m using OracleComp.inductionOn with
  | pure => simp [randomOracleLoggedRun]
  | query_bind t f ih =>
    have hl : (liftM (liftM (unifSpec.query t) : ProbComp _) :
        OracleComp (unifSpec + ofFn R) _) = liftM ((unifSpec + ofFn R).query (.inl t)) := rfl
    simp [randomOracleLoggedRun_bind, hl, ih, map_bind, bind_map_left]

/-- Branching on a private draw takes a probability-weighted mixture. Both branches
start in the very same cache. -/
theorem occupiedPolynomialFrom_branch (m : ProbComp β) (test : β → Prop) [DecidablePred test]
    (other : OracleComp (unifSpec + (ofFn R)) α) :
    occupiedPolynomialFrom (liftM m >>= fun x => if test x then p else other) c =
      C (Pr{let x ← m}[test x]) * occupiedPolynomialFrom p c +
        C (Pr{let x ← m}[¬ test x]) * occupiedPolynomialFrom other c := by
  ext n
  rw [coeff_occupiedPolynomialFrom_bind, logged_lift, tsum_prEvent_map_mul,
    coeff_add, coeff_C_mul, coeff_C_mul]
  apply tsum_prEvent_mul_eq_of_ite
  intro x _
  split <;> simp [newQueryKeys]

end Bind

end OracleComp
