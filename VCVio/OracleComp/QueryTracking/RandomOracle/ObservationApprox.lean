/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.ObservationConditional
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.EvalDist.Sum

/-!
# Approximate agreement on small restrictions

Two random tables `ε`-approximately agree on restrictions of size `q`
(`ApproxAgreeOnRestrictions`) when their marginals on every set of at most `q` keys lie within
extended total variation distance `ε`.

* At `ε = 0`, this recovers exact `AgreeOnRestrictions`.
* Non-adaptive readers that choose at most `q` keys from private randomness incur no factor loss:
  their output distributions stay within `ε` (`ApproxAgreeOnRestrictions.nonadaptive`).
* Adaptive readers with at most `q` distinct reads and reply spaces of size at most `M` stay within
  `M ^ (q - 1) * ε` (`ApproxAgreeOnRestrictions.measureETVDist_le_pow_mul`).
* This factor of `M ^ (q - 1)` is sharp at `q = 2, M = 2`:
  `exists_approxAgree_two_quarter_adaptive_half` exhibits two distributions on `Fin 3 → Bool`
  within `1/4` on every pair whose adaptive two-key reader reaches total variation distance `1/2`.
-/

public section

open OracleSpec MeasureTheory
open scoped ENNReal

namespace OracleComp

variable {D α β : Type} {R : D → Type}

/-! ## Approximate agreement on small restrictions -/

/-- Two random tables have total variation distance at most `ε` on every set of at most `q` keys. -/
@[expose] def ApproxAgreeOnRestrictions (q : ℕ) (ε : ℝ≥0∞)
    (μ ν : ProbComp ((d : D) → R d)) : Prop :=
  ∀ s : Finset D, s.card ≤ q →
    letI : MeasurableSpace ((i : s) → R i.val) := ⊤
    measureETVDist (s.restrict <$> μ) (s.restrict <$> ν) ≤ ε

namespace ApproxAgreeOnRestrictions

variable {q n : ℕ} {ε ε₁ ε₂ : ℝ≥0∞} {μ ν ρ : ProbComp ((d : D) → R d)}

@[refl] protected theorem refl (μ : ProbComp ((d : D) → R d)) :
    ApproxAgreeOnRestrictions q 0 μ μ := fun s _ => by
  let : MeasurableSpace ((i : s) → R i.val) := ⊤
  simp

@[symm] protected theorem symm (h : ApproxAgreeOnRestrictions q ε μ ν) :
    ApproxAgreeOnRestrictions q ε ν μ := fun s hs => by
  let : MeasurableSpace ((i : s) → R i.val) := ⊤
  rw [measureETVDist_comm]
  exact h s hs

protected theorem trans (h₁ : ApproxAgreeOnRestrictions q ε₁ μ ν)
    (h₂ : ApproxAgreeOnRestrictions q ε₂ ν ρ) :
    ApproxAgreeOnRestrictions q (ε₁ + ε₂) μ ρ := fun s hs => by
  let : MeasurableSpace ((i : s) → R i.val) := ⊤
  exact (measureETVDist_triangle _ _ _).trans (add_le_add (h₁ s hs) (h₂ s hs))

theorem mono (h : ApproxAgreeOnRestrictions q ε₁ μ ν) (hq : n ≤ q) (hε : ε₁ ≤ ε₂) :
    ApproxAgreeOnRestrictions n ε₂ μ ν := fun s hs => (h s (hs.trans hq)).trans hε

end ApproxAgreeOnRestrictions

/-- Exact agreement is `0`-approximate agreement. -/
theorem approxAgreeOnRestrictions_zero_iff {q : ℕ} {μ ν : ProbComp ((d : D) → R d)} :
    ApproxAgreeOnRestrictions q 0 μ ν ↔ AgreeOnRestrictions q μ ν := by
  refine forall₂_congr fun s _ => ?_
  let : MeasurableSpace ((i : s) → R i.val) := ⊤
  rw [nonpos_iff_eq_zero, measureETVDist_eq_zero_iff]
  constructor
  · intro h
    exact evalDistEq_of_forall_prEvent_eq_output fun z => by
      rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, h]
  · intro h
    exact Measure.ext fun A _ => by
      have := h.prEvent_eq (· ∈ A)
      rwa [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete] at this

/-! ## Non-adaptive resistance -/

/-- A non-adaptive reader that chooses a set of at most `q` keys using private randomness and
post-processes the replies stays within `ε` in total variation distance. -/
theorem ApproxAgreeOnRestrictions.nonadaptive [MeasurableSpace β] {q : ℕ} {ε : ℝ≥0∞}
    {μ ν : ProbComp ((d : D) → R d)} (h : ApproxAgreeOnRestrictions q ε μ ν)
    (pick : ProbComp (Finset D)) (hpick : ∀ s ∈ support pick, s.card ≤ q)
    (post : (s : Finset D) → ((i : s) → R i.val) → β) :
    measureETVDist
      (pick >>= fun s => (fun f => post s (s.restrict f)) <$> μ)
      (pick >>= fun s => (fun f => post s (s.restrict f)) <$> ν) ≤ ε := by
  refine iSup_le fun A => ?_
  have hmass (ρ : ProbComp ((d : D) → R d)) :
      𝒟[pick >>= fun s => (fun f => post s (s.restrict f)) <$> ρ] A.val =
      ∑' s, Pr{let x ← pick}[x = s] * 𝒟[(fun f => post s (s.restrict f)) <$> ρ] A.val := by
    have h1 := prEvent_eq_evalDist (pick >>= fun s => (fun f => post s (s.restrict f)) <$> ρ)
      (· ∈ A.val) A.property.mem
    rw [Set.ofPred_mem_eq] at h1
    rw [← h1, prEvent_bind_eq_tsum]
    refine tsum_congr fun s => ?_
    congr 1
    have h2 := prEvent_eq_evalDist ((fun f => post s (s.restrict f)) <$> ρ)
      (· ∈ A.val) A.property.mem
    rw [Set.ofPred_mem_eq] at h2
    exact h2
  have hpt (s : Finset D) (hs : s ∈ support pick) :
      ENNReal.absDiff (𝒟[(fun f => post s (s.restrict f)) <$> μ] A.val)
        (𝒟[(fun f => post s (s.restrict f)) <$> ν] A.val) ≤ ε := by
    let : MeasurableSpace ((i : s) → R i.val) := ⊤
    have hmap : measureETVDist (post s <$> (s.restrict <$> μ)) (post s <$> (s.restrict <$> ν)) ≤
        measureETVDist (s.restrict <$> μ) (s.restrict <$> ν) :=
      measureETVDist_map_le _ _ (post s) .of_discrete
    have hcomp (ρ : ProbComp ((d : D) → R d)) :
        post s <$> (s.restrict <$> ρ) = (fun f => post s (s.restrict f)) <$> ρ := by
      simp [Functor.map_map]
    rw [hcomp μ, hcomp ν] at hmap
    exact (measure_absDiff_apply_le_measureETVDist _ _ A.property).trans
      (hmap.trans (h s (hpick s hs)))
  have hle (ρ₁ ρ₂ : ProbComp ((d : D) → R d))
      (hstep : ∀ s ∈ support pick,
        𝒟[(fun f => post s (s.restrict f)) <$> ρ₁] A.val ≤
          𝒟[(fun f => post s (s.restrict f)) <$> ρ₂] A.val + ε) :
      𝒟[pick >>= fun s => (fun f => post s (s.restrict f)) <$> ρ₁] A.val ≤
        𝒟[pick >>= fun s => (fun f => post s (s.restrict f)) <$> ρ₂] A.val + ε := by
    rw [hmass ρ₁, hmass ρ₂]
    calc ∑' s, Pr{let x ← pick}[x = s] * 𝒟[(fun f => post s (s.restrict f)) <$> ρ₁] A.val
        ≤ ∑' s, Pr{let x ← pick}[x = s] *
            (𝒟[(fun f => post s (s.restrict f)) <$> ρ₂] A.val + ε) := by
          refine tsum_le_tsum fun s => ?_
          by_cases hs : s ∈ support pick
          · exact mul_le_mul_right (hstep s hs) _
          · have h0 : Pr{let x ← pick}[x = s] = 0 :=
              (prEvent_eq_zero_iff _ _).2 fun x hx hxs => hs (hxs ▸ hx)
            simp [h0]
      _ = (∑' s, Pr{let x ← pick}[x = s] * 𝒟[(fun f => post s (s.restrict f)) <$> ρ₂] A.val) +
            (∑' s, Pr{let x ← pick}[x = s]) * ε := by
          simp_rw [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right]
      _ ≤ (∑' s, Pr{let x ← pick}[x = s] *
            𝒟[(fun f => post s (s.restrict f)) <$> ρ₂] A.val) + ε := by
          rw [tsum_prEvent_eq_one]
          simp
  exact ENNReal.absDiff_le_iff.2
    ⟨hle μ ν fun s hs => (ENNReal.absDiff_le_iff.1 (hpt s hs)).1,
     hle ν μ fun s hs => (ENNReal.absDiff_le_iff.1 (hpt s hs)).2⟩

/-! ## Adaptive upper bound `M ^ (q - 1) * ε` -/

/-- For a finite discrete probability law and a `[0, 1]`-valued weight function `g`, the weighted
sum difference is bounded by the total variation distance. -/
private theorem absDiff_sum_le_measureETVDist {X : Type} [Fintype X]
    (μ ν : ProbComp X) (g : X → ℝ≥0∞) (hg : ∀ x, g x ≤ 1) :
    letI : MeasurableSpace X := ⊤
    ENNReal.absDiff (∑ x : X, g x * Pr{let a ← μ}[a = x])
      (∑ x : X, g x * Pr{let a ← ν}[a = x]) ≤ measureETVDist μ ν := by
  classical
  let : MeasurableSpace X := ⊤
  have hfin_sum (ρ : ProbComp X) (T : Finset X) :
      𝒟[ρ] (T : Set X) = ∑ x ∈ T, Pr{let a ← ρ}[a = x] := by
    induction T using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.coe_insert, Set.insert_eq,
        measure_union (by simp [ha]) MeasurableSet.of_discrete, Finset.sum_insert ha, ih]
      congr 1
      exact (prEvent_eq_evalDist_singleton ρ a).symm
  have hbound (ρ₁ ρ₂ : ProbComp X) :
      ∑ x : X, g x * Pr{let a ← ρ₁}[a = x] ≤
      ∑ x : X, g x * Pr{let a ← ρ₂}[a = x] + measureETVDist ρ₁ ρ₂ := by
    let T : Finset X := Finset.univ.filter fun x : X =>
      Pr{let a ← ρ₂}[a = x] ≤ Pr{let a ← ρ₁}[a = x]
    calc ∑ x : X, g x * Pr{let a ← ρ₁}[a = x]
        ≤ ∑ x : X, (g x * Pr{let a ← ρ₂}[a = x] +
            (Pr{let a ← ρ₁}[a = x] - Pr{let a ← ρ₂}[a = x])) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : Pr{let a ← ρ₂}[a = x] ≤ Pr{let a ← ρ₁}[a = x]
          · calc g x * Pr{let a ← ρ₁}[a = x]
                = g x * (Pr{let a ← ρ₂}[a = x] +
                    (Pr{let a ← ρ₁}[a = x] - Pr{let a ← ρ₂}[a = x])) := by
                  rw [add_tsub_cancel_of_le hx]
              _ = g x * Pr{let a ← ρ₂}[a = x] +
                    g x * (Pr{let a ← ρ₁}[a = x] - Pr{let a ← ρ₂}[a = x]) := mul_add ..
              _ ≤ g x * Pr{let a ← ρ₂}[a = x] +
                    (Pr{let a ← ρ₁}[a = x] - Pr{let a ← ρ₂}[a = x]) := by
                  refine add_le_add_right ?_ _
                  simpa using mul_le_mul_left (hg x) _
          · exact (mul_le_mul_right (le_of_not_ge hx) (g x)).trans le_self_add
      _ = (∑ x : X, g x * Pr{let a ← ρ₂}[a = x]) +
            ∑ x : X, (Pr{let a ← ρ₁}[a = x] - Pr{let a ← ρ₂}[a = x]) :=
          Finset.sum_add_distrib
      _ ≤ (∑ x : X, g x * Pr{let a ← ρ₂}[a = x]) + measureETVDist ρ₁ ρ₂ := by
          refine add_le_add_right ?_ _
          have h1 : ∑ x : X, (Pr{let a ← ρ₁}[a = x] - Pr{let a ← ρ₂}[a = x]) =
              ∑ x ∈ T, (Pr{let a ← ρ₁}[a = x] - Pr{let a ← ρ₂}[a = x]) :=
            (Finset.sum_subset (Finset.subset_univ T) fun x _ hx => by
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
              exact tsub_eq_zero_of_le hx.le).symm
          have hadd : (∑ x ∈ T, (Pr{let a ← ρ₁}[a = x] - Pr{let a ← ρ₂}[a = x])) +
              𝒟[ρ₂] (T : Set X) = 𝒟[ρ₁] (T : Set X) := by
            rw [hfin_sum ρ₂ T, hfin_sum ρ₁ T, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x hx =>
              tsub_add_cancel_of_le (Finset.mem_filter.1 hx).2
          have hle1 : 𝒟[ρ₁] (T : Set X) ≤ 𝒟[ρ₂] (T : Set X) + measureETVDist ρ₁ ρ₂ :=
            (ENNReal.absDiff_le_iff.1
              (measure_absDiff_apply_le_measureETVDist ρ₁ ρ₂ MeasurableSet.of_discrete)).1
          rw [h1]
          have hfinT : 𝒟[ρ₂] (T : Set X) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.one_ne_top
              ((measure_mono (Set.subset_univ _)).trans (evalDist_apply_univ_le_one ρ₂))
          exact (ENNReal.add_le_add_iff_right hfinT).1 (by
            rwa [hadd, add_comm (measureETVDist ρ₁ ρ₂)])
  exact ENNReal.absDiff_le_iff.2 ⟨hbound μ ν, measureETVDist_comm ν μ ▸ hbound ν μ⟩

/-- A program that reads no new keys outside `c` has event probabilities independent of the
fallback table. -/
private theorem exists_prEvent_of_readsAtMostNew_zero [DecidableEq D]
    (p : OracleComp (unifSpec + ofFn R) α) (c : (ofFn R).QueryCache)
    (hp : ReadsAtMostNew 0 c p)
    (E : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop) :
    ∃ g : ℝ≥0∞, g ≤ 1 ∧ ∀ f : (d : D) → R d,
      Pr{let z ← fixedTableLoggedRun p f c}[E z] = g := by
  induction p using OracleComp.inductionOn generalizing c E with
  | pure a =>
    by_cases hE : E ((a, []), c)
    · exact ⟨1, le_rfl, fun f => by simp [fixedTableLoggedRun_pure, hE]⟩
    · exact ⟨0, zero_le_one, fun f => by simp [fixedTableLoggedRun_pure, hE]⟩
  | query_bind t k ih =>
    cases t with
    | inl n =>
      choose g hg1 hg using fun u => ih u c (fun f z hz => hp f z (by
        rw [fixedTableLoggedRun_uniformQuery_bind, mem_support_bind_iff]
        exact ⟨u, by simp, hz⟩)) E
      have hsum_inv : ∑ _u : Fin (n + 1), (n + 1 : ℝ≥0∞)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one,
          ENNReal.mul_inv_cancel (by simp) (by finiteness)]
      refine ⟨∑ u : Fin (n + 1), (n + 1 : ℝ≥0∞)⁻¹ * g u, ?_, fun f => ?_⟩
      · calc _ ≤ ∑ u : Fin (n + 1), (n + 1 : ℝ≥0∞)⁻¹ * 1 :=
              Finset.sum_le_sum fun u _ => mul_le_mul_right (hg1 u) _
          _ = 1 := by simpa using hsum_inv
      · rw [fixedTableLoggedRun_uniformQuery_bind, prEvent_bind_eq_sum_fintype]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hg u f]
        congr 1
        have hu : Pr{let x ← ($ᵗ (Fin (n + 1)) : ProbComp (Fin (n + 1)))}[x = u] =
            (n + 1 : ℝ≥0∞)⁻¹ := by
          simpa [Nat.card_eq_fintype_card] using
            (SampleableType.prEvent_uniformSample_eq_singleton_natCard u)
        exact hu
    | inr d =>
      cases hd : c d with
      | none =>
        have hpos : ∀ f : (d : D) → R d, False := fun f => by
          obtain ⟨z, hz⟩ := support_nonempty
            (fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) f c)
          have hle := hp f z hz
          rw [fixedTableLoggedRun_hashQuery_bind, support_map] at hz
          obtain ⟨y, -, rfl⟩ := hz
          have hmem : d ∈ newQueryKeys c (⟨d, completeTable c f d⟩ :: y.1.2) := by
            simp [newQueryKeys, hd]
          exact Nat.not_succ_le_zero _ ((Finset.card_pos.2 ⟨d, hmem⟩).trans_le hle)
        by_cases hne : Nonempty ((d : D) → R d)
        · obtain ⟨f⟩ := hne; exact (hpos f).elim
        · exact ⟨0, zero_le_one, fun f => (hne ⟨f⟩).elim⟩
      | some v =>
        have hcc : c.cacheQuery d v = c := QueryCache.ext fun i => by
          by_cases hi : i = d
          · subst hi; simp [hd]
          · simp [hi]
        obtain ⟨g, hg1, hg⟩ := ih v c (fun f z hz => by
          have hmem : ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2) ∈
              support (fixedTableLoggedRun
                (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) f c) := by
            rw [fixedTableLoggedRun_hashQuery_bind, support_map]
            have hct : completeTable c f d = v := by simp [completeTable, hd]
            exact ⟨z, by simpa [hct, hcc] using hz, by simp [hct]⟩
          refine (Finset.card_le_card fun i hi => ?_).trans (hp f _ hmem)
          simp only [mem_newQueryKeys, freshKeysOfLog_cons, Finset.mem_insert] at hi ⊢
          exact ⟨Or.inr hi.1, hi.2⟩) (fun z => E ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2))
        refine ⟨g, hg1, fun f => ?_⟩
        rw [fixedTableLoggedRun_hashQuery_bind, prEvent_map]
        have hct : completeTable c f d = v := by simp [completeTable, hd]
        simpa [hct, hcc] using hg f

/-- Base case `r = 1` of the adaptive bound: a fresh query `d` whose continuations read no
additional new keys depends only on the single subset `insert d s_c`. -/
private theorem event_diff_fresh_one_le [DecidableEq D]
    {q : ℕ} {ε : ℝ≥0∞} {μ ν : ProbComp ((d : D) → R d)}
    (h : ApproxAgreeOnRestrictions q ε μ ν)
    (hM : ∀ d, Finite (R d))
    (c : (ofFn R).QueryCache) (s_c : Finset D) (hc : HasCacheSupport c s_c)
    (d : D) (hd : c d = none) (hsc : (insert d s_c).card ≤ q)
    (k : R d → OracleComp (unifSpec + ofFn R) α)
    (hk0 : ∀ v : R d, ReadsAtMostNew 0 (c.cacheQuery d v) (k v))
    (E : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop) :
    ENNReal.absDiff
      Pr{let f ← μ;
          let z ← fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) f c}[
        MatchesCache c f ∧ E z]
      Pr{let f ← ν;
          let z ← fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) f c}[
        MatchesCache c f ∧ E z] ≤ ε := by
  classical
  choose gv hgv1 hgv using fun v =>
    exists_prEvent_of_readsAtMostNew_zero (k v) (c.cacheQuery d v)
      (hk0 v) (fun z => E ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2))
  let s' := insert d s_c
  let : ∀ i : s', Fintype (R i.val) := fun i =>
    letI := hM i.val; Fintype.ofFinite (R i.val)
  let : Fintype ((i : s') → R i.val) := inferInstance
  let : MeasurableSpace ((i : s') → R i.val) := ⊤
  let wt : ((i : s') → R i.val) → ℝ≥0∞ := fun u =>
    if (∀ i : s_c, c i.val = some (u ⟨i.val, Finset.mem_insert_of_mem i.property⟩))
    then gv (u ⟨d, Finset.mem_insert_self d s_c⟩) else 0
  have hwt_le : ∀ u, wt u ≤ 1 := fun u => by
    dsimp only [wt]
    split_ifs
    · exact hgv1 _
    · exact zero_le_one
  have hprob (ρ : ProbComp ((d : D) → R d)) :
      Pr{let f ← ρ;
          let z ← fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) f c}[
        MatchesCache c f ∧ E z] =
      ∑ u : ((i : s') → R i.val), wt u * Pr{let a ← s'.restrict <$> ρ}[a = u] := by
    rw [prEvent_bind_eq_tsum_prEvent]
    have hpt (f : (d : D) → R d) :
        Pr{let z ← fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) f c}[
          MatchesCache c f ∧ E z] =
        wt (s'.restrict f) := by
      rw [fixedTableLoggedRun_hashQuery_bind, prEvent_map]
      have hct : completeTable c f d = f d := by simp [completeTable, hd]
      have hm : MatchesCache c f ↔ ∀ i : s_c, c i.val = some (f i.val) := by
        constructor
        · intro hmf i
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hc i.val).2 i.property)
          rw [hmf i.val v hv, hv]
        · intro hu i v hi
          have his : i ∈ s_c := (hc i).1 (by simp [hi])
          have := hu ⟨i, his⟩
          rw [hi] at this
          exact (Option.some.inj this).symm
      dsimp only [wt, Finset.restrict]
      simp only [hct, hm]
      split_ifs with hmf
      · simpa [hmf] using hgv (f d) f
      · have hmf' : ¬ ∀ a ∈ s_c, c a = some (f a) :=
          fun hh => hmf fun i => hh i.val i.property
        simp [hmf']
    simp_rw [hpt]
    have hsum (u : ((i : s') → R i.val)) :
        Pr{let a ← s'.restrict <$> ρ}[a = u] =
        ∑' f, if s'.restrict f = u then Pr{let a ← ρ}[a = f] else 0 := by
      rw [prEvent_map, prEvent_eq_tsum_ite]
    simp_rw [hsum, ← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_congr fun f => ?_
    rw [Finset.sum_eq_single (s'.restrict f)]
    · simp [mul_comm]
    · intro u _ hne; simp [Ne.symm hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [hprob μ, hprob ν]
  exact (absDiff_sum_le_measureETVDist _ _ wt hwt_le).trans (h s' hsc)

/-- Inductive step `r = r'' + 2` of the adaptive bound: split on the reply `v : R d` and sum. -/
private theorem event_diff_fresh_succ_le [DecidableEq D]
    {M r'' : ℕ} {ε : ℝ≥0∞} {μ ν : ProbComp ((d : D) → R d)}
    (c : (ofFn R).QueryCache) (d : D) (hd : c d = none)
    [Fintype (R d)] (hcardR : Fintype.card (R d) ≤ M)
    (k : R d → OracleComp (unifSpec + ofFn R) α)
    (E : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop)
    (hterm : ∀ v : R d,
      ENNReal.absDiff
        Pr{let f ← μ; let z ← fixedTableLoggedRun (k v) f (c.cacheQuery d v)}[
          MatchesCache (c.cacheQuery d v) f ∧ E ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2)]
        Pr{let f ← ν; let z ← fixedTableLoggedRun (k v) f (c.cacheQuery d v)}[
          MatchesCache (c.cacheQuery d v) f ∧ E ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2)] ≤
      (M : ℝ≥0∞) ^ r'' * ε) :
    ENNReal.absDiff
      Pr{let f ← μ;
          let z ← fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) f c}[
        MatchesCache c f ∧ E z]
      Pr{let f ← ν;
          let z ← fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) f c}[
        MatchesCache c f ∧ E z] ≤ (M : ℝ≥0∞) ^ (r'' + 1) * ε := by
  have hrew (ρ : ProbComp ((d : D) → R d)) :
      Pr{let f ← ρ;
          let z ← fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) f c}[
        MatchesCache c f ∧ E z] =
      ∑ v : R d, Pr{let f ← ρ; let z ← fixedTableLoggedRun (k v) f (c.cacheQuery d v)}[
        MatchesCache (c.cacheQuery d v) f ∧ E ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2)] := by
    simp_rw [prEvent_bind_eq_tsum_prEvent]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_congr fun f => ?_
    rw [fixedTableLoggedRun_hashQuery_bind, prEvent_map]
    have hct : completeTable c f d = f d := by simp [completeTable, hd]
    simp_rw [hct, matchesCache_cacheQuery_of_none hd, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single (f d)]
    · simp
    · intro v _ hne; simp [Ne.symm hne]
    · intro hn; exact absurd (Finset.mem_univ (f d)) hn
  rw [hrew μ, hrew ν]
  have hsum (ρ₁ ρ₂ : ProbComp ((d : D) → R d))
      (hs : ∀ v : R d,
        Pr{let f ← ρ₁; let z ← fixedTableLoggedRun (k v) f (c.cacheQuery d v)}[
          MatchesCache (c.cacheQuery d v) f ∧ E ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2)] ≤
        Pr{let f ← ρ₂; let z ← fixedTableLoggedRun (k v) f (c.cacheQuery d v)}[
          MatchesCache (c.cacheQuery d v) f ∧ E ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2)] +
          (M : ℝ≥0∞) ^ r'' * ε) :
      ∑ v : R d, Pr{let f ← ρ₁; let z ← fixedTableLoggedRun (k v) f (c.cacheQuery d v)}[
        MatchesCache (c.cacheQuery d v) f ∧ E ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2)] ≤
      ∑ v : R d, Pr{let f ← ρ₂; let z ← fixedTableLoggedRun (k v) f (c.cacheQuery d v)}[
        MatchesCache (c.cacheQuery d v) f ∧ E ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2)] +
        (M : ℝ≥0∞) ^ (r'' + 1) * ε := by
    calc _ ≤ ∑ v : R d,
          (Pr{let f ← ρ₂; let z ← fixedTableLoggedRun (k v) f (c.cacheQuery d v)}[
            MatchesCache (c.cacheQuery d v) f ∧ E ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2)] +
            (M : ℝ≥0∞) ^ r'' * ε) := Finset.sum_le_sum fun v _ => hs v
      _ = (∑ v : R d,
            Pr{let f ← ρ₂; let z ← fixedTableLoggedRun (k v) f (c.cacheQuery d v)}[
              MatchesCache (c.cacheQuery d v) f ∧ E ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2)]) +
          (Fintype.card (R d) : ℝ≥0∞) * ((M : ℝ≥0∞) ^ r'' * ε) := by
          simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ v : R d,
            Pr{let f ← ρ₂; let z ← fixedTableLoggedRun (k v) f (c.cacheQuery d v)}[
              MatchesCache (c.cacheQuery d v) f ∧ E ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2)]) +
          (M : ℝ≥0∞) ^ (r'' + 1) * ε := by
          rw [pow_succ', mul_assoc]
          refine add_le_add_right ?_ _
          exact mul_le_mul_left (by exact_mod_cast hcardR) _
  exact ENNReal.absDiff_le_iff.2
    ⟨hsum μ ν fun v => (ENNReal.absDiff_le_iff.1 (hterm v)).1,
     hsum ν μ fun v => (ENNReal.absDiff_le_iff.1 (hterm v)).2⟩

/-- **Sharp adaptive bound for approximate agreement.**
Under `ApproxAgreeOnRestrictions q ε μ ν`, if every reply type has cardinality at most `M`
(with `1 ≤ M`), any adaptive reader reading at most `r` new keys outside `c` (with
`s_c.card + r ≤ q`) has joint event difference at most `M ^ (r - 1) * ε`. -/
theorem ApproxAgreeOnRestrictions.event_diff_le_pow_mul [DecidableEq D]
    {q M : ℕ} {ε : ℝ≥0∞} {μ ν : ProbComp ((d : D) → R d)}
    (h : ApproxAgreeOnRestrictions q ε μ ν)
    (hM : ∀ d, Finite (R d) ∧ Nat.card (R d) ≤ M) (hMpos : 1 ≤ M)
    (p : OracleComp (unifSpec + ofFn R) α)
    (c : (ofFn R).QueryCache) (s_c : Finset D) (hc : HasCacheSupport c s_c)
    (r : ℕ) (hr : s_c.card + r ≤ q) (hp : ReadsAtMostNew r c p)
    (E : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop) :
    ENNReal.absDiff
      Pr{let f ← μ; let z ← fixedTableLoggedRun p f c}[MatchesCache c f ∧ E z]
      Pr{let f ← ν; let z ← fixedTableLoggedRun p f c}[MatchesCache c f ∧ E z] ≤
      (M : ℝ≥0∞) ^ (r - 1) * ε := by
  classical
  induction p using OracleComp.inductionOn generalizing c s_c r E with
  | pure a =>
    by_cases hE : E ((a, []), c)
    · have hrew (ρ : ProbComp ((d : D) → R d)) :
          Pr{let f ← ρ; let z ← fixedTableLoggedRun (pure a) f c}[MatchesCache c f ∧ E z] =
          Pr{let f ← ρ}[MatchesCache c f] := by
        simp [fixedTableLoggedRun_pure, hE]
      rw [hrew μ, hrew ν]
      let : MeasurableSpace ((i : s_c) → R i.val) := ⊤
      have hsc : s_c.card ≤ q := by omega
      have hpr (ρ : ProbComp ((d : D) → R d)) :
          Pr{let f ← ρ}[MatchesCache c f] =
          𝒟[s_c.restrict <$> ρ] {u | ∀ i : s_c, c i.val = some (u i)} := by
        rw [← prEvent_eq_evalDist_of_discrete, prEvent_map]
        refine prEvent_congr_of_support _ _ _ fun f _ => ?_
        constructor
        · intro hm i
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hc i.val).2 i.property)
          change c i.val = some (f i.val)
          rw [hm i.val v hv, hv]
        · intro hu d v hd
          have his : d ∈ s_c := (hc d).1 (by simp [hd])
          have := hu ⟨d, his⟩
          change c d = some (f d) at this
          rw [hd] at this
          exact (Option.some.inj this).symm
      rw [hpr μ, hpr ν]
      have hpow : (1 : ℝ≥0∞) ≤ (M : ℝ≥0∞) ^ (r - 1) :=
        one_le_pow₀ (by exact_mod_cast hMpos : (1 : ℝ≥0∞) ≤ M)
      exact (measure_absDiff_apply_le_measureETVDist _ _ .of_discrete).trans
        ((h s_c hsc).trans (by simpa using mul_le_mul_left hpow ε))
    · simp [fixedTableLoggedRun_pure, hE]
  | query_bind t k ih =>
    cases t with
    | inl n =>
      have hsum_inv : ∑ _u : Fin (n + 1), (n + 1 : ℝ≥0∞)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one,
          ENNReal.mul_inv_cancel (by simp) (by finiteness)]
      have hrew (ρ : ProbComp ((d : D) → R d)) :
          Pr{let f ← ρ;
              let z ← fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inl n)) >>= k) f c}[
            MatchesCache c f ∧ E z] =
          ∑ u : Fin (n + 1), (n + 1 : ℝ≥0∞)⁻¹ *
            Pr{let f ← ρ; let z ← fixedTableLoggedRun (k u) f c}[MatchesCache c f ∧ E z] := by
        simp_rw [prEvent_bind_eq_tsum_prEvent, fixedTableLoggedRun_uniformQuery_bind,
          prEvent_bind_eq_sum_fintype, Finset.mul_sum]
        rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun f => ?_
        have hu : Pr{let x ← ($ᵗ (Fin (n + 1)) : ProbComp (Fin (n + 1)))}[x = u] =
            (n + 1 : ℝ≥0∞)⁻¹ := by
          simpa [Nat.card_eq_fintype_card] using
            (SampleableType.prEvent_uniformSample_eq_singleton_natCard u)
        change Pr{let a ← ρ}[a = f] * (Pr{let x ← ($ᵗ (Fin (n + 1)) : ProbComp _)}[x = u] * _) = _
        rw [hu, mul_left_comm]
      rw [hrew μ, hrew ν]
      have hstep_le (u : Fin (n + 1)) :
          ENNReal.absDiff
            Pr{let f ← μ; let z ← fixedTableLoggedRun (k u) f c}[MatchesCache c f ∧ E z]
            Pr{let f ← ν; let z ← fixedTableLoggedRun (k u) f c}[MatchesCache c f ∧ E z] ≤
            (M : ℝ≥0∞) ^ (r - 1) * ε := by
        refine ih u c s_c hc r hr ?_ E
        intro g z hz
        refine hp g z ?_
        rw [fixedTableLoggedRun_uniformQuery_bind, mem_support_bind_iff]
        exact ⟨u, by simp, hz⟩
      have havg (ρ₁ ρ₂ : ProbComp ((d : D) → R d))
          (hs : ∀ u : Fin (n + 1),
            Pr{let f ← ρ₁; let z ← fixedTableLoggedRun (k u) f c}[MatchesCache c f ∧ E z] ≤
            Pr{let f ← ρ₂; let z ← fixedTableLoggedRun (k u) f c}[MatchesCache c f ∧ E z] +
              (M : ℝ≥0∞) ^ (r - 1) * ε) :
          ∑ u : Fin (n + 1), (n + 1 : ℝ≥0∞)⁻¹ *
            Pr{let f ← ρ₁; let z ← fixedTableLoggedRun (k u) f c}[MatchesCache c f ∧ E z] ≤
          ∑ u : Fin (n + 1), (n + 1 : ℝ≥0∞)⁻¹ *
            Pr{let f ← ρ₂; let z ← fixedTableLoggedRun (k u) f c}[MatchesCache c f ∧ E z] +
            (M : ℝ≥0∞) ^ (r - 1) * ε := by
        calc _ ≤ ∑ u : Fin (n + 1), (n + 1 : ℝ≥0∞)⁻¹ *
              (Pr{let f ← ρ₂; let z ← fixedTableLoggedRun (k u) f c}[MatchesCache c f ∧ E z] +
                (M : ℝ≥0∞) ^ (r - 1) * ε) :=
              Finset.sum_le_sum fun u _ => mul_le_mul_right (hs u) _
          _ = (∑ u : Fin (n + 1), (n + 1 : ℝ≥0∞)⁻¹ *
                Pr{let f ← ρ₂; let z ← fixedTableLoggedRun (k u) f c}[MatchesCache c f ∧ E z]) +
              (∑ _u : Fin (n + 1), (n + 1 : ℝ≥0∞)⁻¹) * ((M : ℝ≥0∞) ^ (r - 1) * ε) := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
          _ = _ := by rw [hsum_inv, one_mul]
      exact ENNReal.absDiff_le_iff.2
        ⟨havg μ ν fun u => (ENNReal.absDiff_le_iff.1 (hstep_le u)).1,
         havg ν μ fun u => (ENNReal.absDiff_le_iff.1 (hstep_le u)).2⟩
    | inr d =>
      cases hd : c d with
      | some v =>
        have hcc : c.cacheQuery d v = c := QueryCache.ext fun i => by
          by_cases hi : i = d
          · subst hi; simp [hd]
          · simp [hi]
        have hrew (ρ : ProbComp ((d : D) → R d)) :
            Pr{let f ← ρ;
                let z ← fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) f c}[
              MatchesCache c f ∧ E z] =
            Pr{let f ← ρ; let z ← fixedTableLoggedRun (k v) f c}[
              MatchesCache c f ∧ E ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2)] := by
          simp_rw [prEvent_bind_eq_tsum_prEvent]
          refine tsum_congr fun f => ?_
          congr 1
          rw [fixedTableLoggedRun_hashQuery_bind, prEvent_map]
          have hct : completeTable c f d = v := by simp [completeTable, hd]
          simp [hct, hcc]
        rw [hrew μ, hrew ν]
        refine ih v c s_c hc r hr ?_ _
        intro g z hz
        have hmem : ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2) ∈
            support (fixedTableLoggedRun
              (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) g c) := by
          rw [fixedTableLoggedRun_hashQuery_bind, support_map]
          have hct : completeTable c g d = v := by simp [completeTable, hd]
          exact ⟨z, by simpa [hct, hcc] using hz, by simp [hct]⟩
        refine (Finset.card_le_card fun i hi => ?_).trans (hp g _ hmem)
        simp only [mem_newQueryKeys, freshKeysOfLog_cons, Finset.mem_insert] at hi ⊢
        exact ⟨Or.inr hi.1, hi.2⟩
      | none =>
        have hdn : d ∉ s_c := fun hmem => by
          have := (hc d).2 hmem
          simp [hd] at this
        have hcard_ins : (insert d s_c).card = s_c.card + 1 := Finset.card_insert_of_notMem hdn
        have hfin : Finite (R d) := (hM d).1
        let : Fintype (R d) := Fintype.ofFinite (R d)
        have hcardR : Fintype.card (R d) ≤ M := by
          simpa [Nat.card_eq_fintype_card] using (hM d).2
        have hcont_bound (r' : ℕ) (hrr : r = r' + 1) (v : R d) :
            ReadsAtMostNew r' (c.cacheQuery d v) (k v) := by
          intro g z hz
          have hmem : ((z.1.1, ⟨d, v⟩ :: z.1.2), z.2) ∈
              support (fixedTableLoggedRun
                (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k)
                (Function.update g d v) c) := by
            rw [fixedTableLoggedRun_hashQuery_bind, support_map]
            have hct : completeTable c (Function.update g d v) d = v := by
              simp [completeTable, hd]
            have heq : fixedTableLoggedRun (k v) (Function.update g d v) (c.cacheQuery d v) =
                fixedTableLoggedRun (k v) g (c.cacheQuery d v) :=
              fixedTableLoggedRun_congr_of_completeTable
                (completeTable_update_of_some (c.cacheQuery d v) g
                  (show (c.cacheQuery d v) d = some v by simp) v)
            refine ⟨z, ?_, ?_⟩
            · rw [hct, heq]
              exact hz
            · dsimp only
              rw [hct]
          have hbound := hp (Function.update g d v) _ hmem
          have hins : insert d (newQueryKeys (c.cacheQuery d v) z.1.2) ⊆
              newQueryKeys c (⟨d, v⟩ :: z.1.2) := by
            intro i hi
            simp only [Finset.mem_insert, mem_newQueryKeys, freshKeysOfLog_cons] at hi ⊢
            rcases hi with rfl | ⟨hfi, hci⟩
            · exact ⟨Or.inl rfl, hd⟩
            · have hne : i ≠ d := fun he => by subst he; simp at hci
              exact ⟨Or.inr hfi, by simpa [hne] using hci⟩
          have hdnot : d ∉ newQueryKeys (c.cacheQuery d v) z.1.2 := by
            simp [newQueryKeys]
          have hle := (Finset.card_insert_of_notMem hdnot).symm.trans_le
            ((Finset.card_le_card hins).trans hbound)
          omega
        cases r with
        | zero =>
          have hzero : ∀ g : (d : D) → R d, False := fun g => by
            obtain ⟨z, hz⟩ := support_nonempty
              (fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) g c)
            have hle := hp g z hz
            rw [fixedTableLoggedRun_hashQuery_bind, support_map] at hz
            obtain ⟨y, -, rfl⟩ := hz
            have hmem : d ∈ newQueryKeys c (⟨d, completeTable c g d⟩ :: y.1.2) := by
              simp [newQueryKeys, hd]
            exact Nat.not_succ_le_zero _ ((Finset.card_pos.2 ⟨d, hmem⟩).trans_le hle)
          obtain ⟨g, -⟩ := support_nonempty μ
          exact (hzero g).elim
        | succ r' =>
          cases r' with
          | zero =>
            simpa using event_diff_fresh_one_le h (fun i => (hM i).1) c s_c hc d hd
              (by omega) k (hcont_bound 0 rfl) E
          | succ r'' =>
            exact event_diff_fresh_succ_le c d hd hcardR k E fun v =>
              ih v (c.cacheQuery d v) (insert d s_c) (hc.cacheQuery d v) (r'' + 1)
                (by omega) (hcont_bound (r'' + 1) rfl v) _

/-- **Adaptive TV bound for `ReadsAtMost q` programs.**
Under `ApproxAgreeOnRestrictions q ε μ ν`, if every reply type has at most `M` elements,
every adaptive reader reading at most `q` distinct keys has total variation distance at most
`M ^ (q - 1) * ε`. -/
theorem ApproxAgreeOnRestrictions.measureETVDist_le_pow_mul [DecidableEq D]
    [MeasurableSpace β] {q M : ℕ} {ε : ℝ≥0∞} {μ ν : ProbComp ((d : D) → R d)}
    (h : ApproxAgreeOnRestrictions q ε μ ν)
    (hM : ∀ d, Finite (R d) ∧ Nat.card (R d) ≤ M) (hMpos : 1 ≤ M)
    {p : OracleComp (unifSpec + ofFn R) α} (hp : ReadsAtMost q p)
    (view : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → β) :
    measureETVDist
      (view <$> (μ >>= fun f => fixedTableLoggedRun p f ∅))
      (view <$> (ν >>= fun f => fixedTableLoggedRun p f ∅)) ≤
      (M : ℝ≥0∞) ^ (q - 1) * ε := by
  refine iSup_le fun A => ?_
  have hev (ρ : ProbComp ((d : D) → R d)) :
      𝒟[view <$> (ρ >>= fun f => fixedTableLoggedRun p f ∅)] A.val =
      Pr{let f ← ρ; let z ← fixedTableLoggedRun p f ∅}[
        MatchesCache (∅ : (ofFn R).QueryCache) f ∧ view z ∈ A.val] := by
    have h1 := prEvent_eq_evalDist (view <$> (ρ >>= fun f => fixedTableLoggedRun p f ∅))
      (· ∈ A.val) A.property.mem
    rw [Set.ofPred_mem_eq] at h1
    rw [← h1, prEvent_map]
    simp [matchesCache_empty]
  rw [hev μ, hev ν]
  exact h.event_diff_le_pow_mul hM hMpos p ∅ ∅ hasCacheSupport_empty q (by simp)
    (hp.toReadsAtMostNew ∅) (fun z => view z ∈ A.val)

/-! ## Sharp `q = 2, ε = 1/4, TV = 1/2` separation -/

/-- The skewed distribution on `Fin 3 → Bool`: the cell chosen by bit `0` is always `false`. -/
@[expose] def skewTable : ProbComp (Fin 3 → Bool) :=
  (fun u : Bool × Bool × Bool => ![u.1, !u.1 && u.2.1, u.1 && u.2.1]) <$>
    ($ᵗ (Bool × Bool × Bool))

/-- The uniform distribution on `Fin 3 → Bool`. -/
@[expose] def flatTable : ProbComp (Fin 3 → Bool) :=
  (fun u : Bool × Bool × Bool => ![u.1, u.2.1, u.2.2]) <$>
    ($ᵗ (Bool × Bool × Bool))

/-- Query cell `i` of `Fin 3 →ₒ Bool`. -/
@[expose] def readBit (i : Fin 3) : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) Bool :=
  liftM ((unifSpec + (Fin 3 →ₒ Bool)).query (.inr i))

/-- Adaptive two-key reader: query `0`, then query `1` if `0` returned `true` and `2` otherwise. -/
@[expose] def adaptiveParityReader : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) Bool := do
  let b ← readBit 0
  readBit (if b then 1 else 2)

/-- `adaptiveParityReader` reads at most two distinct keys. -/
theorem readsAtMost_adaptiveParityReader :
    ReadsAtMost (R := fun _ : Fin 3 => Bool) 2 adaptiveParityReader := by
  intro g z hz
  rw [adaptiveParityReader, readBit, fixedTableLoggedRun_hashQuery_bind, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [readBit, fixedTableLoggedRun_hashQuery_eq_pure, mem_support_pure_iff] at hy
  subst hy
  cases completeTable ∅ g 0 <;> simp [freshKeysOfLog]

/-- Every fixed pair of coordinates of `skewTable` and `flatTable` has TV distance at most `1/4`. -/
theorem approxAgree_skewTable_flatTable :
    ApproxAgreeOnRestrictions (R := fun _ : Fin 3 => Bool) 2 (1 / 4) skewTable flatTable := by
  classical
  have pair_exists : ∀ s : Finset (Fin 3), s.card ≤ 2 →
      ∃ i j : Fin 3, ∀ k ∈ s, k = i ∨ k = j := by decide
  have count_pair : ∀ (i j : Fin 3) (B : Bool × Bool → Bool),
      (Finset.univ.filter fun u : Bool × Bool × Bool =>
          B ((![u.1, !u.1 && u.2.1, u.1 && u.2.1] : Fin 3 → Bool) i,
             (![u.1, !u.1 && u.2.1, u.1 && u.2.1] : Fin 3 → Bool) j)).card ≤
        (Finset.univ.filter fun u : Bool × Bool × Bool =>
          B ((![u.1, u.2.1, u.2.2] : Fin 3 → Bool) i,
             (![u.1, u.2.1, u.2.2] : Fin 3 → Bool) j)).card + 2 ∧
      (Finset.univ.filter fun u : Bool × Bool × Bool =>
          B ((![u.1, u.2.1, u.2.2] : Fin 3 → Bool) i,
             (![u.1, u.2.1, u.2.2] : Fin 3 → Bool) j)).card ≤
        (Finset.univ.filter fun u : Bool × Bool × Bool =>
          B ((![u.1, !u.1 && u.2.1, u.1 && u.2.1] : Fin 3 → Bool) i,
             (![u.1, !u.1 && u.2.1, u.1 && u.2.1] : Fin 3 → Bool) j)).card + 2 := by decide
  intro s hs
  let : MeasurableSpace ((i : s) → Bool) := ⊤
  obtain ⟨i, j, hij⟩ := pair_exists s hs
  refine iSup_le fun A => ENNReal.absDiff_le_iff.2 ?_
  let B : Bool × Bool → Bool := fun p =>
    decide ((fun k : s => if k.val = i then p.1 else if k.val = j then p.2 else false) ∈ A.val)
  have hB (f : Fin 3 → Bool) : decide (s.restrict f ∈ A.val) = B (f i, f j) := by
    dsimp only [B]
    congr 1
    have heq : s.restrict f =
        fun k : s => if k.val = i then f i else if k.val = j then f j else false := by
      funext ⟨k, hk⟩
      rcases hij k hk with rfl | rfl
      · simp
      · by_cases hki : k = i <;> simp [hki]
    exact congrArg (· ∈ A.val) heq
  have hc := count_pair i j B
  have mass (table : Bool × Bool × Bool → Fin 3 → Bool) :
      𝒟[s.restrict <$> (table <$> ($ᵗ (Bool × Bool × Bool)))] A.val =
      (Finset.univ.filter fun u : Bool × Bool × Bool => B (table u i, table u j)).card / 8 := by
    have h := prEvent_eq_evalDist (s.restrict <$> (table <$> ($ᵗ (Bool × Bool × Bool))))
      (· ∈ A.val) A.property.mem
    rw [Set.ofPred_mem_eq] at h
    rw [← h, prEvent_map, prEvent_map, SampleableType.prEvent_uniformSample]
    have hiff (u : Bool × Bool × Bool) :
        s.restrict (table u) ∈ A.val ↔ B (table u i, table u j) = true := by
      have hd' := hB (table u)
      exact Iff.of_eq (by simpa only [decide_eq_true_eq] using congrArg (· = true) hd')
    have hcard : (Finset.univ.filter fun u : Bool × Bool × Bool =>
          s.restrict (table u) ∈ A.val).card =
        (Finset.univ.filter fun u : Bool × Bool × Bool =>
          B (table u i, table u j) = true).card := by
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff u
    rw [hcard]
    norm_num
  rw [skewTable, flatTable, mass, mass,
    show (1 / 4 : ℝ≥0∞) = 2 / 8 by rw [ENNReal.div_eq_div_iff] <;> norm_num,
    ENNReal.div_add_div_same, ENNReal.div_add_div_same]
  exact ⟨ENNReal.div_le_div_right (by exact_mod_cast hc.1) _,
    ENNReal.div_le_div_right (by exact_mod_cast hc.2) _⟩

/-- **Factor-of-two separation for approximate agreement.**
There exist two distributions on `Fin 3 → Bool` within `1/4` total variation distance on every
pair of keys, and an adaptive two-key reader achieving total variation distance at least `1/2`. -/
theorem exists_approxAgree_two_quarter_adaptive_half :
    ∃ (μ ν : ProbComp (Fin 3 → Bool)) (p : OracleComp (unifSpec + (Fin 3 →ₒ Bool)) Bool),
      ApproxAgreeOnRestrictions (R := fun _ : Fin 3 => Bool) 2 (1 / 4) μ ν ∧
      ReadsAtMost (R := fun _ : Fin 3 => Bool) 2 p ∧
      1 / 2 ≤ measureETVDist
        ((fun z => z.1.1) <$> (ν >>= fun f => fixedTableLoggedRun p f ∅))
        ((fun z => z.1.1) <$> (μ >>= fun f => fixedTableLoggedRun p f ∅)) := by
  refine ⟨skewTable, flatTable, adaptiveParityReader,
    approxAgree_skewTable_flatTable, readsAtMost_adaptiveParityReader, ?_⟩
  have out_eq (table : Bool × Bool × Bool → Fin 3 → Bool) :
      (fun z => z.1.1) <$> ((table <$> ($ᵗ (Bool × Bool × Bool))) >>=
          fun f => fixedTableLoggedRun adaptiveParityReader f ∅) =
      (fun u => table u (if table u 0 then 1 else 2)) <$> ($ᵗ (Bool × Bool × Bool)) := by
    rw [bind_map_left, map_bind, map_eq_pure_bind]
    refine bind_congr fun u => ?_
    rw [fst_fst_map_fixedTableLoggedRun, completeTable_empty]
    have step (i : Fin 3) : unifFwdAnswerImpl (QueryImpl.ofFn (table u)) (.inr i) =
        pure (table u i) := rfl
    cases h : table u 0 <;> simp [adaptiveParityReader, readBit, step, h]
  have hskew : Pr{let b ← (fun z => z.1.1) <$> (skewTable >>=
      fun f => fixedTableLoggedRun adaptiveParityReader f ∅)}[b = true] = 0 := by
    rw [skewTable, out_eq, prEvent_map, SampleableType.prEvent_uniformSample_eq_zero_iff]
    decide
  have hflat : Pr{let b ← (fun z => z.1.1) <$> (flatTable >>=
      fun f => fixedTableLoggedRun adaptiveParityReader f ∅)}[b = true] = 1 / 2 := by
    rw [flatTable, out_eq, prEvent_map,
      show (1 / 2 : ℝ≥0∞) = (4 : ℕ) / (Fintype.card (Bool × Bool × Bool) : ℝ≥0∞) by
        rw [ENNReal.div_eq_div_iff] <;> norm_num,
      SampleableType.prEvent_uniformSample_eq_div_iff]
    decide
  have hbound := prEvent_le_prEvent_add_measureETVDist
    ((fun z => z.1.1) <$> (flatTable >>= fun f => fixedTableLoggedRun adaptiveParityReader f ∅))
    ((fun z => z.1.1) <$> (skewTable >>= fun f => fixedTableLoggedRun adaptiveParityReader f ∅))
    (· = true) .of_discrete
  rw [hflat, hskew, zero_add] at hbound
  exact hbound

end OracleComp
