/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.CommitmentScheme.Hiding.LoggingBounds.Average
public import VCVio.OracleComp.Constructions.SpotCheck
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import VCVio.OracleComp.QueryTracking.RunLog
import VCVio.OracleComp.SimSemantics.StateT.Measure
import VCVio.OracleComp.Coercions.SubSpec.Measure
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.OracleComp.EvalDist.Sum

/-!
# Hiding with an independent commitment

A world pairs a uniform oracle table with a separate uniform challenge. The ideal client
uses that challenge and the same table before and after it. Exchange the challenge with
the real entry when the first phase avoided the hidden salt. This is an involution, and
both outcomes agree when neither phase of the ideal execution read that salt.
-/

public section

namespace HidingAdversary

open OracleComp OracleSpec Finset Polynomial MeasureTheory
open scoped ENNReal

variable {M S C X : Type} [DecidableEq M] [DecidableEq S] {t : ℕ}
  (A : HidingAdversary M S C X t)

/-- The second coordinate is sampled independently of the entire table. -/
abbrev World (M S C : Type) := ((M × S) → C) × C

private abbrev oracle (g : M × S → C) : QueryImpl (CMOracle M S C) Id :=
  QueryImpl.ofFn g

/-- Both adversary phases use the same oracle and receive a supplied challenge. -/
@[expose] def client (c : C) : OracleComp (CMOracle M S C) Bool := do
  let (_, aux) ← A.choose
  A.distinguish aux c

/-- Sample an independent commitment outside the cache. The two client phases then
share a single initially empty cache. The address of the raw uniform draw is immaterial. -/
@[expose] def independent [Inhabited M] [Inhabited S] :
    OracleComp (HidingAvgSpec M S C) Bool :=
  OracleComp.liftComp (do
    let c ← (liftM ((CMOracle M S C).query (default, default)) : OracleComp (CMOracle M S C) C)
    (simulateQ cachingOracle (A.client c)).run' ∅) (HidingAvgSpec M S C)

/-- Real output under a fixed table. -/
@[expose] def real (s : S) (w : World M S C) : Bool :=
  evalWithAnswerFn (QueryImpl.ofFn w.1) (hidingOa A s)

/-- The independent challenge never populates the table. -/
@[expose] def ideal (w : World M S C) : Bool :=
  evalWithAnswerFn (QueryImpl.ofFn w.1) (A.client w.2)

/-- The actual distinct salts read in both phases, excluding the challenge. -/
@[expose] def touched (w : World M S C) : Finset S :=
  ((runLog (QueryImpl.ofFn w.1) (A.client w.2)).map (fun e => e.1.2)).toFinset

private def fresh (s : S) (g : M × S → C) : Prop :=
  ∀ e ∈ runLog (oracle g) A.choose, e.1.2 ≠ s

private noncomputable def exchange (s : S) (w : World M S C) : World M S C := by
  classical
  let key := ((evalWithAnswerFn (oracle w.1) A.choose).1, s)
  exact if A.fresh s w.1 then (Function.update w.1 key w.2, w.1 key) else w

private theorem choose_stable (s : S) (g : M × S → C) (hf : A.fresh s g) (m : M) (c : C) :
    let g' := Function.update g (m, s) c
    evalWithAnswerFn (oracle g') A.choose = evalWithAnswerFn (oracle g) A.choose ∧
      A.fresh s g' := by
  intro g'
  have hagree : ∀ e ∈ runLog (oracle g) A.choose, oracle g e.1 = oracle g' e.1 := by
    intro e he
    exact (Function.update_of_ne (show e.1 ≠ (m,s) from
      fun h => hf e he (congrArg Prod.snd h)) c g).symm
  refine ⟨(evalWithAnswerFn_eq_of_forall_mem_runLog hagree).symm, ?_⟩
  unfold fresh
  rw [← runLog_eq_of_forall_mem_runLog hagree]
  exact hf

private theorem twice (s : S) : Function.Involutive (A.exchange s) := by
  rintro ⟨g,c⟩
  by_cases hf : A.fresh s g
  · let m := (evalWithAnswerFn (oracle g) A.choose).1
    obtain ⟨he, hf'⟩ := A.choose_stable s g hf m c
    dsimp [m] at he hf'
    simp only [exchange, hf, hf', ite_true, he, Function.update_idem, Function.update_eq_self,
      Function.update_self]
  · simp [exchange, hf]

private theorem budget [Inhabited C] (s : S) (c : C) : IsTotalQueryBound (A.client c) t := by
  suffices ∀ (p : OracleComp (CMOracle M S C) (M × X)) (n : ℕ),
      IsTotalQueryBound (p >>= fun x =>
        liftM ((CMOracle M S C).query (x.1,s)) >>= A.distinguish x.2) (n+1) →
      IsTotalQueryBound (p >>= fun x => A.distinguish x.2 c) n from
    this A.choose t (A.totalBound s)
  intro p
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro n h
    rw [pure_bind, isTotalQueryBound_query_bind_iff] at h
    simpa using h.2 c
  | query_bind u f ih =>
    intro n h
    rw [bind_assoc, isTotalQueryBound_query_bind_iff] at h
    rw [bind_assoc, isTotalQueryBound_query_bind_iff]
    have hn : 0 < n := by
      by_contra! hzero
      have h' := h.2 (default : C)
      rw [show n + 1 - 1 = 0 by omega] at h'
      exact not_isTotalQueryBound_bind_query_prefix_zero h'
    exact ⟨hn, fun y => ih y (n-1) (by rw [Nat.sub_add_cancel hn]; simpa using h.2 y)⟩

/-- Repeated reads, even at different messages, charge each salt at most once. -/
theorem card_touched_le [Inhabited S] [Inhabited C] (w : World M S C) :
    (A.touched w).card ≤ t := by
  unfold touched
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  suffices ∀ (p : OracleComp (CMOracle M S C) Bool) (n : ℕ),
      IsTotalQueryBound p n → (runLog (oracle w.1) p).length ≤ n from
    this _ _ (A.budget default w.2)
  intro p
  induction p using OracleComp.inductionOn with
  | pure => simp
  | query_bind u f ih =>
    intro n h
    rw [isTotalQueryBound_query_bind_iff] at h
    rw [runLog_query_bind, List.length_cons]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih _ _ (h.2 _)) (Nat.sub_lt h.1 Nat.one_pos))


private def charges (s : S) (l : QueryLog (CMOracle M S C)) :=
  l.countP fun e => e.1.2 == s

private theorem misses_le_reads [Fintype C] [Inhabited C] {Y : Type}
    (p : OracleComp (CMOracle M S C) Y) (s : S)
    (cache : (CMOracle M S C).QueryCache) (n : ℕ) :
    Pr{let z ← (simulateQ (hidingImpl₁ s) p).run (cache,n)}[hidingBad z.2] ≤
      Pr{let z ← (simulateQ cachingOracle p.withQueryLog).run cache}[
        2 ≤ n + charges s z.1.2] := by
  induction p using OracleComp.inductionOn generalizing cache n with
  | pure y =>
    simp [charges, hidingBad]
  | query_bind ms k ih =>
    simp only [withQueryLog_bind, withQueryLog_query, bind_assoc, pure_bind, simulateQ_bind,
      simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, simulateQ_map, StateT.run_map, hidingImpl₁, StateT.run_get]
    cases hm : cache ms with
    | some u =>
      simp only [QueryImpl.withCaching_run_some _ hm, pure_bind, prEvent_map]
      refine (ih u cache n).trans (prEvent_mono _ _ _ fun z h => ?_)
      simp [charges, List.countP_cons] at h ⊢
      split <;> omega
    | none =>
      simp only [QueryImpl.withCaching_run_none _ hm, bind_map_left, StateT.run_bind,
        StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
      erw [OracleComp.liftM_run_StateT
        (liftM ((CMOracle M S C).query ms) : OracleComp (CMOracle M S C) C) (cache,n)]
      simp only [bind_assoc, pure_bind]
      refine prEvent_bind_mono_of_forall_le (liftM ((CMOracle M S C).query ms) :
        OracleComp (CMOracle M S C) C) _ _ _ _ fun u => ?_
      rw [prEvent_map]
      refine (ih u _ _).trans (prEvent_mono _ _ _ fun z h => ?_)
      simp [charges, List.countP_cons] at h ⊢
      split_ifs at * <;> omega

private theorem agree (s : S) (w : World M S C) (h : s ∉ A.touched w) :
    A.real s (A.exchange s w) = A.ideal w ∧
      charges s (runLog (oracle (A.exchange s w).1) (hidingOa A s)) = 1 := by
  have hn : ∀ e ∈ runLog (oracle w.1) (A.client w.2), e.1.2 ≠ s := by
    intro e he eq
    exact h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, eq⟩))
  have hf : A.fresh s w.1 := by
    intro e he
    apply hn
    rw [client, runLog_bind]
    exact List.mem_append_left _ he
  let m := (evalWithAnswerFn (oracle w.1) A.choose).1
  let g := Function.update w.1 (m, s) w.2
  have he := (A.choose_stable s w.1 hf m w.2).1
  have hsame : ∀ e ∈ runLog (oracle w.1) (A.client w.2), oracle w.1 e.1 = oracle g e.1 := by
    intro e he
    change w.1 e.1 = g e.1
    exact (Function.update_of_ne (show e.1 ≠ (m,s) from
      fun eq => hn e he (congrArg Prod.snd eq)) w.2 w.1).symm
  constructor
  · have hclient : A.ideal w = evalWithAnswerFn (oracle g) (A.client w.2) :=
      evalWithAnswerFn_eq_of_forall_mem_runLog hsame
    rw [hclient]
    simp only [real, exchange, hf, ite_true]
    change evalWithAnswerFn (oracle g) (hidingOa A s) = _
    rw [hidingOa, client, evalWithAnswerFn_bind, evalWithAnswerFn_bind, he,
      evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query]
    change evalWithAnswerFn _ (A.distinguish _ (g (m,s))) = _
    rw [show g (m,s) = w.2 from Function.update_self _ _ _]
    change evalWithAnswerFn (oracle g) (A.distinguish _ _) =
      evalWithAnswerFn (oracle g) (A.distinguish (evalWithAnswerFn (oracle g) A.choose).2 w.2)
    rw [he]
  · have hc : charges s (runLog (oracle g) (A.client w.2)) = 0 := by
      rw [← runLog_eq_of_forall_mem_runLog hsame, charges, List.countP_eq_zero]
      exact fun e he => by simp [hn e he]
    simp only [exchange, hf, ite_true]
    change charges s (runLog (oracle g) (hidingOa A s)) = 1
    rw [client, runLog_bind, he] at hc
    rw [hidingOa, runLog_bind, he]
    change charges s (_ ++ runLog (oracle g)
      (liftM ((CMOracle M S C).query (m,s)) >>= A.distinguish _)) = 1
    rw [runLog_query_bind]
    change charges s (_ ++ _ :: runLog (oracle g) (A.distinguish _ (g (m,s)))) = 1
    rw [show g (m,s) = w.2 from Function.update_self _ _ _]
    simp only [charges, List.countP_append, List.countP_cons] at hc ⊢
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [← add_assoc]
    exact congrArg (· + 1) hc

variable [Fintype M] [Fintype S] [SampleableType C]

/-- The real and ideal games disagree only with probability bounded by coverage of the salt.
The first phase may choose the message using the same table. -/
theorem distance_le_hit (s : S) :
    measureETVDist (A.real s <$> ($ᵗ World M S C)) (A.ideal <$> ($ᵗ World M S C)) ≤
      Pr{let w ← $ᵗ World M S C}[s ∈ A.touched w] := by
  let _ : MeasurableSpace (World M S C) := ⊤
  have hperm : A.exchange s <$> ($ᵗ World M S C) =ᵈ ($ᵗ World M S C) := by
    refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
    rw [prEvent_map]
    exact SampleableType.prEvent_uniformSample_equiv (A.twice s).toPerm p
  refine (measureETVDist_map_le_map_add_prEvent_bad ($ᵗ World M S C) ($ᵗ World M S C)
    (A.exchange s) (A.real s) A.ideal (fun w => s ∈ A.touched w) ?_).trans ?_
  · intro a b hab hb
    rw [← (A.agree s b hb).1, ← hab, A.twice s a]
  · rw [(measureETVDist_eq_zero_iff _ _).mpr hperm.evalDist_eq, zero_add]

section

variable [Fintype C]

private theorem cached_eq_uniform [Inhabited C] {Y : Type} [MeasurableSpace Y]
    (p : OracleComp (CMOracle M S C) Y) :
    𝒟[($ᵗ ((M × S) → C)) >>= fun g => pure (evalWithAnswerFn (oracle g) p)] =
      𝒟[(simulateQ cachingOracle p).run' ∅] := by
  classical
  let _ : MeasurableSpace (M × S → C) := ⊤
  have step (ms : M × S) (cache : (CMOracle M S C).QueryCache) :
      (cachingOracle ms).run cache =ᵈ (randomOracle ms).run cache := by
    cases hm : cache ms with
    | some y =>
      rw [QueryImpl.withCaching_run_some _ hm, QueryImpl.withCaching_run_some _ hm]
      exact EvalDistEq.of_forall_prEvent_eq fun p => by rw [prEvent_pure, prEvent_pure]
    | none =>
      rw [QueryImpl.withCaching_run_none _ hm, QueryImpl.withCaching_run_none _ hm]
      have h := uniformSampleImpl.evalDistEq_simulateQ
        (liftM ((CMOracle M S C).query ms) : OracleComp (CMOracle M S C) C)
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map] at h
      exact h.symm.map _
  have h := (evalDistEq_simulateQ_run _ _ step p ∅).map Prod.fst
  rw [StateT.run'_eq, h.evalDist_eq, ← StateT.run'_eq,
    evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable]

/-- The first marginal is exactly the original cached real game, with the challenge drawn
from the shared table. The spare independent value is unobserved. -/
private theorem cached_eq_table [Inhabited C] {Y : Type} [MeasurableSpace Y]
    (p : OracleComp (CMOracle M S C) Y) :
    𝒟[(fun w : World M S C => evalWithAnswerFn (oracle w.1) p) <$> ($ᵗ World M S C)] =
      𝒟[(simulateQ cachingOracle p).run' ∅] := by
  let _ : MeasurableSpace (M × S → C) := ⊤
  rw [← cached_eq_uniform]
  unfold World
  rw [SampleableType.uniformSample_prod_eq_bind, map_bind]
  simp only [map_bind, map_pure, oracle]
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete]
  congr 1
  funext g
  exact evalDist_bind_const _ _

/-- The eager real experiment implements the original cached real game. -/
theorem real_eq_cached [Inhabited C] (s : S) :
    𝒟[A.real s <$> ($ᵗ World M S C)] = 𝒟[hidingReal A s] := by
  rw [hidingReal_eq]
  exact cached_eq_table (hidingOa A s)

/-- The original counter event is covered by a salt read on the independent execution. -/
theorem bad_le_hit [Inhabited C] (s : S) :
    Pr{let z ← (simulateQ (hidingImpl₁ s) (hidingOa A s)).run (∅, 0)}[hidingBad z.2] ≤
      Pr{let w ← $ᵗ World M S C}[s ∈ A.touched w] := by
  let p := (hidingOa A s).withQueryLog
  let _ : MeasurableSpace (Bool × (CMOracle M S C).QueryLog) := ⊤
  refine (misses_le_reads (hidingOa A s) s ∅ 0).trans ?_
  have h := cached_eq_table p
  rw [StateT.run'_eq] at h
  have he := congrArg (fun μ => μ {z | 2 ≤ charges s z.2}) h
  simp only [← prEvent_eq_evalDist_of_discrete, prEvent_map] at he
  simp only [zero_add]
  rw [← he, ← SampleableType.prEvent_uniformSample_equiv (A.twice s).toPerm]
  refine prEvent_mono _ _ _ fun w hw => ?_
  by_contra hn
  change 2 ≤ charges s (evalWithAnswerFn (oracle (A.exchange s w).1) p).2 at hw
  unfold p at hw
  rw [evalWithAnswerFn_withQueryLog] at hw
  simp [(A.agree s w hn).2] at hw

end

/-- Sum of ideal salt-hit probabilities is exactly the first binomial moment. -/
theorem sum_hit_eq_marks :
    (∑ s : S, Pr{let w ← $ᵗ World M S C}[s ∈ A.touched w]) =
      (hasseDeriv 1 (SpotCheck.profile ($ᵗ World M S C) A.touched)).eval 1 := by
  let _ := Fintype.ofFinite C
  rw [SpotCheck.marks]
  simp_rw [prEvent_eq_tsum_ite ($ᵗ World M S C) (fun w => _ ∈ A.touched w), tsum_fintype]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← sum_filter, show univ.filter (· ∈ A.touched w) = A.touched w by ext; simp,
    sum_const, nsmul_eq_mul, Nat.choose_one_right]

/-- A uniform subset of hidden salts misses both phases exactly when it lies among the
untouched positions of the ideal execution. -/
theorem avoid_hidden_set (k : ℕ) [SampleableType {s : Finset S // s.card = k}] :
    Pr{let b ← ($ᵗ World M S C) >>= fun w =>
        (fun s => SpotCheck.verify (univ \ A.touched w) s.val) <$>
          ($ᵗ {s : Finset S // s.card = k})}[b = true] =
      (hasseDeriv k (SpotCheck.profile ($ᵗ World M S C)
        (fun w => univ \ A.touched w))).eval 1 / (Fintype.card S).choose k :=
  SpotCheck.distinct_pass_eq_hasse _ (fun w => univ \ A.touched w) k

/-- Averaging over salts gives a bound in terms of the ideal client's distinct salt count. -/
theorem distance_le_marks :
    (∑ s : S, measureETVDist (A.real s <$> ($ᵗ World M S C))
      (A.ideal <$> ($ᵗ World M S C))) / Fintype.card S ≤
      (hasseDeriv 1 (SpotCheck.profile ($ᵗ World M S C) A.touched)).eval 1 /
        Fintype.card S := by
  rw [← A.sum_hit_eq_marks]
  exact ENNReal.div_le_div_right (sum_le_sum fun s _ => A.distance_le_hit s) _

/-- The expected number of distinct salts is at most the query budget. -/
theorem marks_le_budget [Inhabited C] [Inhabited S] :
    (hasseDeriv 1 (SpotCheck.profile ($ᵗ World M S C) A.touched)).eval 1 ≤ t := by
  let _ := Fintype.ofFinite C
  rw [SpotCheck.marks]
  have h := tsum_prEvent_eq_one ($ᵗ World M S C)
  rw [tsum_fintype] at h
  refine (sum_le_sum (fun w _ => mul_le_mul'
    (show ((A.touched w).card.choose 1 : ℝ≥0∞) ≤ t by
      rw [Nat.choose_one_right]
      exact_mod_cast A.card_touched_le w) le_rfl)).trans ?_
  rw [← mul_sum, h, mul_one]

/-- Sample the hidden salt inside the game. The independent game never uses a salt. -/
theorem mixed_distance_le_marks [SampleableType S] :
    measureETVDist (($ᵗ S) >>= fun s => A.real s <$> ($ᵗ World M S C))
      (A.ideal <$> ($ᵗ World M S C)) ≤
      (hasseDeriv 1 (SpotCheck.profile ($ᵗ World M S C) A.touched)).eval 1 /
        Fintype.card S := by
  have h := measureETVDist_bind_left_le_tsum ($ᵗ S)
    (fun s => A.real s <$> ($ᵗ World M S C)) (fun _ => A.ideal <$> ($ᵗ World M S C))
  rw [tsum_fintype] at h
  simp only [measureETVDist, OracleComp.evalDist_bind_const] at h
  refine h.trans (le_trans ?_ A.distance_le_marks)
  rw [ENNReal.div_eq_inv_mul, mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro s _
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  rfl

/-- The usual budget bound follows by forgetting repeated salts. -/
theorem distance_le_budget [Inhabited C] [Inhabited S] :
    (∑ s : S, measureETVDist (A.real s <$> ($ᵗ World M S C))
      (A.ideal <$> ($ᵗ World M S C))) / Fintype.card S ≤
      (t : ℝ≥0∞) / Fintype.card S := by
  exact A.distance_le_marks.trans (ENNReal.div_le_div_right A.marks_le_budget _)

section

attribute [local instance] Fintype.ofFinite

/-- The experiment that samples a salt internally has the same output law as the
real experiment with a uniform eager table. -/
theorem mixed_real_eq_cached [SampleableType S] [Inhabited C] [Inhabited S] :
    𝒟[($ᵗ S) >>= fun s => A.real s <$> ($ᵗ World M S C)] =
      𝒟[hidingMixedReal A] := by
  let _ : MeasurableSpace S := ⊤
  let _ : MeasurableSpace ((HidingAvgSpec M S C).Range (Sum.inl ())) := ⊤
  rw [hidingMixedReal, evalDist_bind_of_discrete, evalDist_bind_of_discrete]
  simp only [evalDist_liftComp_uniform, A.real_eq_cached]
  rw [evalDist_liftM_query_uniform (spec := HidingAvgSpec M S C) (Sum.inl ())]
  rw [SampleableType.evalDist_uniformSample]
  rfl

/-- Drawing the challenge independently and then using a shared cache implements
the ideal table experiment. -/
theorem ideal_eq_independent [Inhabited M] [Inhabited C] [Inhabited S] :
    𝒟[A.ideal <$> ($ᵗ World M S C)] = 𝒟[A.independent] := by
  let _ : MeasurableSpace C := ⊤
  let _ : MeasurableSpace ((CMOracle M S C).Range (default, default)) := ⊤
  rw [independent, evalDist_liftComp_uniform]
  unfold World
  rw [SampleableType.uniformSample_prod_eq_bind, map_bind]
  simp only [map_bind, map_pure]
  rw [OracleComp.evalDist_bind_bind_swap_of_uniform, evalDist_bind_of_discrete,
    evalDist_bind_of_discrete, SampleableType.evalDist_uniformSample,
    evalDist_liftM_query_uniform (spec := CMOracle M S C) (default, default)]
  congr 1
  funext c
  rw [← cached_eq_uniform]
  rfl

/-- For the two cached programs, the first binomial moment counts distinct salts
across both client phases. A second visit to the same salt is free in this bound. -/
theorem cached_distance_le_marks [Inhabited M] [SampleableType S] [Inhabited C] [Inhabited S] :
    measureETVDist (hidingMixedReal A) A.independent ≤
      (hasseDeriv 1 (SpotCheck.profile ($ᵗ World M S C) A.touched)).eval 1 /
        Fintype.card S := by
  rw [measureETVDist, ← A.mixed_real_eq_cached, ← A.ideal_eq_independent]
  exact A.mixed_distance_le_marks

end

end HidingAdversary

open OracleComp OracleSpec
open scoped ENNReal

attribute [local instance] Fintype.ofFinite in
/-- Hiding for the actual cached experiment with a uniform hidden salt. The ideal
client receives a fresh uniform commitment independent of every cached answer. -/
theorem hiding_bound_independent {M S C X : Type} [DecidableEq M] [DecidableEq S]
    [Finite M] [Fintype S] [Finite C] [Inhabited M] [Inhabited S] [Inhabited C]
    {t : ℕ} (A : HidingAdversary M S C X t) :
    measureETVDist (hidingMixedReal A) A.independent ≤ (t : ℝ≥0∞) / Fintype.card S := by
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite C
  let _ := SampleableType.ofFintype C
  let _ := SampleableType.ofFintype S
  exact A.cached_distance_le_marks.trans (ENNReal.div_le_div_right A.marks_le_budget _)
