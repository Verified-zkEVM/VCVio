/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.Schemes.Schnorr.AGM.Soundness

/-! # Adaptive exceptional-challenge bound

Only fresh live hashes can cancel their explanation's coefficient. Private randomness and
simulated signing preserve this event. The adversary's explicit hash budget plus the final
verification query bounds the total loss by `(qH + 1) / |F|`.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional
open scoped ENNReal

namespace Schnorr.AGM.Reduction

variable {F G M : Type}

private theorem read_bad [Field F]
    [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] [Fintype F]
    (s : State F G M) (hb : s.bad = false) (key : M × G) (a : AffineForm F) :
    Pr{let p ← (read key a).run s}[p.2.bad = true] ≤ (Fintype.card F : ENNReal)⁻¹ := by
  cases hc : s.cache key with
  | some e => simp [read, StateT.run, hc, hb]
  | none =>
      simp only [read, StateT.run, hc, bind_pure_comp, prEvent_map,
        record, hb, Bool.false_or, decide_eq_true_eq, add_eq_zero_iff_eq_neg']
      exact (SampleableType.prEvent_uniformSample_eq_singleton (-a.lin)).le

private theorem handler_bad [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] [Fintype F]
    (g pk : G) (s : State F G M) (hb : s.bad = false)
    (q : Explained F (Request M) (Group G)) :
    Pr{let p ← (handler g pk q).run s}[p.2.bad = true] ≤
      if hashRequest q then (Fintype.card F : ENNReal)⁻¹ else 0 := by
  rcases q with ⟨⟨request, groups⟩, coeffs⟩
  cases request with
  | random n => simp [handler, StateT.run, hashRequest, hb]
  | hash m =>
      simp only [handler, StateT.run, hashRequest, ite_true]
      simpa only [bind_pure_comp, prEvent_map, Function.comp_def, StateT.run] using
        read_bad s hb (m, (groups ()).headD 0) (flatten ((coeffs ()).headD []) s.representations)
  | sign m =>
      simp only [handler, StateT.run, hashRequest, Bool.false_eq_true, ite_false]
      refine (prEvent_eq_zero_of_forall_mem_support _ _ fun p hp hbad => ?_).le
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨c, _, z, _, rfl⟩ := hp
      simp [signedState, hb] at hbad

/-- The bound counts all hash calls, so it is valid under arbitrary adaptive repeats. -/
private theorem simulate_bad [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] [Fintype F]
    (g pk : G)
    (program : OracleComp (explainedSpec F (Group G) (Request M) (Reply F M))
      (Explained F (M × F) (Group G)))
    (n : Nat) (hq : IsQueryBoundP program (fun q => hashRequest q = true) n)
    (s : State F G M) (hb : s.bad = false) :
    Pr{let p ← (simulateQ (handler g pk) program).run s}[p.2.bad = true] ≤
      (n : ENNReal) * (Fintype.card F : ENNReal)⁻¹ := by
  induction program using OracleComp.inductionOn generalizing s n with
  | pure out => simp [hb]
  | query_bind q next ih =>
      rw [isQueryBoundP_query_bind_iff] at hq
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun p => p.2.bad = true) _
        fun p _ hp => ih p.1 _ (hq.2 p.1) p.2 (by simpa using hp)).trans
          ((add_le_add (handler_bad g pk s hb q) le_rfl).trans ?_)
      by_cases hh : hashRequest q = true
      · have hn : 1 ≤ n := hq.1.resolve_left (not_not.mpr hh)
        simp only [hh, ite_true]
        rw [← one_add_mul, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hn]
      · simp [hh]

private theorem finish_bad [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] [Fintype F]
    (g pk : G) (s : State F G M) (hb : s.bad = false)
    (out : Explained F (M × F) (Group G)) :
    Pr{let p ← (finish g pk out).run s}[p.2.bad = true] ≤
      (Fintype.card F : ENNReal)⁻¹ := by
  simp only [finish, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
  simpa only [bind_pure_comp, prEvent_map, Function.comp_def] using
    read_bad s hb (out.value.data.1, (out.value.groups ()).headD 0)
      (flatten ((out.coefficients ()).headD []) s.representations)

/-- The final verifier query adds one opportunity for the exceptional challenge. -/
private theorem run_bad [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] [Fintype F]
    (g pk : G) (adv : Schnorr.AlgebraicAdversary F G M) (qH : Nat)
    (hq : IsQueryBoundP (adv.main (initial g pk)) (fun q => hashRequest q = true) qH) :
    Pr{let p ← run g pk adv}[p.2.bad = true] ≤
      (qH + 1 : ENNReal) * (Fintype.card F : ENNReal)⁻¹ := by
  simp only [run, StateT.run_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun p => p.2.bad = true) _
    fun p _ hp => finish_bad g pk p.2 (by simpa using hp) p.1).trans ?_
  rw [add_mul, one_mul]
  exact add_le_add (simulate_bad g pk _ qH hq {} rfl) le_rfl

/-- Accepted executions are bounded by correct extraction and one exceptional-challenge
term per hash query, including the final verification query. -/
private theorem run_success_le [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] [Fintype F]
    (g : G) (hg : Function.Injective (fun x : F => x • g))
    (x : F) (adv : Schnorr.AlgebraicAdversary F G M) (qH : Nat)
    (hq : IsQueryBoundP (adv.main (initial g (x • g))) (fun q => hashRequest q = true) qH) :
    Pr{let p ← run g (x • g) adv}[p.1.1 = true] ≤
      Pr{let p ← run g (x • g) adv}[p.1.2 = x] +
        (qH + 1 : ENNReal) * (Fintype.card F : ENNReal)⁻¹ := by
  refine (prEvent_mono_of_support _ _ _ fun p hp hw => ?_).trans <|
    (prEvent_or_le _ (fun p => p.1.2 = x) fun p => p.2.bad = true).trans <|
      add_le_add le_rfl (run_bad g (x • g) adv qH hq)
  by_cases hb : p.2.bad = true
  · exact Or.inr hb
  · exact Or.inl (run_extract g hg x adv p.1 p.2 hp hw (by simpa using hb))

/-- Averaging the single-pass bound gives the named reduction's success probability in
VCVio's existing discrete-log experiment, with the same exceptional-challenge loss. -/
theorem run_success_le_dlogExperiment [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] [Fintype F]
    (g : G) (hg : Function.Injective (fun x : F => x • g))
    (A : Schnorr.AlgebraicAdversary F G M) (qH : ℕ)
    (hH : ∀ pk, IsQueryBoundP (A.main (initial g pk)) (fun q => hashRequest q = true) qH) :
    Pr{let x ← $ᵗ F; let p ← run g (x • g) A}[p.1.1 = true] ≤
      Pr{let b ← DiffieHellman.dlogExperiment g (Schnorr.agmReduction g A)}[b = true] +
        (qH + 1 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace F := ⊤
  have h := MeasureTheory.lintegral_mono (μ := 𝒟[($ᵗ F : ProbComp F)])
    (fun x => run_success_le g hg x A qH (hH (x • g)))
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_const] at h
  simpa only [MeasureTheory.measure_univ, mul_one, prEvent_bind_of_discrete,
    DiffieHellman.dlogExperiment, Schnorr.agmReduction, prEvent_norm, decide_eq_true_eq] using h

end Schnorr.AGM.Reduction
