/-
Copyright (c) 2026 Lacramioara Astefanoaei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lacramioara Astefanoaei
-/

module

public import VCVio.CryptoFoundations.PRF
public import VCVio.CryptoFoundations.MacAlg
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.CachingOracle
public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import VCVio.EvalDist.Monad.UniformTable
public import ToCslib.Probability.UniformOn
public import ToMathlib.Data.FinEnum
public import Init.Data.UInt.Lemmas
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Vector
public import ToMathlib.Control.StateT
import VCVio.OracleComp.QueryTracking.CachingLoggingOracle

/-!
# Deterministic MAC from a PRF

The standard construction of a message authentication code from a pseudorandom function
(Boneh-Shoup v0.6, §6.3; Katz-Lindell, Construction 4.3):

- `tag k m := pure (prf.eval k m)`
- `verify k m t := pure (t == prf.eval k m)`

## Main Definitions

- `PRFScheme.toMacAlg` — the derived MAC from a PRF.
- `PRFScheme.toMacAlg_perfectlyComplete` — honest tags always verify.

## Security (Boneh-Shoup Theorem 6.2)

- `PRFScheme.macToPRFReduction` — the PRF distinguisher constructed from a UF-CMA forger.
- `PRFScheme.strongUnforgeableAdvantage_toMacAlg_eq_unforgeableAdvantage` — for this deterministic
  MAC, strong (pair-fresh) and ordinary (message-fresh) unforgeability advantages coincide.
- `PRFScheme.prf_implies_suf_cma` — PRF security implies SUF-CMA security:
  `strongUnforgeableAdvantage(A) ≤ prfAdvantage(prf, B) + 1/|R|`.
- `PRFScheme.prf_implies_uf_cma` — PRF security implies UF-CMA security, with the same bound.

## References

- [Bellare, Namprempre, *Authenticated Encryption: Relations among Notions and Analysis of the
  Generic Composition Paradigm*, ASIACRYPT 2000](https://eprint.iacr.org/2000/025)
- [Boneh, Shoup, *A Graduate Course in Applied Cryptography*, v0.6, §6.3]
  (https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf)
-/

@[expose] public section

open MeasureTheory OracleComp OracleSpec ENNReal

namespace PRFScheme

variable {K D R : Type}

/-! ## Construction -/

/-- The deterministic MAC derived from a PRF: tagging is PRF evaluation,
verification recomputes and compares. -/
def toMacAlg [DecidableEq R] (prf : PRFScheme K D R) : MacAlg ProbComp D K R where
  keygen := prf.keygen
  tag k m := pure (prf.eval k m)
  verify k m t := pure (decide (t = prf.eval k m))

/-- The derived MAC is perfectly complete: an honestly generated tag always verifies. -/
theorem toMacAlg_perfectlyComplete [DecidableEq R] (prf : PRFScheme K D R) :
    prf.toMacAlg.PerfectlyComplete ProbCompRuntime.probComp := by
  intro msg
  let : MeasurableSpace K := ⊤
  rw [ProbCompRuntime.probComp_evalDist]
  simp only [toMacAlg, monad_norm, decide_true]
  rw [show (do let k ← prf.keygen; pure true) = (fun _ => true) <$> prf.keygen by
    simp only [map_eq_bind_pure_comp, Function.comp_def]]
  rw [evalDist_map_apply prf.keygen measurable_const (measurableSet_singleton true)]
  rw [show (fun _ : K => true) ⁻¹' {true} = Set.univ by ext; simp,
    OracleComp.evalDist_apply_univ_eq_one]

/-! ## Security Reduction (Boneh-Shoup Theorem 6.2)

Given a UF-CMA forger `A` against `prf.toMacAlg`, we construct a PRF distinguisher `B`
(`macToPRFReduction A`) and prove:

    strongUnforgeableAdvantage(A) ≤ prfAdvantage(prf, B) + 1/|R|

The reduction forwards `A`'s tagging queries to its own PRF/random-function oracle while
logging them, then checks the forgery condition.

**Strong vs ordinary UF-CMA.** Boneh-Shoup's Attack Game 6.1 checks that the forgery *pair*
`(m, t)` is fresh; this is `MacAlg.strongUnforgeableExperiment`. `MacAlg.unforgeableExperiment`
checks only message freshness (`!log.wasQueried msg`). For the deterministic MAC `prf.toMacAlg`,
each message has exactly one valid tag, so the two advantages coincide
(`strongUnforgeableAdvantage_toMacAlg_eq_unforgeableAdvantage`). The reduction is analysed in the
message-fresh game (`prf_implies_uf_cma`) and the bound transfers to the strong game
(`prf_implies_suf_cma`).
-/

/-- Query the `(D →ₒ R)` component of the PRF oracle spec. -/
def prfFuncQuery (msg : D) :
    OracleComp (unifSpec + (D →ₒ R)) R :=
  (unifSpec + (D →ₒ R)).query (Sum.inr msg)

/-- Oracle implementation for the reduction: forwards `unifSpec` queries transparently
and forwards `(D →ₒ R)` queries to the ambient oracle while logging them. -/
def macToPRFQueryImpl :
    QueryImpl (unifSpec + (D →ₒ R))
      (WriterT (QueryLog (D →ₒ R)) (OracleComp (unifSpec + (D →ₒ R)))) :=
  let fwdTag : QueryImpl (D →ₒ R) (OracleComp (unifSpec + (D →ₒ R))) :=
    ⟨prfFuncQuery⟩
  unifSpec.passthrough +
  fwdTag.withLogging

/-- Composing the outer `prfRealQueryImpl` with the inner `macToPRFQueryImpl` gives exactly
the forgery-game run `MacAlg.runWithTaggingOracle` (which uses `withLogging` over
`pure ∘ prf.eval k`). -/
private theorem simulateQ_prfReal_macToPRFQueryImpl_run [DecidableEq R]
    {α : Type} (prf : PRFScheme K D R) (k : K)
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    simulateQ (prfRealQueryImpl prf k)
        ((simulateQ (macToPRFQueryImpl (D := D) (R := R)) oa).run) =
      (prf.toMacAlg).runWithTaggingOracle k oa := by
  rw [MacAlg.runWithTaggingOracle_def, QueryImpl.simulateQ_writerTMapBase_run]
  congr 2
  ext t : 1
  cases t with
  | inl n =>
      ext
      change (fun a => (a, ([] : QueryLog (D →ₒ R)))) <$>
          simulateQ (prfRealQueryImpl prf k)
            (OracleComp.liftComp
              (liftM (unifSpec.query n) : OracleComp unifSpec _)
              (unifSpec + (D →ₒ R))) =
        (fun a => (a, ([] : QueryLog (D →ₒ R)))) <$>
          (liftM (unifSpec.query n) : ProbComp _)
      rw [simulateQ_prfRealQueryImpl_liftComp]
  | inr d =>
      ext
      simp [QueryImpl.writerTMapBase, macToPRFQueryImpl, prfFuncQuery,
        toMacAlg, MacAlg.taggingOracle, map_eq_bind_pure_comp]

/-- In the real tagging game for `prf.toMacAlg`, every entry of the tagging log records the PRF
value at its message: the tagging oracle is deterministic. -/
private theorem snd_eq_eval_of_mem_log_runWithTaggingOracle [DecidableEq R] (prf : PRFScheme K D R)
    (k : K)
    {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) {z : α × QueryLog (D →ₒ R)}
    (hz : z ∈ support ((prf.toMacAlg).runWithTaggingOracle k oa)) :
    ∀ e ∈ z.2, e.2 = prf.eval k e.1 := by
  induction oa using OracleComp.inductionOn generalizing z with
  | pure x =>
    simp only [MacAlg.runWithTaggingOracle_def, simulateQ_pure, WriterT.run_pure', support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    simp
  | query_bind t f ih =>
    cases t with
    | inl n =>
      rw [MacAlg.runWithTaggingOracle_def, QueryImpl.passthrough_add,
        QueryImpl.simulateQ_add_query_bind_left] at hz
      simp only [QueryImpl.liftTarget_apply, QueryImpl.id'_apply,
        WriterT.run_bind', mem_support_bind_iff, support_map, Set.mem_image] at hz
      obtain ⟨⟨u, w⟩, hu, z', hz', rfl⟩ := hz
      simp only [WriterT.run_liftM, support_map, Set.mem_image, Prod.mk.injEq] at hu
      obtain ⟨_, _, _, rfl⟩ := hu
      intro e he
      exact ih u hz' e (by simpa using he)
    | inr d =>
      rw [MacAlg.runWithTaggingOracle_def, QueryImpl.passthrough_add,
        QueryImpl.simulateQ_add_query_bind_right] at hz
      simp only [WriterT.run_bind', mem_support_bind_iff, support_map, Set.mem_image] at hz
      obtain ⟨⟨u, w⟩, hu, z', hz', rfl⟩ := hz
      simp only [MacAlg.taggingOracle, toMacAlg, QueryImpl.withLogging_apply, bind_pure_comp,
        WriterT.run_bind, WriterT.run_liftM, List.empty_eq, map_pure, WriterT.run_map,
        WriterT.run_tell, List.nil_append, MonadAttach.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      intro e he
      simp only [Prod.map_snd, List.singleton_append, List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact ih _ hz' e he

variable [DecidableEq D]

/-- The PRF distinguisher constructed from a UF-CMA forger. Runs the forger with
logged-and-forwarded oracles, then verifies the forgery via one additional oracle query.
If the forger makes Q tagging queries, the reduction makes Q + 1 oracle queries total;
this can be tracked separately via `IsTotalQueryBound`. -/
def macToPRFReduction [DecidableEq R] (prf : PRFScheme K D R)
    (adversary : (prf.toMacAlg).UnforgeableAdversary) :
    PRFAdversary D R :=
  ((simulateQ (macToPRFQueryImpl (D := D) (R := R)) adversary.main).run >>=
    fun ((msg, τ), log) => prfFuncQuery msg >>= fun t =>
      pure (!QueryLog.wasQueried log msg && decide (τ = t)) :
    OracleComp (unifSpec + (D →ₒ R)) Bool)

/-- The prfRealExperiment with the reduction equals the UF-CMA body as a `ProbComp` computation. -/
private theorem prfRealExperiment_macToPRFReduction_eq_body [DecidableEq R] (prf : PRFScheme K D R)
    (adversary : (prf.toMacAlg).UnforgeableAdversary) :
    prf.prfRealExperiment (macToPRFReduction prf adversary) = (do
      let k ← prf.keygen
      let ((msg, τ), log) ← (prf.toMacAlg).runWithTaggingOracle k adversary.main
      pure (!QueryLog.wasQueried log msg && decide (τ = prf.eval k msg)) :
    ProbComp Bool) := by
  unfold prfRealExperiment macToPRFReduction
  refine bind_congr fun k => ?_
  rw [simulateQ_bind, simulateQ_prfReal_macToPRFQueryImpl_run prf k]
  refine bind_congr fun x => ?_
  erw [simulateQ_bind, simulateQ_prfRealQueryImpl_inr, pure_bind, simulateQ_pure]

/-- In the real PRF experiment, the reduction reproduces exactly the UF-CMA game. -/
theorem prfRealExperiment_macToPRFReduction_eq_unforgeableAdvantage [DecidableEq R]
    (prf : PRFScheme K D R) (adversary : (prf.toMacAlg).UnforgeableAdversary) :
    𝒟[prf.prfRealExperiment (macToPRFReduction prf adversary)] {true} =
      MacAlg.unforgeableAdvantage ProbCompRuntime.probComp adversary := by
  rw [prfRealExperiment_macToPRFReduction_eq_body]
  unfold MacAlg.unforgeableAdvantage MacAlg.unforgeableExperiment
  rw [ProbCompRuntime.probComp_evalDist]
  rfl

/-- The ideal experiment decomposes as: run the forger (under the random-oracle simulation
producing a log and cache), then perform one final random-oracle query and check the forgery.

This is the ideal-world analogue of `prfRealExperiment_macToPRFReduction_eq_body`. -/
private theorem prfIdealExperiment_macToPRFReduction_eq_ideal_body [DecidableEq R]
    [SampleableType R] (prf : PRFScheme K D R)
    (adversary : (prf.toMacAlg).UnforgeableAdversary) :
    prfIdealExperiment (macToPRFReduction prf adversary) =
      ((simulateQ prfIdealQueryImpl
        ((simulateQ (macToPRFQueryImpl (D := D) (R := R)) adversary.main).run)).run ∅ >>=
      fun (((msg, τ), log), cache) =>
        ((D →ₒ R).randomOracle msg).run cache >>= fun (t, _) =>
          (pure (!QueryLog.wasQueried log msg && decide (τ = t)) : ProbComp Bool)) := by
  unfold prfIdealExperiment macToPRFReduction
  rw [simulateQ_bind]
  simp only [StateT.run'_bind']
  refine bind_congr fun ⟨⟨⟨msg, τ⟩, log⟩, cache⟩ => ?_
  rw [simulateQ_bind]
  simp only [prfFuncQuery]
  erw [simulateQ_prfIdealQueryImpl_inr]
  simp

/-- The ideal handler runs the forger with private sampling and a logged random oracle. -/
private theorem simulateQ_prfIdeal_macToPRFQueryImpl_run [SampleableType R] {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    simulateQ prfIdealQueryImpl (simulateQ macToPRFQueryImpl oa).run =
      (simulateQ (unifSpec.passthrough + (D →ₒ R).randomOracle.withLogging) oa).run := by
  apply simulateQ_WriterT_compose
  intro t
  rw [macToPRFQueryImpl, QueryImpl.passthrough_add, QueryImpl.passthrough_add]
  cases t with
  | inl n =>
    simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.id'_apply]
    change simulateQ prfIdealQueryImpl
        ((fun a => (a, ([] : QueryLog (D →ₒ R)))) <$>
          OracleComp.liftComp (liftM (unifSpec.query n) : ProbComp _)
            (unifSpec + (D →ₒ R))) =
      (fun a => (a, ([] : QueryLog (D →ₒ R)))) <$>
        (liftM (liftM (unifSpec.query n) : ProbComp _) :
          StateT ((D →ₒ R).QueryCache) ProbComp _)
    rw [simulateQ_map, simulateQ_prfIdealQueryImpl_liftComp]
  | inr d =>
    simp only [QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply,
      simulateQ_bind, simulateQ_pure, prfFuncQuery]
    rw [simulateQ_prfIdealQueryImpl_inr]

/-- **Log-cache invariant**: every domain point cached by the random oracle was
also logged by `macToPRFQueryImpl`. This holds because `macToPRFQueryImpl` logs
every `(D →ₒ R)` query as part of forwarding it, and forwarding is the only path
that populates the cache. -/
private theorem log_cache_invariant [SampleableType R]
    (adversary_main : OracleComp (unifSpec + (D →ₒ R)) (D × R))
    (state : (((D × R) × QueryLog (D →ₒ R)) × (D →ₒ R).QueryCache))
    (hmem : state ∈ support
      ((simulateQ prfIdealQueryImpl
        ((simulateQ (macToPRFQueryImpl (D := D) (R := R)) adversary_main).run)).run ∅))
    (msg : D) (hcache : state.2 msg ≠ none) :
    QueryLog.wasQueried state.1.2 msg = true := by
  rw [simulateQ_prfIdeal_macToPRFQueryImpl_run] at hmem
  have h := QueryImpl.isCached_of_mem_support_run_withCaching_withLogging
    uniformSampleImpl adversary_main ∅ hmem msg
  simpa using h.symm.trans (Option.isSome_iff_ne_none.mpr hcache)

/-- In the ideal PRF experiment (random oracle), the reduction outputs `true` with probability
at most `1/|R|`. A fresh random-oracle query on `msg` returns a uniform `t ← $ᵗ R` independent of
the forger's claimed tag `τ`, so `Pr[τ = t] = 1/|R|`; if `msg` was already queried the output is
`false`. -/
theorem prfIdealExperiment_macToPRFReduction_le [DecidableEq R] [SampleableType R]
    [Fintype R]
    (prf : PRFScheme K D R) (adversary : (prf.toMacAlg).UnforgeableAdversary) :
    𝒟[prfIdealExperiment (macToPRFReduction prf adversary)] {true} ≤
      (Fintype.card R : ℝ≥0∞)⁻¹ := by
  rw [← prEvent_eq_evalDist_singleton _ true, prfIdealExperiment_macToPRFReduction_eq_ideal_body]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun ⟨((msg, τ), log), cache⟩ hmem => ?_
  dsimp only
  cases hcache : cache msg with
  | some v =>
    simp only [randomOracle.apply_eq, StateT.run_bind, StateT.run_get, pure_bind, hcache,
      StateT.run_pure, log_cache_invariant adversary.main (((msg, τ), log), cache) hmem msg
        (by change cache msg ≠ none; rw [hcache]; exact Option.some_ne_none _)]
    simp
  | none =>
    rw [show ((D →ₒ R).randomOracle msg).run cache =
        (fun u => (u, cache.cacheQuery msg u)) <$> ($ᵗ R) from
      QueryImpl.withCaching_run_none _ hcache]
    simp only [prEvent_norm]
    refine (prEvent_mono _ _ (fun t => t = τ) fun t h => ?_).trans
      (SampleableType.prEvent_uniformSample_eq_singleton τ).le
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.symm

/-- **Boneh-Shoup Theorem 6.2.** PRF security implies UF-CMA security for the derived MAC:
for any forger `A`, the constructed distinguisher `macToPRFReduction prf A` satisfies
`unforgeableAdvantage(A) ≤ prfAdvantage(prf, B) + 1/|R|`. -/
theorem prf_implies_uf_cma [DecidableEq R] [SampleableType R] [Fintype R]
    (prf : PRFScheme K D R) (adversary : (prf.toMacAlg).UnforgeableAdversary) :
    MacAlg.unforgeableAdvantage ProbCompRuntime.probComp adversary ≤
      prf.prfAdvantage (macToPRFReduction prf adversary) + (Fintype.card R : ℝ≥0∞)⁻¹ := by
  rw [← prfRealExperiment_macToPRFReduction_eq_unforgeableAdvantage prf adversary,
    prfAdvantage, add_comm]
  refine (MeasureTheory.Measure.apply_true_le_add_boolDist _
    𝒟[prfIdealExperiment (macToPRFReduction prf adversary)]).trans ?_
  gcongr
  exact prfIdealExperiment_macToPRFReduction_le prf adversary

/-! ## Strong Unforgeability

For the deterministic MAC `prf.toMacAlg`, a verifying pair `(msg, τ)` has `τ = prf.eval k msg`,
which is exactly the entry the tagging oracle logs when queried on `msg`. A verifying pair is
therefore fresh iff its message is, so the SUF-CMA and UF-CMA advantages coincide and Boneh-Shoup
Theorem 6.2 holds for strong unforgeability with the same reduction and bound.
-/

/-- In the real tagging game for `prf.toMacAlg`, the tagging log contains the pair
`(msg, prf.eval k msg)` exactly when `msg` was queried. -/
private theorem taggingLogContains_eval_eq_wasQueried [DecidableEq R] (prf : PRFScheme K D R)
    (k : K) (msg : D) (log : QueryLog (D →ₒ R))
    (hlog : ∀ e ∈ log, e.2 = prf.eval k e.1) :
    MacAlg.taggingLogContains log msg (prf.eval k msg) = log.wasQueried msg := by
  cases hw : log.wasQueried msg with
  | false =>
    cases hc : MacAlg.taggingLogContains log msg (prf.eval k msg)
    · rfl
    · rw [MacAlg.wasQueried_eq_true_of_taggingLogContains_eq_true _ _ _ hc] at hw
      exact absurd hw Bool.noConfusion
  | true =>
    rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_true_eq, List.mem_map] at hw
    obtain ⟨⟨m, t⟩, he, rfl⟩ := hw
    have ht : t = prf.eval k m := hlog _ he
    subst ht
    simpa [MacAlg.taggingLogContains] using he

/-- For the deterministic MAC `prf.toMacAlg`, strong and ordinary unforgeability coincide: the only
valid tag on a message is its PRF value, which is the tag the oracle returns on that message, so a
verifying pair is in the tagging log iff its message was queried. -/
theorem strongUnforgeableAdvantage_toMacAlg_eq_unforgeableAdvantage [DecidableEq R]
    (prf : PRFScheme K D R) (adversary : (prf.toMacAlg).UnforgeableAdversary) :
    MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp adversary =
      MacAlg.unforgeableAdvantage ProbCompRuntime.probComp adversary := by
  unfold MacAlg.strongUnforgeableAdvantage MacAlg.strongUnforgeableExperiment
    MacAlg.unforgeableAdvantage MacAlg.unforgeableExperiment
  rw [ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist]
  congr 1
  refine evalDist_bind_congr _ _ _ fun k => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun ⟨⟨msg, τ⟩, log⟩ hmem => ?_
  have hlog := snd_eq_eval_of_mem_log_runWithTaggingOracle prf k adversary.main hmem
  simp only [toMacAlg, pure_bind]
  by_cases hτ : τ = prf.eval k msg
  · subst hτ
    rw [taggingLogContains_eval_eq_wasQueried prf k msg log hlog]
  · simp [hτ]

/-- **Boneh-Shoup Theorem 6.2**, strong form. PRF security implies SUF-CMA security for the
derived MAC, with the pair-freshness forgery condition of Bellare-Namprempre (2000) and Boneh-Shoup
Attack Game 6.1: for any forger `A`, the constructed distinguisher `macToPRFReduction prf A`
satisfies `strongUnforgeableAdvantage(A) ≤ prfAdvantage(prf, B) + 1/|R|`. -/
theorem prf_implies_suf_cma [DecidableEq R] [SampleableType R] [Fintype R]
    (prf : PRFScheme K D R) (adversary : (prf.toMacAlg).UnforgeableAdversary) :
    MacAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp adversary ≤
      prf.prfAdvantage (macToPRFReduction prf adversary) + (Fintype.card R : ℝ≥0∞)⁻¹ := by
  rw [strongUnforgeableAdvantage_toMacAlg_eq_unforgeableAdvantage]
  exact prf_implies_uf_cma prf adversary

end PRFScheme
