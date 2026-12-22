/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.PRF
public import VCVio.EvalDist.EvalDistEq
public import VCVio.OracleComp.QueryTracking.RandomOracle.ObservationBatch
import VCVio.OracleComp.QueryTracking.RandomOracle.TableProjection

/-!
# Perfect pseudorandom functions

A PRF with a finite domain whose keyed function is distributed as a uniform function `D → R` has
PRF advantage `0` against every distinguisher (`PRFScheme.prfAdvantage_eq_zero_of_evalDistEq`).
The real experiment then samples a uniform table before the run, and the ideal experiment samples
the same table lazily during it. For an adversary reading at most `q` distinct keys,
matching every joint law on at most `q` keys suffices. The converse holds when
the advantage vanishes for every such adversary.
-/

public section

open OracleComp OracleSpec

namespace PRFScheme

variable {K D R : Type}

/-- **A perfect PRF has advantage `0`.** If the function `prf.eval k` under a generated key `k` is
distributed as a uniform function on a finite domain, no distinguisher has an advantage. -/
theorem prfAdvantage_eq_zero_of_evalDistEq [DecidableEq D] [Finite D] [SampleableType R]
    [SampleableType (D → R)] (prf : PRFScheme K D R)
    (h : prf.eval <$> prf.keygen =ᵈ ($ᵗ (D → R) : ProbComp (D → R)))
    (adversary : PRFAdversary D R) : prf.prfAdvantage adversary = 0 := by
  let X : (D → R) → ProbComp Bool := fun g =>
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable ∅ g))) adversary
  have hreal : prf.prfRealExperiment adversary =ᵈ ($ᵗ (D → R)) >>= X := by
    refine EvalDistEq.trans ?_ (h.bind_left X)
    rw [bind_map_left]
    refine EvalDistEq.bind_right _ fun k => ?_
    have himpl : prf.prfRealQueryImpl k =
        unifFwdAnswerImpl (QueryImpl.ofFn (completeTable ∅ (prf.eval k))) := by
      ext (n | x) <;> rfl
    simp only [himpl]
    rfl
  have hideal : prfIdealExperiment adversary =ᵈ ($ᵗ (D → R)) >>= X :=
    EvalDistEq.of_evalDist_eq (evalDist_simulateQ_romImpl_run'_eq_completeTable adversary ∅)
  rw [prfAdvantage_eq_absDiff, ENNReal.absDiff_eq_zero]
  exact (hreal.prEvent_eq _).trans (hideal.prEvent_eq _).symm

/-- Compute the real and ideal acceptance probabilities with a single fixed-table runner. -/
theorem prfAdvantage_eq_absDiff_logged [DecidableEq D] [Finite D]
    [SampleableType R] [SampleableType (D → R)] (prf : PRFScheme K D R)
    (adversary : PRFAdversary D R) :
    prf.prfAdvantage adversary = ENNReal.absDiff
      (Pr{let z ← ((prf.eval <$> prf.keygen) >>= fun f =>
        fixedTableLoggedRun (R := fun _ => R) adversary f ∅)}[z.1.1 = true])
      (Pr{let z ← (($ᵗ (D → R) : ProbComp _) >>= fun f =>
        fixedTableLoggedRun (R := fun _ => R) adversary f ∅)}[z.1.1 = true]) := by
  have project (μ : ProbComp (D → R)) :
      Pr{let z ← (μ >>= fun f => fixedTableLoggedRun (R := fun _ => R) adversary f ∅)}[
        z.1.1 = true] =
      Pr{let b ← (μ >>= fun f => simulateQ
        (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable ∅ f))) adversary)}[b = true] := by
    have run (f : D → R) :
        (fun z => z.1.1) <$> fixedTableLoggedRun (R := fun _ => R) adversary f ∅ =
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable ∅ f))) adversary := by
      simpa only [completeTable_empty] using
        fixedTableLoggedRun_completeTable_project (R := fun _ => R) adversary ∅ f
    have eq := congrArg (fun m : ProbComp Bool => Pr{let z ← m}[z = true])
      (show (fun z => z.1.1) <$>
          (μ >>= fun f => fixedTableLoggedRun (R := fun _ => R) adversary f ∅) =
        (μ >>= fun f => simulateQ
          (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable ∅ f))) adversary) by
        simp only [map_bind, run])
    simpa only [prEvent_map] using eq
  rw [prfAdvantage_eq_absDiff, project, project, bind_map_left]
  have hideal := EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_romImpl_run'_eq_completeTable adversary ∅)
  exact congrArg₂ ENNReal.absDiff rfl (hideal.prEvent_eq _)

/-- A bounded reader cannot distinguish a keyed function from a random oracle when the
keyed table is uniform on every restriction within its distinct-key budget.
Private draws are unrestricted and repeated reads consume no additional budget. -/
theorem prfAdvantage_eq_zero_of_agreeOnRestrictions [DecidableEq D] [Finite D]
    [SampleableType R] [SampleableType (D → R)] (prf : PRFScheme K D R)
    {q : ℕ} (h : AgreeOnRestrictions (R := fun _ : D => R) q
      (prf.eval <$> prf.keygen) ($ᵗ (D → R)))
    (adversary : PRFAdversary D R) (hb : ReadsAtMost (R := fun _ : D => R) q adversary) :
    prf.prfAdvantage adversary = 0 := by
  rw [prfAdvantage_eq_absDiff_logged, ENNReal.absDiff_eq_zero]
  exact (h.loggedRun hb).prEvent_eq _

/-- Uniformity on small restrictions characterizes perfect bounded PRF security. -/
theorem agreeOnRestrictions_iff_prfAdvantage_eq_zero [DecidableEq D] [Finite D]
    [SampleableType R] [SampleableType (D → R)] (prf : PRFScheme K D R) (q : ℕ) :
    AgreeOnRestrictions (R := fun _ : D => R) q (prf.eval <$> prf.keygen) ($ᵗ (D → R)) ↔
      ∀ adversary : PRFAdversary D R, ReadsAtMost (R := fun _ : D => R) q adversary →
        prf.prfAdvantage adversary = 0 := by
  refine ⟨prf.prfAdvantage_eq_zero_of_agreeOnRestrictions, fun h =>
    agreeOnRestrictions_of_bool _ _ fun p hp => ?_⟩
  simpa only [prfAdvantage_eq_absDiff_logged, ENNReal.absDiff_eq_zero] using h p hp

end PRFScheme
