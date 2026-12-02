/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.CryptoFoundations.SignatureAlg.CountedExperiment.Relabel
public import VCVio.OracleComp.QueryTracking.RandomOracle.AnswerRelabel

/-!
# Changing the answer types of a counted experiment in the random oracle model

This file runs the counted experiment over `unifSpec + R` and its relabelled version over
`unifSpec + S` (`VCVio/CryptoFoundations/SignatureAlg/CountedExperiment/Relabel.lean`) with a
logged lazy random oracle. Uniform queries are forwarded with no state. Hash queries are answered
by `R.randomOracle.withLogging` or `S.randomOracle.withLogging`, which caches the answers and logs
each hash query with its answer. Only the hash answers change type, by `e`.

If each `e input` maps the uniform distribution on `R input` to the uniform distribution on
`S input`, the two runs have the same distribution once the answers in the hash log and in the
final cache are mapped by `e`. The candidate, signing replies, verification result and cost
agree, and the runs may start from any cache.

## Main statements

* `SignatureAlg.SigningView.countedExperiment_world_transport`: the two runs have the same
  distribution.
-/

public section

open OracleComp OracleSpec SignatureAlg SignatureAlg.SigningView
open OracleComp.RandomOracleAnswerRelabel

namespace SignatureAlg.SigningView

/-- Let `e input` map the uniform distribution on `R input` to the uniform distribution on
`S input` for every input, and let `policyR event = policyS (relabelEvent event)` for every event.
Run the relabelled counted experiment with the logged random oracle of `S`, from `cache` with its
answers mapped by `e`. It has the same distribution as the run of the original counted
experiment with the logged random oracle of `R` from `cache`, with the answers in the hash log
and the final cache mapped by `e`. The observation is the same on both sides. -/
theorem countedExperiment_world_transport {ι : Type} [DecidableEq ι]
    {R S : OracleSpec ι} [∀ input, SampleableType (R input)]
    [∀ input, SampleableType (S input)] {Request PK SK Sig Reply C : Type} [AddMonoid C]
    (e : ∀ input, R input ≃ S input)
    (he : ∀ input,
      e input <$> ($ᵗ R input : ProbComp (R input)) =ᵈ
        ($ᵗ S input : ProbComp (S input)))
    (policyR : Event (unifSpec + R) Request → C)
    (policyS : Event (unifSpec + S) Request → C)
    (view : SigningView (OracleComp (unifSpec + R)) Request PK SK Sig Reply)
    (main : PK → OracleComp ((unifSpec + R) + (Request →ₒ Reply)) (Request × Sig))
    (diagram : ∀ event, policyR event = policyS (relabelEvent event)) (cache : R.QueryCache) :
    let HR := (unifFwdImpl R).liftTarget
        (WriterT (QueryLog R) (StateT R.QueryCache ProbComp)) + R.randomOracle.withLogging
    let HS := (unifFwdImpl S).liftTarget
        (WriterT (QueryLog S) (StateT S.QueryCache ProbComp)) + S.randomOracle.withLogging
    (simulateQ HS
        (countedExperiment policyS (relabelView (worldAnswers e) view)
          (relabelMain (worldAnswers e) main))).run.run
          (QueryCache.mapAnswers (fun input => e input) cache) =ᵈ
      (fun output => ((output.1.1, QueryLog.mapAnswers e output.1.2),
        QueryCache.mapAnswers (fun input => e input) output.2)) <$>
        (simulateQ HR (countedExperiment policyR view main)).run.run cache := by
  have h := evalDist_logged_world_run e he (countedExperiment policyR view main) cache
  rw [countedExperiment_relabel (worldAnswers e) policyR policyS view main diagram] at h
  exact h

end SignatureAlg.SigningView
