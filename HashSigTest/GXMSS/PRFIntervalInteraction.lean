/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.PRFDerivedOracleInteraction
public import HashSigTest.GXMSS.PRFDerivedInterval
import VCVio.OracleComp.Coinductive.DynSystem

/-!
# The PRF reduction for interval generalized XMSS: examples

An adversary that signs at an active epoch, repeats that request and signs at an inactive epoch
makes three signing queries. The reduction built from it is instantiated with a PRF whose key
generator is not uniform, for the real-experiment equality and for the function-query bound.
At an interval with one active epoch the bound charges the retry budget once, not once per
signing query. One run of the reduction lists its function queries in order.
-/

public section
namespace GXMSS.PRFInteractionProbe
open OracleComp OracleSpec SyncSignatureAlg GXMSS.Probe GXMSS.IntervalMerkle
open GXMSS.Interval.PRFDerived.Unforgeability

/-- The captured key sampler derives a Boolean from a uniform three-way draw. -/
@[expose] def prf : PRFScheme Bool (GXMSS.Interval.PRFDerived.Query Unit Unit 3 1)
    (List ℕ × Bool) where
  keygen := do
    let i ← $ᵗ (Fin 3)
    pure (i.val == 0)
  eval := PRFIntervalProbe.evaluate

/-- One active request, its repetition and an inactive request are three signing calls. -/
@[expose] def adversary : UnforgeableAdversary unifSpec (PublicKey Unit (List ℕ)) (Fin 8) Unit
    (Signature Bool (List ℕ) 3 1) where
  forge _ := do
    let sig ← (unifSpec + signingSpec (Fin 8) Unit (Signature Bool (List ℕ) 3 1)).query
      (.inr (2, ()))
    let _ ← (unifSpec + signingSpec (Fin 8) Unit (Signature Bool (List ℕ) 3 1)).query
      (.inr (2, ()))
    let _ ← (unifSpec + signingSpec (Fin 8) Unit (Signature Bool (List ℕ) 3 1)).query
      (.inr (0, ()))
    pure (2, (), sig.getD ⟨false, fun _ => [], fun _ => []⟩)

/-- Repetition and inactivity do not reduce the all-request source count. -/
theorem three_requests : SigningQueryBound 3 adversary := by
  intro pk
  suffices ∀ sig : Option (Signature Bool (List ℕ) 3 1),
      IsQueryBoundP (pure (2, (), sig.getD ⟨false, fun _ => [], fun _ => []⟩) :
        OracleComp (unifSpec + signingSpec (Fin 8) Unit (Signature Bool (List ℕ) 3 1))
          (Forgery (Fin 8) Unit (Signature Bool (List ℕ) 3 1)))
        (fun q => q.isRight = true) 0 by
    simpa [adversary] using this
  intro sig
  exact isQueryBoundP_pure _ _ _

/-- The first-request refusal behavior does not turn this into a one-request source program. -/
theorem not_one_request : ¬ SigningQueryBound 1 adversary := by
  intro h
  have hbudget := h ⟨[], ()⟩
  simp [adversary] at hbudget

/-- With a budget of zero the reduction is charged only for the setup queries. -/
theorem budget_zero_count (qs : ℕ) :
    functionQueryCount PRFIntervalProbe.interior 1 qs 0 =
      keyMaterialQueryCount PRFIntervalProbe.interior 1 := by
  simp [functionQueryCount]

/-- The reduction for this adversary, at retry budget two, makes at most the setup queries plus
two for each of its three signing queries, as many as the interval's active epochs. The budget
and the number of signing queries differ, so the bound cannot have them exchanged. -/
theorem reduction_budget :
    IsQueryBoundP (prfReduction (ChainProbe.traceInstance 3 3) enc
      PRFIntervalProbe.projection 2 PRFIntervalProbe.interior adversary)
      (fun q => q.isRight = true) (keyMaterialQueryCount PRFIntervalProbe.interior 1 + 3 * 2) :=
  prfReduction_functionQuery_bound (ChainProbe.traceInstance 3 3) enc
    PRFIntervalProbe.projection 3 2 PRFIntervalProbe.interior adversary three_requests

/-- The interval whose only active epoch is the adversary's first epoch. -/
@[expose] def oneEpoch : NonemptyInterval (Fin (2 ^ 3)) := ⟨(2, 2), le_rfl⟩

/-- At `oneEpoch` the three signing queries exceed the one active epoch, so the reduction is
charged the retry budget two once: only the first request at epoch two makes function queries.
This fails if the count charges every signing query (`3 * 2`). -/
theorem one_active_epoch_budget :
    IsQueryBoundP (prfReduction (ChainProbe.traceInstance 3 3) enc
      PRFIntervalProbe.projection 2 oneEpoch adversary)
      (fun q => q.isRight = true) (keyMaterialQueryCount oneEpoch 1 + 1 * 2) :=
  prfReduction_functionQuery_bound (ChainProbe.traceInstance 3 3) enc
    PRFIntervalProbe.projection 3 2 oneEpoch adversary three_requests

private abbrev Input := GXMSS.Interval.PRFDerived.Query Unit Unit 3 1

private def emptyAnswers : OracleHandler (PRFScheme.PRFOracleSpec Input (List ℕ × Bool)) :=
  OracleHandler.ofFn fun
    | .inl n => (0 : Fin (n + 1))
    | .inr _ => ([], false)

/-- The reduction asks for the public seed, the starts at the active epochs two to four and the
fillers in the order of `Subtree.frontierNodes`. The first request at epoch two then asks for both
randomizers of its budget, and the repeated and the inactive request ask for nothing. The bounds
and laws of `fillerQueries` leave the order of the fillers open. -/
private theorem function_query_order :
    (transcript emptyAnswers (prfReduction (ChainProbe.traceInstance 3 3) enc
      PRFIntervalProbe.projection 2 PRFIntervalProbe.interior adversary)).map Sigma.fst =
      [.inr (.complete .publicSeed), .inr (.complete (.start () 2 0)),
        .inr (.complete (.start () 3 0)), .inr (.complete (.start () 4 0)),
        .inr (.filler () 0 5), .inr (.filler () 1 0), .inr (.filler () 1 3),
        .inr (.complete (.retry () 2 () 0)), .inr (.complete (.retry () 2 () 1))] :=
  rfl

/-- Against the real PRF with a non-uniform key generator, the reduction for this adversary is
the strong unforgeability experiment of the PRF-derived scheme. -/
theorem reduction_real :
    prf.prfRealExperiment (prfReduction (ChainProbe.traceInstance 3 3) enc
      PRFIntervalProbe.projection 3 PRFIntervalProbe.interior adversary) =
      (GXMSS.Interval.PRFDerived.scheme (ChainProbe.traceInstance 3 3) enc prf
        PRFIntervalProbe.projection 3 PRFIntervalProbe.interior).strongUnforgeableExperiment
          adversary :=
  prfRealExperiment_prfReduction (ChainProbe.traceInstance 3 3) enc prf
    PRFIntervalProbe.projection 3 PRFIntervalProbe.interior adversary

end GXMSS.PRFInteractionProbe
