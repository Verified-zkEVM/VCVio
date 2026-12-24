/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.StrongBound
public import VCVio.OracleComp.QueryTracking.RandomOracle.CacheOverlay

/-!
# Merkle Multi-Extractability in the Random Oracle Model

`extractabilityExperiment` interprets the game program `extractabilityInner` with
`OracleSpec.withCacheOverlay` under uniform answer measures. Consumers usually run programs of
`unifSpec + (Query →ₒ Y)` in the random oracle model instead: the program is simulated with
`(Query →ₒ Y).romImpl` from the empty cache, which is how `ProbCompRuntime.rom (Query →ₒ Y)`
evaluates it (`ProbCompRuntime.rom_evalDist`).

This module states the strong multi-checkpoint bound in that runtime. The game program, lifted
into `unifSpec + (Query →ₒ Y)`, has the law of `extractabilityExperiment`
(`OracleSpec.simulateQ_romImpl_liftComp_run'_evalDistEq`), so the bound carries over unchanged.
An adversary can also draw private coins from a `ProbComp` before the game starts. Averaging over
the coins gives the same bound when every adversary in the support of the coins meets the
resource hypotheses. Only the Merkle queries of each adversary count against `queryBound`: the
coins are drawn from the `unifSpec` summand.

## Main definitions

* `extractabilityInnerOfCoins`: the game program in `unifSpec + (Query →ₒ Y)` that draws
  private coins up front and then runs the game against the adversary those coins select.

## Main statements

* `simulateQ_romImpl_liftComp_extractabilityInner_run'_evalDistEq`: the game in the random
  oracle model has the law of `extractabilityExperiment`.
* `anyCheckpointDisagreement_romImpl_bound_of_prefixQueryBound`: the strong multi-checkpoint
  bound in the random oracle model.
* `anyCheckpointDisagreement_romImpl_bound_of_coins`: the same bound for an adversary with
  private coins drawn up front.
-/

public section

open OracleSpec OracleComp

namespace MerkleTreeMultiExtractability

variable {Cfg Query Address Y : Type}

/-- The game program of `unifSpec + (Query →ₒ Y)` for an adversary with private coins: it draws
`c ← coins` from the uniform summand and then runs `extractabilityInner` against `adversary c`.
The coins are independent of the random oracle, and the adversary cannot draw more coins later in
the game. -/
@[expose]
def extractabilityInnerOfCoins [DecidableEq Y]
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (rounds : ℕ)
    {C : Type} (coins : ProbComp C) (adversary : C → Adversary Cfg Query Address Y config) :
    OracleComp (unifSpec + (Query →ₒ Y)) (Transcript Cfg Query Address Y config) := do
  let c ← (liftM coins : OracleComp (unifSpec + (Query →ₒ Y)) C)
  liftComp (extractabilityInner model config rounds (adversary c)) (unifSpec + (Query →ₒ Y))

/-- The game program, lifted into `unifSpec + (Query →ₒ Y)` and run in the random oracle model
from the empty cache, has the law of `extractabilityExperiment`. -/
theorem simulateQ_romImpl_liftComp_extractabilityInner_run'_evalDistEq
    [DecidableEq Query] [DecidableEq Y] [SampleableType Y] [UniformAnswerMeasure (Query →ₒ Y)]
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (rounds : ℕ)
    (adversary : Adversary Cfg Query Address Y config) :
    (simulateQ (Query →ₒ Y).romImpl
        (liftComp (extractabilityInner model config rounds adversary)
          (unifSpec + (Query →ₒ Y)))).run' ∅ =ᵈ
      extractabilityExperiment model config rounds adversary :=
  simulateQ_romImpl_liftComp_run'_evalDistEq _ ∅

/-- **Strong multi-checkpoint bound in the random oracle model.**

The game program, lifted into `unifSpec + (Query →ₒ Y)`, runs under `(Query →ₒ Y).romImpl` from
the empty cache. The hypotheses are those of
`anyCheckpointDisagreement_rom_bound_of_prefixQueryBound`: `queryBound` bounds the adversary's
Merkle queries in all commitment phases and in opening production, and `verifierOverhead` bounds
the honest verifier's queries. -/
theorem anyCheckpointDisagreement_romImpl_bound_of_prefixQueryBound
    [DecidableEq Query] [DecidableEq Address] [DecidableEq Y] [SampleableType Y]
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (rounds : ℕ)
    (adversary : Adversary Cfg Query Address Y config)
    (queryBound nodeBudget checkpointCount verifierOverhead perCheckpoint : ℕ)
    (hquery : adversary.IsAdversaryPrefixQueryBound rounds queryBound)
    (hverifier : adversary.HasVerifierQueryBound verifierOverhead)
    (hconfig : ∀ tag, config.nodeBudget tag ≤ perCheckpoint)
    (hnodes : rounds * perCheckpoint ≤ nodeBudget)
    (hcheckpoints : rounds ≤ checkpointCount) :
    Pr{let z ← (simulateQ (Query →ₒ Y).romImpl
          (liftComp (extractabilityInner model config rounds adversary)
            (unifSpec + (Query →ₒ Y)))).run' ∅}[
        Transcript.HasAnyCheckpointExtractionDisagreement model z] ≤
      (multiCheckpointROMErrorNumerator nodeBudget checkpointCount verifierOverhead
        queryBound : ENNReal) * (Nat.card Y : ENNReal)⁻¹ := by
  let : UniformAnswerMeasure (Query →ₒ Y) := .ofFiniteNonempty _
  rw [(simulateQ_romImpl_liftComp_extractabilityInner_run'_evalDistEq model config rounds
    adversary).prEvent_eq]
  exact anyCheckpointDisagreement_rom_bound_of_prefixQueryBound model config rounds adversary
    queryBound nodeBudget checkpointCount verifierOverhead perCheckpoint hquery hverifier hconfig
    hnodes hcheckpoints

/-- **Strong multi-checkpoint bound for private coins drawn up front.**

The adversary draws `c ← coins` before the game and then plays as `adversary c`; the program
`extractabilityInnerOfCoins` runs in the random oracle model from the empty cache. If every
`adversary c` with `c` in the support of `coins` meets the query and verifier bounds, the bound
of `anyCheckpointDisagreement_romImpl_bound_of_prefixQueryBound` holds unchanged. The coin draw
is not charged to `queryBound`. -/
theorem anyCheckpointDisagreement_romImpl_bound_of_coins
    [DecidableEq Query] [DecidableEq Address] [DecidableEq Y] [SampleableType Y]
    (model : MerkleTreeExtractability.NodeQueryModel Query Address Y)
    (config : Configuration Cfg Address) (rounds : ℕ)
    {C : Type} (coins : ProbComp C) (adversary : C → Adversary Cfg Query Address Y config)
    (queryBound nodeBudget checkpointCount verifierOverhead perCheckpoint : ℕ)
    (hquery : ∀ c ∈ support coins, (adversary c).IsAdversaryPrefixQueryBound rounds queryBound)
    (hverifier : ∀ c ∈ support coins, (adversary c).HasVerifierQueryBound verifierOverhead)
    (hconfig : ∀ tag, config.nodeBudget tag ≤ perCheckpoint)
    (hnodes : rounds * perCheckpoint ≤ nodeBudget)
    (hcheckpoints : rounds ≤ checkpointCount) :
    Pr{let z ← (simulateQ (Query →ₒ Y).romImpl
          (extractabilityInnerOfCoins model config rounds coins adversary)).run' ∅}[
        Transcript.HasAnyCheckpointExtractionDisagreement model z] ≤
      (multiCheckpointROMErrorNumerator nodeBudget checkpointCount verifierOverhead
        queryBound : ENNReal) * (Nat.card Y : ENNReal)⁻¹ := by
  rw [extractabilityInnerOfCoins, simulateQ_bind, roSim.run'_liftM_bind]
  exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun c hc =>
    anyCheckpointDisagreement_romImpl_bound_of_prefixQueryBound model config rounds (adversary c)
      queryBound nodeBudget checkpointCount verifierOverhead perCheckpoint (hquery c hc)
      (hverifier c hc) hconfig hnodes hcheckpoints

end MerkleTreeMultiExtractability
