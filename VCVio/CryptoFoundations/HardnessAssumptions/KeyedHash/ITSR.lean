/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.CollisionResistance

/-!
# Interleaved target subset resilience

Interleaved target subset resilience (ITSR) is the keyed-hash property that the SPHINCS+ and
SLH-DSA security proofs use for the step that compresses the message. An ITSR problem is a keyed
hash family together with a map `indices` from hash outputs to lists of indices; the indices
selected by a key-input pair `(k, x)` are `indices (hash k x)`.

The adversary may interleave its own computation with target queries. A target query on `x`
samples a fresh key `k`, records `(k, x)` and returns `k`. The adversary then outputs a pair
`(k⋆, x⋆)`. It wins when the pair is not among the recorded targets and every index selected by
`(k⋆, x⋆)` is also selected by some recorded target. The advantage is the probability that it
wins.

Freshness is freshness of the pair: a candidate that reuses a target's input with another key,
or a target's key with another input, is not excluded. This matches the source game, and it
matters for the SLH-DSA reduction, where the sampled key is the per-message randomizer produced
by the idealized `PRF_msg`.

## Main definitions

* `KeyedHash.ITSRProblem K X Y Index`: a keyed hash family and the map from hash outputs to
  lists of indices.
* `KeyedHash.ITSRAdversary prob`: a computation with uniform randomness and the target oracle
  that outputs a candidate pair.
* `KeyedHash.ITSRProblem.Wins prob targets candidate`: the candidate is not in `targets` and
  every index it selects is selected by some target.
* `KeyedHash.ITSRTargetOracle prob`: the target oracle, which samples a key, appends the target
  to the transcript and returns the key.
* `KeyedHash.ITSRExperiment adv`: run the adversary from the empty transcript and return
  whether its candidate wins against the recorded targets.
* `KeyedHash.ITSRAdvantage adv`: the probability that the adversary's candidate wins.

## Main statements

* `KeyedHash.ITSRAdvantage_eq_evalDist_experiment`: the advantage is
  `Pr[ITSRExperiment adv = true]`.

## References

* Manuel Barbosa, François Dupressoir, Andreas Hülsing, Matthias Meijers and Pierre-Yves Strub,
  *A Tight Security Proof for SPHINCS+, Formally Verified*, Cryptology ePrint Archive,
  Report 2024/910, 2024. The ITSR game is in the EasyCrypt file `KeyedHashFunctions.eca`.
* Andreas Hülsing and Mikhail Kudinov, *Recovering the Tight Security Proof of SPHINCS+*,
  Cryptology ePrint Archive, Report 2022/346, 2022.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open CollisionResistance

namespace KeyedHash

variable {K X Y Index : Type}

/-- An ITSR problem: a keyed hash family together with the map `indices` from a hash output to
the list of indices it selects. The winning condition compares these index lists. -/
structure ITSRProblem (K X Y Index : Type) where
  /-- The keyed hash family whose targets and candidate are hashed. -/
  khf : KeyedHashFamily K X Y
  /-- The indices selected by a hash output. -/
  indices : Y → List Index

/-- Target oracle: an input is answered with an independently sampled key. -/
abbrev ITSRTargetSpec (X K : Type) : OracleSpec X := X →ₒ K

/-- Target transcript in issue order. -/
abbrev ITSRTranscript (K X : Type) := List (K × X)

/-- An ITSR adversary interleaves private uniform randomness and target queries before returning
its candidate pair. -/
structure ITSRAdversary (prob : ITSRProblem K X Y Index) where
  /-- The adversary's computation: with access to uniform randomness and the target oracle, it
  outputs a candidate key-input pair. -/
  main : OracleComp (unifSpec + ITSRTargetSpec X K) (K × X)

/-- The indices selected by one key-input pair `(k, x)`: `indices (hash k x)`. -/
def ITSRProblem.indexSet (prob : ITSRProblem K X Y Index) (kx : K × X) : List Index :=
  prob.indices (prob.khf.hash kx.1 kx.2)

/-- The indices selected by any of the recorded targets. -/
def ITSRProblem.targetIndexSet (prob : ITSRProblem K X Y Index)
    (targets : ITSRTranscript K X) : List Index :=
  targets.flatMap prob.indexSet

/-- The winning condition of the source game: the candidate pair is not among the targets, and
every index it selects is selected by some target. -/
def ITSRProblem.Wins [DecidableEq K] [DecidableEq X] [DecidableEq Index]
    (prob : ITSRProblem K X Y Index) (targets : ITSRTranscript K X) (candidate : K × X) : Prop :=
  candidate ∉ targets ∧ ∀ i ∈ prob.indexSet candidate, i ∈ prob.targetIndexSet targets

instance [DecidableEq K] [DecidableEq X] [DecidableEq Index]
    (prob : ITSRProblem K X Y Index) (targets : ITSRTranscript K X) (candidate : K × X) :
    Decidable (prob.Wins targets candidate) := by
  unfold ITSRProblem.Wins ITSRProblem.indexSet ITSRProblem.targetIndexSet
  infer_instance

/-- Target-oracle implementation. A query on `x` samples a key `k` with the family's key sampler,
appends `(k, x)` to the transcript and returns `k`. Targets are not deduplicated: the winning
condition, not the oracle, decides success. -/
@[simps -isSimp]
def ITSRTargetOracle (prob : ITSRProblem K X Y Index) :
    QueryImpl (ITSRTargetSpec X K) (StateT (ITSRTranscript K X) ProbComp) where
  toFun x := do
    let k ← (monadLift prob.khf.keygen : StateT (ITSRTranscript K X) ProbComp K)
    modify fun targets => targets ++ [(k, x)]
    return k

/-- The handler for the adversary's oracles: uniform-randomness queries are passed to `ProbComp`,
and target queries go to `ITSRTargetOracle`. -/
def ITSROracles (prob : ITSRProblem K X Y Index) :
    QueryImpl (unifSpec + ITSRTargetSpec X K) (StateT (ITSRTranscript K X) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ITSRTranscript K X) ProbComp) +
    ITSRTargetOracle prob

/-- Execute an adversary and retain its candidate and ordered target transcript. -/
def ITSRAdversary.run {prob : ITSRProblem K X Y Index} (adv : ITSRAdversary prob) :
    ProbComp ((K × X) × ITSRTranscript K X) :=
  (simulateQ (ITSROracles prob) adv.main).run []

/-- The ITSR experiment. It runs the adversary from the empty transcript, answering target queries
with `ITSRTargetOracle`, and returns whether its candidate `(k⋆, x⋆)` wins: the pair is not
among the recorded targets and every index it selects is selected by some target. -/
noncomputable def ITSRExperiment [DecidableEq K] [DecidableEq X] [DecidableEq Index]
    {prob : ITSRProblem K X Y Index} (adv : ITSRAdversary prob) : ProbComp Bool := do
  let (candidate, targets) ← adv.run
  return decide (prob.Wins targets candidate)

/-- ITSR advantage: the probability that the adversary's candidate wins against the recorded
targets, `Pr[prob.Wins targets candidate]` over a run of the adversary. By
`ITSRAdvantage_eq_evalDist_experiment` it equals `Pr[ITSRExperiment adv = true]`. -/
noncomputable def ITSRAdvantage [DecidableEq K] [DecidableEq X] [DecidableEq Index]
    {prob : ITSRProblem K X Y Index} (adv : ITSRAdversary prob) : ℝ≥0∞ :=
  Pr{
    let (candidate, targets) ← adv.run
  }[prob.Wins targets candidate]

/-- The event-style advantage agrees with the Boolean experiment's success mass. -/
theorem ITSRAdvantage_eq_evalDist_experiment [DecidableEq K] [DecidableEq X]
    [DecidableEq Index] {prob : ITSRProblem K X Y Index} (adv : ITSRAdversary prob) :
    ITSRAdvantage adv = 𝒟[ITSRExperiment adv] {true} := by
  simpa only [ITSRAdvantage, ITSRExperiment] using
    (prEvent_eq_evalDist_decide (mx := adv.run)
      (p := fun z => prob.Wins z.2 z.1))

/-- Running one target query on `x` from transcript `targets` samples a key `k` and returns `k`
with the transcript `targets ++ [(k, x)]`. -/
@[simp] theorem ITSRTargetOracle_run (prob : ITSRProblem K X Y Index)
    (x : X) (targets : ITSRTranscript K X) :
    (ITSRTargetOracle prob x).run targets =
      prob.khf.keygen >>= fun k => pure (k, targets ++ [(k, x)]) := by
  simp [ITSRTargetOracle_apply]

end KeyedHash
