/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.Collection
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.SMDTDSPRFinalValidity
public import VCVio.OracleComp.SimSemantics.Append

/-!
# Single-function, distinct-tweak, multi-target decisional second-preimage resistance (SM-DT-DSPR)

This file defines SM-DT-DSPR for a tweakable hash `th` with a finite message space, in the
presentation that rejects an invalid query when it arrives. The game has the two phases of
SM-DT-TCR. The experiment samples a public seed `pk ← th.seedGen` and withholds it while the
adversary selects up to `numTargets` targets: the adversary sends `(tweak, message)` pairs to the
challenge oracle, which answers with their hashes and records them, and it may evaluate the other
members of the collection through `TweakableHash.collectionOracle`. In the second phase the
adversary receives the seed and outputs, through
`SM_DT_DSPR_Adversary.guess : State → PkSeed → ProbComp (ℕ × Bool)`, a target index `j` and a bit
`b` in place of a colliding message.

The adversary wins `TweakableHash.SM_DT_DSPR_Experiment` when the challenge history has a `j`-th
target `(t, m)` and `b = true` exactly when `m` has a second preimage, that is, when
`TweakableHash.SecondPreimageExists th pk t m` holds: some `m' ≠ m` has
`th.eval pk t m' = th.eval pk t m`.

The security quantity is **not** this success probability. `TweakableHash.SM_DT_DSPR_SPExperiment`
is the `SPprob` baseline of the source proof: it runs the same adversary, through target selection
and the guess, but accepts exactly when the named target has a second preimage, whatever the
guessed bit. The advantage `TweakableHash.SM_DT_DSPR_Advantage` is the truncated difference
`Pr[DSPR] - Pr[SPprob]` in `ℝ≥0∞`, which is `0` when the baseline is larger.

The prose below shortens the name to SM-DSPR; the declaration names keep the full label.

## Main definitions

* `TweakableHash.SM_DT_DSPR_Problem`: the attacked hash, the collection and the target cap.
  `TweakableHash.SM_DT_DSPR_Problem.standalone` is the problem at the empty collection.
* `TweakableHash.SM_DT_DSPR_Adversary`: the two phases `choose` and `guess`.
* `TweakableHash.SM_DT_DSPR_challengeOracle`, `TweakableHash.SM_DT_DSPR_oracles`: the challenge
  oracle, and the three oracles over one shared state.
* `TweakableHash.SM_DT_DSPR_Experiment`, `TweakableHash.SM_DT_DSPR_SPExperiment`: the prediction
  experiment and the `SPprob` baseline.
* `TweakableHash.SM_DT_DSPR_Success`, `TweakableHash.SM_DT_DSPR_SPProbability`: the probabilities
  that the two experiments return `true`.
* `TweakableHash.SM_DT_DSPR_Advantage`: `SM_DT_DSPR_Success - SM_DT_DSPR_SPProbability`.

## Main statements

* `TweakableHash.SM_DT_DSPR_challengeOracle_run_of_fresh`: an accepted query is answered with its
  hash and appended to the challenge history.
* `TweakableHash.SM_DT_DSPR_challengeOracle_run_of_reused`,
  `TweakableHash.SM_DT_DSPR_challengeOracle_run_of_full`,
  `TweakableHash.SM_DT_DSPR_challengeOracle_run_of_collection_clash`: the three causes of
  rejection.

## Implementation notes

`numTargets` bounds the accepted challenge queries and is the only query bound in the game. The
challenge oracle enforces it, and the tweak discipline, by answering `none` to a query over the
cap or at a tweak already used, as `TweakableHash.SM_DT_TCR_challengeOracle` does. The module
docstring of `HardnessAssumptions/TweakableHash/Collection.lean` explains why the oracles, and not
the winning condition, enforce the tweak discipline.

The experiment, the baseline and the advantage have the same form as
`TweakableHash.SM_DT_DSPR_SourceFinalValidity.experiment`,
`TweakableHash.SM_DT_DSPR_SourceFinalValidity.spExperiment` and
`TweakableHash.SM_DT_DSPR_SourceFinalValidity.advantage`, because the baseline depends on what
counts as winning, not on how the game handles an invalid query.
`TweakableHash.SecondPreimageExists` and its `Decidable` instance come from
`SMDTDSPRFinalValidity.lean` and are not restated here.

HK22 Definition 6 and BDHMS24 Figures 8 and 9 both present SM-DT-DSPR only with final-validity
semantics: the distinctness of target tweaks is a conjunct `DIST` checked once after the guess, not
a rejection of each query. Neither paper, nor DKKW25, whose §3.1 gives the rejection-on-arrival
presentation that SM-DT-TCR and SM-DT-PRE follow here, presents a rejection-on-arrival decisional
second-preimage game. This file applies that rejection discipline to the decisional
second-preimage game of HK22, to match its final-validity counterpart. The game is therefore not
a transcription of a numbered definition in the cited sources.

## References

* [HK22] Hülsing and Kudinov, *Recovering the Tight Security Proof of SPHINCS+*,
  [ePrint 2022/346](https://eprint.iacr.org/2022/346), Def. 6.
* [BDHMS24] Barbosa, Dupressoir, Hülsing, Meijers and Strub, *A Tight Security Proof for SPHINCS+,
  Formally Verified*, [ePrint 2024/910](https://eprint.iacr.org/2024/910), Fig. 8 and Fig. 9.
* [DKKW25] Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum
  Ethereum*, [ePrint 2025/055](https://eprint.iacr.org/2025/055), §3.1, for the
  rejection-on-arrival discipline applied here. DKKW25 does not present a decisional
  second-preimage game.
-/

public section

namespace TweakableHash

open OracleComp OracleSpec ENNReal

variable {ι PkSeed Tweak M Y : Type}

/-! ## The game -/

/-- The challenge oracle's signature: a query is a `(tweak, message)` pair, and the response is
`Option Y`, with `none` marking a rejected query. -/
abbrev SM_DT_DSPR_challengeSpec (Tweak M Y : Type) : OracleSpec (Tweak × M) :=
  (Tweak × M) →ₒ Option Y

/-- An SM-DT-DSPR problem: the tweakable hash under attack, the collection its other members form,
and the bound on the number of targets the adversary may select. -/
structure SM_DT_DSPR_Problem (ι PkSeed Tweak M Y : Type) where
  /-- The tweakable hash whose second-preimage structure is being predicted. -/
  th : TweakableHash PkSeed Tweak M Y
  /-- The rest of the collection, evaluable by the adversary at the game's seed. -/
  thColl : TweakableHashCollection ι PkSeed Tweak Y
  /-- The cap on accepted challenge-oracle queries. -/
  numTargets : ℕ

/-- The stand-alone SM-DT-DSPR problem, at the empty collection: the collection oracle's query type
is uninhabited, so the adversary has only the challenge oracle. -/
@[expose] def SM_DT_DSPR_Problem.standalone
    (th : TweakableHash PkSeed Tweak M Y) (numTargets : ℕ) :
    SM_DT_DSPR_Problem Empty PkSeed Tweak M Y where
  th := th
  thColl := .empty PkSeed Tweak Y
  numTargets := numTargets

/-- The state threaded through both oracles of the SM-DT-DSPR game: the challenge history of
accepted `(tweak, message)` targets, and the list of tweaks spent on the collection oracle. -/
abbrev SM_DT_DSPR_State (Tweak M : Type) : Type := List (Tweak × M) × List Tweak

/-- An SM-DT-DSPR adversary. `choose` selects targets through the challenge oracle, may evaluate
the rest of the collection, and has private uniform randomness without access to the public seed;
`guess` receives the seed and the private state, and has no oracle. It names a target index and
predicts whether that target has a second preimage. -/
structure SM_DT_DSPR_Adversary (prob : SM_DT_DSPR_Problem ι PkSeed Tweak M Y) where
  /-- Private state carried from `choose` to `guess`. -/
  State : Type
  /-- Select targets through the challenge oracle, with private uniform randomness and collection
  access. The public seed is not an input. -/
  choose : OracleComp
    (unifSpec + (SM_DT_DSPR_challengeSpec Tweak M Y + collectionSpec prob.thColl)) State
  /-- Given the revealed public seed, name a target index and predict whether it has a second
  preimage. -/
  guess : State → PkSeed → ProbComp (ℕ × Bool)

/-- The challenge oracle at a public seed, answering with the hash of the queried `(tweak, message)`
pair and recording that pair in the challenge history. A query is rejected with `none` when the
target cap is reached, when its tweak already occurs in the challenge history, or when its tweak has
been spent on the collection oracle; a rejected query leaves the state untouched.

Accepted queries are appended, so the history is in issue order and its `j`-th entry is the `j`-th
target. -/
@[expose, simps] def SM_DT_DSPR_challengeOracle [DecidableEq Tweak]
    (prob : SM_DT_DSPR_Problem ι PkSeed Tweak M Y) (pk : PkSeed) :
    QueryImpl (SM_DT_DSPR_challengeSpec Tweak M Y)
      (StateT (SM_DT_DSPR_State Tweak M) ProbComp) where
  toFun tm := do
    let (qsChal, twsColl) ← get
    if prob.numTargets ≤ qsChal.length ∨ ¬ TweakFresh Prod.fst qsChal twsColl tm.1 then
      return none
    else
      set (qsChal ++ [tm], twsColl)
      return some (prob.th.eval pk tm.1 tm.2)

/-- Both oracles of the SM-DT-DSPR game over the shared state, at a public seed. -/
@[expose] def SM_DT_DSPR_oracles [DecidableEq Tweak] (prob : SM_DT_DSPR_Problem ι PkSeed Tweak M Y)
    (pk : PkSeed) :
    QueryImpl (unifSpec + (SM_DT_DSPR_challengeSpec Tweak M Y + collectionSpec prob.thColl))
      (StateT (SM_DT_DSPR_State Tweak M) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (SM_DT_DSPR_State Tweak M) ProbComp) +
    (SM_DT_DSPR_challengeOracle prob pk +
      collectionOracle (Q := Tweak × M) Prod.fst prob.thColl pk)

/-- The SM-DT-DSPR experiment. It samples the public seed, runs `choose` against both oracles
without the seed, then runs `guess` with the seed and without the oracles. The adversary wins by
naming a recorded target `j` and correctly predicting whether it has a second preimage. An index
outside the challenge history loses. -/
@[expose] noncomputable def SM_DT_DSPR_Experiment [Fintype M] [DecidableEq Tweak] [DecidableEq M]
    [DecidableEq Y] {prob : SM_DT_DSPR_Problem ι PkSeed Tweak M Y}
    (adv : SM_DT_DSPR_Adversary prob) : ProbComp Bool := do
  let pk ← prob.th.seedGen
  let (st, qsChal, _) ← (simulateQ (SM_DT_DSPR_oracles prob pk) adv.choose).run ([], [])
  let (j, b) ← adv.guess st pk
  match qsChal[j]? with
  | none => return false
  | some (t, m) => return decide (SecondPreimageExists prob.th pk t m ↔ b = true)

/-- The `SPprob` baseline of the source proof. It runs exactly the same adversary and uses the
same named index, but ignores the guessed bit and accepts iff that target has a second preimage. An
index outside the challenge history loses. -/
@[expose] noncomputable def SM_DT_DSPR_SPExperiment [Fintype M] [DecidableEq Tweak] [DecidableEq M]
    [DecidableEq Y] {prob : SM_DT_DSPR_Problem ι PkSeed Tweak M Y}
    (adv : SM_DT_DSPR_Adversary prob) : ProbComp Bool := do
  let pk ← prob.th.seedGen
  let (st, qsChal, _) ← (simulateQ (SM_DT_DSPR_oracles prob pk) adv.choose).run ([], [])
  let (j, _) ← adv.guess st pk
  match qsChal[j]? with
  | none => return false
  | some (t, m) => return decide (SecondPreimageExists prob.th pk t m)

/-- The SM-DT-DSPR prediction success probability, `Pr[SM_DT_DSPR_Experiment adv = true]`. It is
a separate definition from the advantage so that a caller cannot omit the baseline subtraction by
accident. -/
@[expose] noncomputable def SM_DT_DSPR_Success [Fintype M] [DecidableEq Tweak] [DecidableEq M]
    [DecidableEq Y] {prob : SM_DT_DSPR_Problem ι PkSeed Tweak M Y}
    (adv : SM_DT_DSPR_Adversary prob) : ℝ≥0∞ :=
  𝒟[SM_DT_DSPR_Experiment adv] {true}

/-- The `SPprob` baseline, `Pr[SM_DT_DSPR_SPExperiment adv = true]`: the probability that the
named target has a second preimage. -/
@[expose] noncomputable def SM_DT_DSPR_SPProbability [Fintype M] [DecidableEq Tweak] [DecidableEq M]
    [DecidableEq Y] {prob : SM_DT_DSPR_Problem ι PkSeed Tweak M Y}
    (adv : SM_DT_DSPR_Adversary prob) : ℝ≥0∞ :=
  𝒟[SM_DT_DSPR_SPExperiment adv] {true}

/-- The SM-DT-DSPR advantage: the truncated difference `Pr[DSPR] - Pr[SPprob]` in `ℝ≥0∞` of
`SM_DT_DSPR_Success` and `SM_DT_DSPR_SPProbability`. It is `0` when the baseline is larger. -/
@[expose] noncomputable def SM_DT_DSPR_Advantage [Fintype M] [DecidableEq Tweak] [DecidableEq M]
    [DecidableEq Y] {prob : SM_DT_DSPR_Problem ι PkSeed Tweak M Y}
    (adv : SM_DT_DSPR_Adversary prob) : ℝ≥0∞ :=
  SM_DT_DSPR_Success adv - SM_DT_DSPR_SPProbability adv

/-! ## Basic properties and conventions -/

variable [DecidableEq Tweak] {prob : SM_DT_DSPR_Problem ι PkSeed Tweak M Y} {pk : PkSeed}
  {t : Tweak} {m : M} {qsChal : List (Tweak × M)} {twsColl : List Tweak}

/-- A query with a tweak fresh to both histories, below the target cap, is answered with the hash
and appended to the end of the challenge history. -/
theorem SM_DT_DSPR_challengeOracle_run_of_fresh (hlen : qsChal.length < prob.numTargets)
    (hfresh : TweakFresh Prod.fst qsChal twsColl t) :
    (SM_DT_DSPR_challengeOracle prob pk (t, m)).run (qsChal, twsColl) =
      pure (some (prob.th.eval pk t m), (qsChal ++ [(t, m)], twsColl)) := by
  simp [SM_DT_DSPR_challengeOracle_apply, Nat.not_le.mpr hlen, hfresh]

/-- A query reusing a tweak already in the challenge history is rejected, and the state is
unchanged. -/
theorem SM_DT_DSPR_challengeOracle_run_of_reused (m' : M) (hmem : (t, m') ∈ qsChal) :
    (SM_DT_DSPR_challengeOracle prob pk (t, m)).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  have hres : TweakReserved Prod.fst qsChal t := ⟨(t, m'), hmem, rfl⟩
  simp [SM_DT_DSPR_challengeOracle_apply, TweakFresh, hres]

/-- A query at the target cap is rejected, and the state is unchanged. -/
theorem SM_DT_DSPR_challengeOracle_run_of_full (hlen : prob.numTargets ≤ qsChal.length) :
    (SM_DT_DSPR_challengeOracle prob pk (t, m)).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  simp [SM_DT_DSPR_challengeOracle_apply, hlen]

/-- A query at a tweak already spent on the collection oracle is rejected, and the state is
unchanged. This is the half of the two tweak sets' disjointness that the challenge oracle enforces;
`collectionOracle_run_of_challenge_clash` is the other. -/
theorem SM_DT_DSPR_challengeOracle_run_of_collection_clash (hmem : t ∈ twsColl) :
    (SM_DT_DSPR_challengeOracle prob pk (t, m)).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  simp [SM_DT_DSPR_challengeOracle_apply, TweakFresh, hmem]

end TweakableHash
