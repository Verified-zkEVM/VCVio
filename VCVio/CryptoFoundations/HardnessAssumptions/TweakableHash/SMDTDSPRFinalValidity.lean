/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.FinalValidity
public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

/-!
# Source-final-validity SM-DT-DSPR

This file defines single-function, distinct-tweak, multi-target decisional second-preimage
resistance (SM-DT-DSPR) with the final-validity semantics of its source games. The experiment
samples a public seed and withholds it while the adversary selects targets: the adversary sends
`(tweak, message)` pairs to the challenge oracle, which answers every query with its hash, and it
may evaluate the other members of a tweakable-hash collection. Every challenge and collection query
is answered and recorded in a `TweakableHash.SourceFinalValidity.State`, whose validity bit is
cleared by a query over the cap, a repeated target tweak, or a target tweak also used in a
collection query. After the seed is revealed, the adversary outputs a target index `j` and a bit
`b`.

The adversary wins `TweakableHash.SM_DT_DSPR_SourceFinalValidity.experiment` when the validity bit
is still set, the challenge history has a `j`-th target `(t, m)`, and `b = true` exactly when
`TweakableHash.SecondPreimageExists th pk t m` holds. The declarations are in the namespace
`TweakableHash.SM_DT_DSPR_SourceFinalValidity`, which keeps them apart from the
rejection-on-arrival game `TweakableHash.SM_DT_DSPR_Experiment` of `SMDTDSPR.lean`.

The security quantity is **not** this success probability.
`TweakableHash.SM_DT_DSPR_SourceFinalValidity.spExperiment` is the `SPprob` baseline of the source
proof: it runs the same adversary, through target selection and prediction, but accepts exactly
when the selected target has a second preimage, whatever the guessed bit. The advantage
`TweakableHash.SM_DT_DSPR_SourceFinalValidity.advantage` is the truncated difference
`Pr[DSPR] - Pr[SPprob]` in `ℝ≥0∞`, that is, `max 0 (Pr[DSPR] - Pr[SPprob])`.

The message space is finite because the winning condition decides whether a second preimage
exists. This matches the finite input type of the EasyCrypt development.

## Main definitions

* `TweakableHash.SecondPreimageExists th pk t m`: some message other than `m` has the same hash
  under `pk` and `t`.
* `TweakableHash.SM_DT_DSPR_SourceFinalValidity.Problem`: the attacked hash, the collection and the
  target cap. `TweakableHash.SM_DT_DSPR_SourceFinalValidity.Problem.standalone` is the problem at
  the empty collection.
* `TweakableHash.SM_DT_DSPR_SourceFinalValidity.Adversary`: the phases `choose` and `guess`.
* `TweakableHash.SM_DT_DSPR_SourceFinalValidity.challengeOracle`,
  `TweakableHash.SM_DT_DSPR_SourceFinalValidity.oracles`: the challenge oracle, and the three
  oracles over one monitor state.
* `TweakableHash.SM_DT_DSPR_SourceFinalValidity.experiment`,
  `TweakableHash.SM_DT_DSPR_SourceFinalValidity.spExperiment`: the prediction experiment and the
  baseline.
* `TweakableHash.SM_DT_DSPR_SourceFinalValidity.Success`,
  `TweakableHash.SM_DT_DSPR_SourceFinalValidity.SPProbability`,
  `TweakableHash.SM_DT_DSPR_SourceFinalValidity.advantage`: the two probabilities and their
  truncated difference.

## Main statements

* `TweakableHash.SM_DT_DSPR_SourceFinalValidity.challengeOracle_run`: every challenge query is
  answered and recorded.
* `TweakableHash.SM_DT_DSPR_SourceFinalValidity.valid_eq_decide_valid_of_reachable`: on every state
  that target selection can reach, the validity bit is `decide` of the final predicate.

## References

* [BDHMS24] Barbosa, Dupressoir, Hülsing, Meijers and Strub, *A Tight Security Proof for SPHINCS+,
  Formally Verified*, [ePrint 2024/910](https://eprint.iacr.org/2024/910), and its EasyCrypt theory
  `TweakableHashFunctions.SMDTDSPR` in `proofs/TweakableHashFunctions.eca`.
* [HK22] Hülsing and Kudinov, *Recovering the Tight Security Proof of SPHINCS+*,
  [ePrint 2022/346](https://eprint.iacr.org/2022/346).
* [DKKW25] Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum
  Ethereum*, [ePrint 2025/055](https://eprint.iacr.org/2025/055), §3.1.
-/

@[expose] public section

namespace TweakableHash

open OracleComp OracleSpec ENNReal

variable {ι PkSeed Tweak M Y : Type}

/-! ## The second-preimage predicate -/

/-- `m` has a distinct second preimage under the fixed seed and tweak. -/
def SecondPreimageExists (th : TweakableHash PkSeed Tweak M Y) (pk : PkSeed) (t : Tweak)
    (m : M) : Prop :=
  ∃ m' : M, m ≠ m' ∧ th.eval pk t m = th.eval pk t m'

instance [Fintype M] [DecidableEq M] [DecidableEq Y]
    (th : TweakableHash PkSeed Tweak M Y) (pk : PkSeed) (t : Tweak) (m : M) :
    Decidable (SecondPreimageExists th pk t m) :=
  inferInstanceAs (Decidable (∃ m' : M, m ≠ m' ∧ th.eval pk t m = th.eval pk t m'))

namespace SM_DT_DSPR_SourceFinalValidity

/-! ## The game -/

/-- A DSPR challenge selects a `(tweak, message)` target and always returns its image. -/
abbrev challengeSpec (Tweak M Y : Type) : OracleSpec (Tweak × M) :=
  (Tweak × M) →ₒ Y

/-- An SM-DT-DSPR problem: attacked hash, shared collection, and target cap. -/
structure Problem (ι PkSeed Tweak M Y : Type) where
  /-- The tweakable hash whose second-preimage structure is being predicted. -/
  th : TweakableHash PkSeed Tweak M Y
  /-- The rest of the collection, available during target selection at the same hidden seed. -/
  thColl : TweakableHashCollection ι PkSeed Tweak Y
  /-- The maximum number of challenge queries allowed by final validity. -/
  numTargets : ℕ

/-- The stand-alone DSPR problem, whose collection oracle is unqueryable. -/
def Problem.standalone (th : TweakableHash PkSeed Tweak M Y) (numTargets : ℕ) :
    Problem Empty PkSeed Tweak M Y where
  th := th
  thColl := .empty PkSeed Tweak Y
  numTargets := numTargets

/-- Shared histories and final-validity poison bit for the DSPR game. -/
abbrev State (Tweak M : Type) : Type := SourceFinalValidity.State (Tweak × M) Tweak

/-- An SM-DT-DSPR adversary. `choose` has the challenge and collection oracles but not the seed;
`guess` has the seed but no oracle. The types of the two phases enforce this separation. -/
structure Adversary (prob : Problem ι PkSeed Tweak M Y) where
  /-- Private state passed from target selection to prediction. -/
  State : Type
  /-- Select targets, with private randomness and collection access but without the public seed. -/
  choose : OracleComp
    (unifSpec +
      (challengeSpec Tweak M Y + SourceFinalValidity.collectionSpec prob.thColl)) State
  /-- After the seed is revealed, select a target index and predict second-preimage existence. -/
  guess : State → PkSeed → ProbComp (ℕ × Bool)

/-- The DSPR challenge oracle. Every query is answered and recorded. A cap or tweak-discipline
violation poisons the state instead of rejecting the query. -/
@[simps]
def challengeOracle [DecidableEq Tweak]
    (prob : Problem ι PkSeed Tweak M Y) (pk : PkSeed) :
    QueryImpl (challengeSpec Tweak M Y)
      (StateT (State Tweak M) ProbComp) where
  toFun tm := do
    let st ← get
    set (st.recordTarget prob.numTargets Prod.fst tm)
    return prob.th.eval pk tm.1 tm.2

/-- Challenge and collection oracles over one state and one hidden public seed. -/
def oracles [DecidableEq Tweak] (prob : Problem ι PkSeed Tweak M Y)
    (pk : PkSeed) :
    QueryImpl (unifSpec +
      (challengeSpec Tweak M Y + SourceFinalValidity.collectionSpec prob.thColl))
      (StateT (State Tweak M) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (State Tweak M) ProbComp) +
    (challengeOracle prob pk +
      SourceFinalValidity.collectionOracle (Q := Tweak × M) Prod.fst prob.thColl pk)

/-- The decisional experiment. The selected target must exist and the guess must equal its actual
second-preimage-existence bit. -/
noncomputable def experiment [Fintype M] [DecidableEq Tweak] [DecidableEq M]
    [DecidableEq Y] {prob : Problem ι PkSeed Tweak M Y}
    (adv : Adversary prob) : ProbComp Bool := do
  let pk ← prob.th.seedGen
  let (privateState, gameState) ←
    (simulateQ (oracles prob pk) adv.choose).run .initial
  let (j, b) ← adv.guess privateState pk
  match gameState.challenges[j]? with
  | none => return false
  | some (t, m) =>
      return gameState.valid && decide (SecondPreimageExists prob.th pk t m ↔ b = true)

/-- The `SPprob` baseline of the source proof. It runs exactly the same adversary and uses the
same selected index, but ignores the guessed bit and accepts iff the validity bit is set and that
target has a second preimage. -/
noncomputable def spExperiment [Fintype M] [DecidableEq Tweak] [DecidableEq M]
    [DecidableEq Y] {prob : Problem ι PkSeed Tweak M Y}
    (adv : Adversary prob) : ProbComp Bool := do
  let pk ← prob.th.seedGen
  let (privateState, gameState) ←
    (simulateQ (oracles prob pk) adv.choose).run .initial
  let (j, _) ← adv.guess privateState pk
  match gameState.challenges[j]? with
  | none => return false
  | some (t, m) =>
      return gameState.valid && decide (SecondPreimageExists prob.th pk t m)

/-- The DSPR prediction success probability, `Pr[experiment adv = true]`. It is a separate
definition from the advantage so that a caller cannot omit the baseline subtraction by accident. -/
noncomputable def Success [Fintype M] [DecidableEq Tweak] [DecidableEq M]
    [DecidableEq Y] {prob : Problem ι PkSeed Tweak M Y}
    (adv : Adversary prob) : ℝ≥0∞ :=
  𝒟[experiment adv] {true}

/-- The `SPprob` baseline, `Pr[spExperiment adv = true]`. -/
noncomputable def SPProbability [Fintype M] [DecidableEq Tweak] [DecidableEq M]
    [DecidableEq Y] {prob : Problem ι PkSeed Tweak M Y}
    (adv : Adversary prob) : ℝ≥0∞ :=
  𝒟[spExperiment adv] {true}

/-- The SM-DT-DSPR advantage: the truncated difference `Pr[DSPR] - Pr[SPprob]` in `ℝ≥0∞` of
`Success` and `SPProbability`. It is `0` when the baseline is larger. -/
noncomputable def advantage [Fintype M] [DecidableEq Tweak] [DecidableEq M]
    [DecidableEq Y] {prob : Problem ι PkSeed Tweak M Y}
    (adv : Adversary prob) : ℝ≥0∞ :=
  Success adv - SPProbability adv

/-! ## Oracle behavior canaries -/

variable [DecidableEq Tweak] {prob : Problem ι PkSeed Tweak M Y} {pk : PkSeed}
  {t : Tweak} {m : M} {st : State Tweak M}

/-- Every challenge query is answered and recorded, even when it poisons final validity. -/
theorem challengeOracle_run :
    (challengeOracle prob pk (t, m)).run st =
      pure (prob.th.eval pk t m, st.recordTarget prob.numTargets Prod.fst (t, m)) := by
  simp [challengeOracle_apply]

/-! ## Run-level final-validity correspondence -/

section Reachable

/-- The target summand answers every query and records it, so it maintains the monitor invariant at
the target-recording step. -/
theorem challengeOracle_preservesInv (prob : Problem ι PkSeed Tweak M Y) (pk : PkSeed) :
    QueryImpl.PreservesInv (challengeOracle prob pk)
      (SourceFinalValidity.Invariant prob.numTargets Prod.fst) :=
  fun (t, m) st hst z hz => by
    rw [challengeOracle_run, support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ hst.recordTarget prob.numTargets Prod.fst st (t, m)

/-- Every summand of the target-selection oracle implementation maintains the monitor invariant:
private randomness leaves the state untouched, and the challenge and collection oracles record
through `SourceFinalValidity.State.recordTarget` and
`SourceFinalValidity.State.recordCollection`. -/
theorem oracles_preservesInv (prob : Problem ι PkSeed Tweak M Y) (pk : PkSeed) :
    QueryImpl.PreservesInv (oracles prob pk)
      (SourceFinalValidity.Invariant prob.numTargets Prod.fst) :=
  (SourceFinalValidity.preservesInv_privateRandomness _).add
    ((challengeOracle_preservesInv prob pk).add
      (SourceFinalValidity.preservesInv_collectionOracle _ _ _ _))

/-- The sticky bit decides the final predicate on every reachable state: the run-level form of the
monitor invariant, obtained from the initial state and the two recording steps. Both `experiment`
and `spExperiment` read `gameState.valid`, so this is what makes their shared guard mean
`SourceFinalValidity.Valid`. -/
theorem valid_eq_decide_valid_of_reachable {prob : Problem ι PkSeed Tweak M Y}
    (adv : Adversary prob) (pk : PkSeed) {z : adv.State × State Tweak M}
    (hz : z ∈ support ((simulateQ (oracles prob pk) adv.choose).run .initial)) :
    z.2.valid = decide (SourceFinalValidity.Valid prob.numTargets Prod.fst z.2) :=
  (OracleComp.simulateQ_run_preservesInv (oracles prob pk) _ (oracles_preservesInv prob pk)
    adv.choose .initial (SourceFinalValidity.invariant_initial _ _) z hz).eq_decide _ _ _

end Reachable

end SM_DT_DSPR_SourceFinalValidity

end TweakableHash
