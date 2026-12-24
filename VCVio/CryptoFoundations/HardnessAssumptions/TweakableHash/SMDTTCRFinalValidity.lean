/-
Copyright (c) 2026 Nicolas Consigny, Matthias Meijers, Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny, Matthias Meijers, Quang Dao
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.FinalValidity
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.SMDTTCR
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
public import VCVio.OracleComp.EvalDist.AnswerMeasure

/-!
# Source-final-validity SM-DT-TCR

This file defines single-function, distinct-tweak, multi-target target-collision resistance
(SM-DT-TCR) with the final-predicate semantics of the EasyCrypt development of BDHMS24. The
experiment samples a public seed and withholds it while the adversary selects targets: the
adversary sends `(tweak, message)` pairs to the challenge oracle, which answers every query with its
hash, and it may evaluate the other members of the collection. Every challenge and collection
query is answered and recorded in a `TweakableHash.SourceFinalValidity.State`, whose validity bit is
cleared by a query over the target cap, a repeated target tweak, or a target tweak also used in a
collection query. After the seed is revealed, the adversary outputs an index `j` and a message `m`.

The adversary wins `TweakableHash.SM_DT_TCR_SourceFinalValidity.experiment` when the validity bit is
still set, the challenge history has a `j`-th target `(t, mⱼ)`, `m ≠ mⱼ`, and
`th.eval pk t m = th.eval pk t mⱼ`. The advantage
`TweakableHash.SM_DT_TCR_SourceFinalValidity.advantage` is the probability of winning.

`TweakableHash.SM_DT_TCR_Experiment` in `SMDTTCR.lean` is the rejection-on-arrival experiment. The
declarations here, in the namespace `TweakableHash.SM_DT_TCR_SourceFinalValidity`, define a
different adaptive game and leave that experiment's answer types and winning condition unchanged.
`TweakableHash.SM_DT_TCR_advantage_toSourceFinalValidity`, in `ToFinalValidity.lean`, converts an
adversary against that experiment into one against this game with the same advantage.

## Main definitions

* `TweakableHash.SM_DT_TCR_SourceFinalValidity.Problem`: the attacked hash, the collection and the
  target cap. `TweakableHash.SM_DT_TCR_SourceFinalValidity.Problem.standalone` is the problem at
  the empty collection.
* `TweakableHash.SM_DT_TCR_SourceFinalValidity.Adversary`: the phases `choose` and `forge`.
* `TweakableHash.SM_DT_TCR_SourceFinalValidity.challengeOracle`,
  `TweakableHash.SM_DT_TCR_SourceFinalValidity.oracles`: the challenge oracle that answers every
  query, and the three oracles over one monitor state.
* `TweakableHash.SM_DT_TCR_SourceFinalValidity.experiment`,
  `TweakableHash.SM_DT_TCR_SourceFinalValidity.advantage`: the experiment and the probability that
  it returns `true`.

## Main statements

* `TweakableHash.SM_DT_TCR_SourceFinalValidity.challengeOracle_run`: every challenge query is
  answered and recorded.
* `TweakableHash.SM_DT_TCR_SourceFinalValidity.valid_eq_decide_valid_of_reachable`: on every state
  that target selection can reach, the validity bit is `decide` of the final predicate.

## References

* [HK22] Hülsing and Kudinov, *Recovering the Tight Security Proof of SPHINCS+*,
  [ePrint 2022/346](https://eprint.iacr.org/2022/346), Def. 2 and Def. 7.
* [BDHMS24] Barbosa, Dupressoir, Hülsing, Meijers and Strub, *A Tight Security Proof for SPHINCS+,
  Formally Verified*, [ePrint 2024/910](https://eprint.iacr.org/2024/910), Fig. 5 and Fig. 6.
-/

@[expose] public section

namespace TweakableHash.SM_DT_TCR_SourceFinalValidity

open OracleComp OracleSpec ENNReal

variable {ι PkSeed Tweak M Y : Type}

/-- A source-final-validity SM-DT-TCR problem: the attacked tweakable hash, the collection of other
members available to the adversary, and the final cap on challenge queries. -/
structure Problem (ι PkSeed Tweak M Y : Type) where
  /-- The tweakable hash whose target-collision resistance is in question. -/
  th : TweakableHash PkSeed Tweak M Y
  /-- The rest of the collection, evaluable by the adversary at the game's seed. -/
  thColl : TweakableHashCollection ι PkSeed Tweak Y
  /-- The maximum number of challenge queries allowed by final validity. -/
  numTargets : ℕ

/-- The stand-alone source-final-validity problem at the empty collection. -/
def Problem.standalone (th : TweakableHash PkSeed Tweak M Y) (numTargets : ℕ) :
    Problem Empty PkSeed Tweak M Y where
  th := th
  thColl := .empty PkSeed Tweak Y
  numTargets := numTargets

/-- Every `(tweak, message)` challenge query returns its image. -/
abbrev challengeSpec (Tweak M Y : Type) : OracleSpec (Tweak × M) :=
  (Tweak × M) →ₒ Y

/-- The challenge history, the collection tweaks and the sticky validity bit. -/
abbrev State (Tweak M : Type) : Type := SourceFinalValidity.State (Tweak × M) Tweak

/-- An adversary for source-final-validity SM-DT-TCR. The seed is unavailable to `choose`; `forge`
receives it after both first-phase oracles have been removed. -/
structure Adversary (prob : Problem ι PkSeed Tweak M Y) where
  /-- Private state carried from `choose` to `forge`. -/
  State : Type
  /-- Select targets with private randomness and collection access, without the public seed. -/
  choose : OracleComp
    (unifSpec + (challengeSpec Tweak M Y + SourceFinalValidity.collectionSpec prob.thColl)) State
  /-- Given the revealed public seed, name a target index and a colliding message. -/
  forge : State → PkSeed → ProbComp (ℕ × M)

/-- The always-answering target oracle. Every query is appended in issue order; a cap, duplicate
target tweak, or collection clash poisons final validity without changing the returned digest. -/
@[simps]
def challengeOracle [DecidableEq Tweak] (prob : Problem ι PkSeed Tweak M Y) (pk : PkSeed) :
    QueryImpl (challengeSpec Tweak M Y) (StateT (State Tweak M) ProbComp) where
  toFun tm := do
    let st ← get
    set (st.recordTarget prob.numTargets Prod.fst tm)
    return prob.th.eval pk tm.1 tm.2

/-- The source-final-validity challenge and collection oracles over their shared monitor. -/
def oracles [DecidableEq Tweak] (prob : Problem ι PkSeed Tweak M Y) (pk : PkSeed) :
    QueryImpl
      (unifSpec + (challengeSpec Tweak M Y + SourceFinalValidity.collectionSpec prob.thColl))
      (StateT (State Tweak M) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (State Tweak M) ProbComp) +
    (challengeOracle prob pk +
      SourceFinalValidity.collectionOracle (Q := Tweak × M) Prod.fst prob.thColl pk)

/-- The source-final-validity SM-DT-TCR experiment. An adversary wins exactly when final validity
holds and it names a recorded target with a distinct colliding message. -/
noncomputable def experiment [DecidableEq Tweak] [DecidableEq M] [DecidableEq Y]
    {prob : Problem ι PkSeed Tweak M Y} (adv : Adversary prob) : ProbComp Bool := do
  let pk ← prob.th.seedGen
  let (privateState, gameState) ← (simulateQ (oracles prob pk) adv.choose).run .initial
  let (j, m) ← adv.forge privateState pk
  match gameState.challenges[j]? with
  | none => return false
  | some (t, mj) =>
      return gameState.valid && decide (m ≠ mj ∧ prob.th.eval pk t m = prob.th.eval pk t mj)

/-- The source-final-validity SM-DT-TCR advantage: the probability that `experiment adv` returns
`true`. -/
noncomputable def advantage [DecidableEq Tweak] [DecidableEq M] [DecidableEq Y]
    {prob : Problem ι PkSeed Tweak M Y} (adv : Adversary prob) : ℝ≥0∞ :=
  𝒟[experiment adv] {true}

variable [DecidableEq Tweak] {prob : Problem ι PkSeed Tweak M Y} {pk : PkSeed}
  {t : Tweak} {m : M} {st : State Tweak M}

/-- Every target query is answered and recorded, including a query that poisons final validity. -/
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

/-- Every summand of the first-phase oracle implementation maintains the monitor invariant: private
randomness leaves the state untouched, and the target and collection oracles record through
`SourceFinalValidity.State.recordTarget` and `SourceFinalValidity.State.recordCollection`. -/
theorem oracles_preservesInv (prob : Problem ι PkSeed Tweak M Y) (pk : PkSeed) :
    QueryImpl.PreservesInv (oracles prob pk)
      (SourceFinalValidity.Invariant prob.numTargets Prod.fst) :=
  (SourceFinalValidity.preservesInv_privateRandomness _).add
    ((challengeOracle_preservesInv prob pk).add
      (SourceFinalValidity.preservesInv_collectionOracle _ _ _ _))

/-- The sticky bit decides the final predicate on every reachable state: the run-level form of the
monitor invariant, obtained from the initial state and the two recording steps. This is what lets a
winning condition read `gameState.valid` and mean `SourceFinalValidity.Valid`. -/
theorem valid_eq_decide_valid_of_reachable {prob : Problem ι PkSeed Tweak M Y}
    (adv : Adversary prob) (pk : PkSeed) {z : adv.State × State Tweak M}
    (hz : z ∈ support ((simulateQ (oracles prob pk) adv.choose).run .initial)) :
    z.2.valid = decide (SourceFinalValidity.Valid prob.numTargets Prod.fst z.2) :=
  (OracleComp.simulateQ_run_preservesInv (oracles prob pk) _ (oracles_preservesInv prob pk)
    adv.choose .initial (SourceFinalValidity.invariant_initial _ _) z hz).eq_decide _ _ _

end Reachable

end TweakableHash.SM_DT_TCR_SourceFinalValidity
