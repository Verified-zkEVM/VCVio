/-
Copyright (c) 2026 Nicolas Consigny, Matthias Meijers, Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny, Matthias Meijers, Quang Dao
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.FinalValidity
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.SMDTPRE
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
public import VCVio.OracleComp.EvalDist.AnswerMeasure

/-!
# Source-final-validity SM-DT-PRE

This file defines single-function, distinct-tweak, multi-target preimage resistance (SM-DT-PRE)
with the final-predicate semantics of its sources. The experiment samples a public seed and
withholds it while the adversary selects target tweaks. For every challenge query `t`, the
challenge oracle draws `x` uniformly from the subspace `M'`, answers with `th.eval pk t (emb x)`,
and records `(t, x)`. The adversary may also evaluate the other members of the collection. Every
query is answered and recorded in a `TweakableHash.SourceFinalValidity.State`, whose validity bit is
cleared by a query over the target cap, a repeated target tweak, or a target tweak also used in a
collection query. After the seed is revealed, the adversary outputs an index `j` and a message
`m : M'`.

The adversary wins `TweakableHash.SM_DT_PRE_SourceFinalValidity.experiment` when the validity bit is
still set, the challenge history has a `j`-th target `(t, x)`, and
`th.eval pk t (emb m) = th.eval pk t (emb x)`. The advantage
`TweakableHash.SM_DT_PRE_SourceFinalValidity.advantage` is the probability of winning.

`TweakableHash.SM_DT_PRE_Experiment` in `SMDTPRE.lean` is the rejection-on-arrival experiment. The
declarations here, in the namespace `TweakableHash.SM_DT_PRE_SourceFinalValidity`, define a
different adaptive game and leave that experiment unchanged.
`TweakableHash.SM_DT_PRE_advantage_toSourceFinalValidity`, in `ToFinalValidity.lean`, converts an
adversary against that experiment into one against this game with the same advantage.

## Main definitions

* `TweakableHash.SM_DT_PRE_SourceFinalValidity.Problem`: the attacked hash, the subspace embedding,
  the collection and the target cap.
  `TweakableHash.SM_DT_PRE_SourceFinalValidity.Problem.standalone` is the problem at the empty
  collection.
* `TweakableHash.SM_DT_PRE_SourceFinalValidity.Adversary`: the phases `choose` and `invert`.
* `TweakableHash.SM_DT_PRE_SourceFinalValidity.challengeOracle`,
  `TweakableHash.SM_DT_PRE_SourceFinalValidity.oracles`: the challenge oracle that draws and answers
  on every query, and the three oracles over one monitor state.
* `TweakableHash.SM_DT_PRE_SourceFinalValidity.experiment`,
  `TweakableHash.SM_DT_PRE_SourceFinalValidity.advantage`: the experiment and the probability that
  it returns `true`.

## Main statements

* `TweakableHash.SM_DT_PRE_SourceFinalValidity.challengeOracle_run`: every challenge query draws,
  answers and records.
* `TweakableHash.SM_DT_PRE_SourceFinalValidity.valid_eq_decide_valid_of_reachable`: on every state
  that target selection can reach, the validity bit is `decide` of the final predicate.

## References

* [HK22] Hülsing and Kudinov, *Recovering the Tight Security Proof of SPHINCS+*,
  [ePrint 2022/346](https://eprint.iacr.org/2022/346), Def. 3 and Def. 7.
* [BDHMS24] Barbosa, Dupressoir, Hülsing, Meijers and Strub, *A Tight Security Proof for SPHINCS+,
  Formally Verified*, [ePrint 2024/910](https://eprint.iacr.org/2024/910), Fig. 7, Fig. 10, and
  Fig. 11.
-/

@[expose] public section

namespace TweakableHash.SM_DT_PRE_SourceFinalValidity

open OracleComp OracleSpec ENNReal

variable {ι PkSeed Tweak M M' Y : Type}

/-- A source-final-validity SM-DT-PRE problem: the attacked tweakable hash, the sampled subspace,
the collection of other members, and the final cap on challenge queries. -/
structure Problem (ι PkSeed Tweak M M' Y : Type) where
  /-- The tweakable hash whose preimage resistance is in question. -/
  th : TweakableHash PkSeed Tweak M Y
  /-- The map into `M` of the subspace sampled by the challenge oracle. -/
  emb : M' → M
  /-- `emb` identifies `M'` with a subset of `M`. -/
  emb_injective : Function.Injective emb
  /-- The rest of the collection, evaluable by the adversary at the game's seed. -/
  thColl : TweakableHashCollection ι PkSeed Tweak Y
  /-- The maximum number of challenge queries allowed by final validity. -/
  numTargets : ℕ

/-- The stand-alone source-final-validity problem at the empty collection. -/
def Problem.standalone (th : TweakableHash PkSeed Tweak M Y) (emb : M' → M)
    (emb_injective : Function.Injective emb) (numTargets : ℕ) :
    Problem Empty PkSeed Tweak M M' Y where
  th := th
  emb := emb
  emb_injective := emb_injective
  thColl := .empty PkSeed Tweak Y
  numTargets := numTargets

/-- A source-final-validity challenge query is a tweak; the response is the sampled message's
image, never an optional rejection. -/
abbrev challengeSpec (Tweak Y : Type) : OracleSpec Tweak := Tweak →ₒ Y

/-- The challenge history, the collection tweaks and the sticky validity bit. -/
abbrev State (Tweak M' : Type) : Type := SourceFinalValidity.State (Tweak × M') Tweak

/-- An adversary for source-final-validity SM-DT-PRE. The seed is unavailable to `choose`; `invert`
receives it after both first-phase oracles have been removed. -/
structure Adversary (prob : Problem ι PkSeed Tweak M M' Y) where
  /-- Private state carried from `choose` to `invert`. -/
  State : Type
  /-- Select tweaks with private randomness and collection access, without the public seed. -/
  choose : OracleComp
    (unifSpec + (challengeSpec Tweak Y + SourceFinalValidity.collectionSpec prob.thColl)) State
  /-- Given the revealed public seed, name a target index and a preimage in `M'`. -/
  invert : State → PkSeed → ProbComp (ℕ × M')

/-- The always-answering target oracle. Every query samples a message and records the target; a
cap, duplicate target tweak, or collection clash poisons final validity without suppressing the
sample or digest. -/
@[simps]
noncomputable def challengeOracle [DecidableEq Tweak] [SampleableType M']
    (prob : Problem ι PkSeed Tweak M M' Y) (pk : PkSeed) :
    QueryImpl (challengeSpec Tweak Y) (StateT (State Tweak M') ProbComp) where
  toFun t := do
    let x ← (($ᵗ M' : ProbComp M') : StateT (State Tweak M') ProbComp M')
    let st ← get
    set (st.recordTarget prob.numTargets Prod.fst (t, x))
    return prob.th.eval pk t (prob.emb x)

/-- The source-final-validity challenge and collection oracles over their shared monitor. -/
noncomputable def oracles [DecidableEq Tweak] [SampleableType M']
    (prob : Problem ι PkSeed Tweak M M' Y) (pk : PkSeed) :
    QueryImpl
      (unifSpec + (challengeSpec Tweak Y + SourceFinalValidity.collectionSpec prob.thColl))
      (StateT (State Tweak M') ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (State Tweak M') ProbComp) +
    (challengeOracle prob pk +
      SourceFinalValidity.collectionOracle (Q := Tweak × M') Prod.fst prob.thColl pk)

/-- The source-final-validity SM-DT-PRE experiment. An inversion wins exactly when final validity
holds and it names a recorded target with an agreeing preimage from `M'`. -/
noncomputable def experiment [DecidableEq Tweak] [DecidableEq Y] [SampleableType M']
    {prob : Problem ι PkSeed Tweak M M' Y} (adv : Adversary prob) : ProbComp Bool := do
  let pk ← prob.th.seedGen
  let (privateState, gameState) ← (simulateQ (oracles prob pk) adv.choose).run .initial
  let (j, m) ← adv.invert privateState pk
  match gameState.challenges[j]? with
  | none => return false
  | some (t, x) =>
      return gameState.valid &&
        decide (prob.th.eval pk t (prob.emb m) = prob.th.eval pk t (prob.emb x))

/-- The source-final-validity SM-DT-PRE advantage: the probability that `experiment adv` returns
`true`. -/
noncomputable def advantage [DecidableEq Tweak] [DecidableEq Y] [SampleableType M']
    {prob : Problem ι PkSeed Tweak M M' Y} (adv : Adversary prob) : ℝ≥0∞ :=
  𝒟[experiment adv] {true}

variable [DecidableEq Tweak] [SampleableType M']
  {prob : Problem ι PkSeed Tweak M M' Y} {pk : PkSeed} {t : Tweak} {st : State Tweak M'}

/-- Every query samples, answers, and records, including a query that poisons final validity. -/
theorem challengeOracle_run :
    (challengeOracle prob pk t).run st =
      (fun x => (prob.th.eval pk t (prob.emb x),
        st.recordTarget prob.numTargets Prod.fst (t, x))) <$> ($ᵗ M') := by
  simp [challengeOracle_apply, Functor.map_map]

/-! ## Run-level final-validity correspondence -/

section Reachable

/-- The target summand draws its preimage, answers with the digest, and records the drawn pair, so
it maintains the monitor invariant at the target-recording step. The drawn message enters the
history but not the invariant's proof. -/
theorem challengeOracle_preservesInv (prob : Problem ι PkSeed Tweak M M' Y) (pk : PkSeed) :
    QueryImpl.PreservesInv (challengeOracle prob pk)
      (SourceFinalValidity.Invariant prob.numTargets Prod.fst) :=
  fun t st hst z hz => by
    rw [challengeOracle_run, support_map] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact hst.recordTarget prob.numTargets Prod.fst st (t, x)

/-- Every summand of the first-phase oracle implementation maintains the monitor invariant:
private randomness leaves the state untouched, and the target and collection oracles record
through `SourceFinalValidity.State.recordTarget` and
`SourceFinalValidity.State.recordCollection`. -/
theorem oracles_preservesInv (prob : Problem ι PkSeed Tweak M M' Y) (pk : PkSeed) :
    QueryImpl.PreservesInv (oracles prob pk)
      (SourceFinalValidity.Invariant prob.numTargets Prod.fst) :=
  (SourceFinalValidity.preservesInv_privateRandomness _).add
    ((challengeOracle_preservesInv prob pk).add
      (SourceFinalValidity.preservesInv_collectionOracle _ _ _ _))

/-- The sticky bit decides the final predicate on every reachable state: the run-level form of the
monitor invariant, obtained from the initial state and the two recording steps. This is what lets a
winning condition read `gameState.valid` and mean `SourceFinalValidity.Valid`. -/
theorem valid_eq_decide_valid_of_reachable {prob : Problem ι PkSeed Tweak M M' Y}
    (adv : Adversary prob) (pk : PkSeed) {z : adv.State × State Tweak M'}
    (hz : z ∈ support ((simulateQ (oracles prob pk) adv.choose).run .initial)) :
    z.2.valid = decide (SourceFinalValidity.Valid prob.numTargets Prod.fst z.2) :=
  (OracleComp.simulateQ_run_preservesInv (oracles prob pk) _ (oracles_preservesInv prob pk)
    adv.choose .initial (SourceFinalValidity.invariant_initial _ _) z hz).eq_decide _ _ _

end Reachable

end TweakableHash.SM_DT_PRE_SourceFinalValidity
