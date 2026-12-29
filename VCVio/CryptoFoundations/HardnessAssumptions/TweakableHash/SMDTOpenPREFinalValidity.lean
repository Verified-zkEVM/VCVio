/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.FinalValidity
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

/-!
# Source-final-validity SM-DT-OpenPRE

This file defines single-function, distinct-tweak, multi-target open preimage resistance
(SM-DT-OpenPRE): preimage resistance in which the adversary may ask to see, or *open*, the hidden
inputs of some targets. The game follows the final-validity semantics of its source.

1. The experiment samples a public seed and withholds it. In the phase `pick`, the adversary
   commits to a list of target tweaks, with its own randomness and the collection oracle, which
   answers at the hidden seed and records each tweak.
2. The challenger keeps only the first `numTargets` tweaks, samples one input `x ← inputGen` for
   each and records the targets `(t, x)`.
3. In the phase `find`, the adversary receives the seed and the target images
   `th.eval pk t x`. It has its own randomness and an opening oracle that returns the input of a
   requested target index and records the index. It outputs an index `j` and a message `m`.

The adversary wins `TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.experiment` when the validity
bit of the monitor is still set, the `j`-th target `(t, x)` exists, `j` was never opened, and
`th.eval pk t m = th.eval pk t x`. The advantage
`TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.advantage` is the probability of winning. The
monitor `TweakableHash.SourceFinalValidity.State` checks that target tweaks are distinct and
disjoint from the collection tweaks. Keeping the bounded prefix is the source semantics: a longer
committed list is truncated, not rejected, and it does not clear the validity bit.

The declarations are in the namespace `TweakableHash.SM_DT_OpenPRE_SourceFinalValidity`, which
keeps this game with a final predicate apart from the games that reject invalid queries when they
arrive.

The types of the phases enforce the information boundary. `pick` has no seed, no images and no
opening oracle; `find` receives the seed and the images and has only private randomness and the
opening oracle.

## Main definitions

* `TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.Problem`: the attacked hash, the input
  distribution, the collection and the number of targets.
* `TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.Problem.HasUniformInputs`: the input
  distribution is uniform on `M`.
* `TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.Adversary`: the phases `pick` and `find`.
* `TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.pickOracles`: private randomness and the
  collection oracle for `pick`.
* `TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.initializeTargets`: sample and record a target
  for each tweak of a list.
* `TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.openOracle`,
  `TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.findOracles`: the opening oracle, and the oracles
  of `find`.
* `TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.experiment`,
  `TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.advantage`: the experiment and the probability
  that it returns `true`.

## Main statements

* `TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.valid_eq_decide_valid_of_reachable`: on every
  state that `pick` and target sampling can reach, the validity bit is `decide` of the final
  predicate.
* `TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.openOracle_run`: opening records every requested
  index, including an out-of-range one.

## References

* [BDHMS24] Barbosa, Dupressoir, Hülsing, Meijers and Strub, *A Tight Security Proof for SPHINCS+,
  Formally Verified*, [ePrint 2024/910](https://eprint.iacr.org/2024/910), and the executable game
  in `TweakableHashFunctions.SMDTOpenPRE` and `Collection.SMDTOpenPREC` of the accompanying
  EasyCrypt development.
-/

@[expose] public section

namespace TweakableHash

open OracleComp OracleSpec ENNReal

variable {ι PkSeed Tweak M Y : Type}

namespace SM_DT_OpenPRE_SourceFinalValidity

/-! ## The game -/

/-- The opening oracle takes a target index and returns its sampled input. -/
abbrev openSpec (M : Type) : OracleSpec ℕ := ℕ →ₒ M

/-- An SM-DT-OpenPRE problem: attacked hash, shared collection, and target cap. -/
structure Problem (ι PkSeed Tweak M Y : Type) where
  /-- The tweakable hash whose open-preimage resistance is in question. -/
  th : TweakableHash PkSeed Tweak M Y
  /-- Distribution used to sample the hidden input of each retained target. Keeping this explicit,
  rather than fixing uniform sampling, matches the source game's abstract proper distribution and
  permits reductions to instantiate the exact distribution they embed. -/
  inputGen : ProbComp M
  /-- The rest of the collection, available while the adversary commits to target tweaks. -/
  thColl : TweakableHashCollection ι PkSeed Tweak Y
  /-- The number of committed tweaks retained as targets. -/
  numTargets : ℕ

/-- The property on `inputGen` that the quantitative reduction of the source to DSPR and TCR
requires: every input is sampled uniformly with full support. Keeping it separate from the game
permits a more general OpenPRE definition while making the reduction's additional hypothesis
explicit. -/
def Problem.HasUniformInputs [SampleableType M]
    (prob : Problem ι PkSeed Tweak M Y) : Prop :=
  prob.inputGen = $ᵗ M

/-- The stand-alone OpenPRE problem, whose collection oracle is unqueryable. -/
def Problem.standalone (th : TweakableHash PkSeed Tweak M Y)
    (inputGen : ProbComp M) (numTargets : ℕ) :
    Problem Empty PkSeed Tweak M Y where
  th := th
  inputGen := inputGen
  thColl := .empty PkSeed Tweak Y
  numTargets := numTargets

/-- Target inputs, collection tweaks, and sticky final-validity bit. -/
abbrev State (Tweak M : Type) : Type := SourceFinalValidity.State (Tweak × M) Tweak

/-- An SM-DT-OpenPRE adversary, split at the seed-revelation boundary. -/
structure Adversary (prob : Problem ι PkSeed Tweak M Y) where
  /-- Private state carried from target commitment to inversion. -/
  State : Type
  /-- Commit to target tweaks, with private randomness and collection access at the hidden seed. -/
  pick : OracleComp
    (unifSpec + SourceFinalValidity.collectionSpec prob.thColl) (State × List Tweak)
  /-- After the seed and target images are revealed, open targets adaptively and return a proposed
  unopened target index and preimage. -/
  find : State → PkSeed → List Y →
    OracleComp (unifSpec + openSpec M) (ℕ × M)

/-- Private randomness and collection access for the commitment phase. -/
def pickOracles [DecidableEq Tweak]
    (prob : Problem ι PkSeed Tweak M Y) (pk : PkSeed) :
    QueryImpl (unifSpec + SourceFinalValidity.collectionSpec prob.thColl)
      (StateT (State Tweak M) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (State Tweak M) ProbComp) +
    SourceFinalValidity.collectionOracle (Q := Tweak × M) Prod.fst prob.thColl pk

/-- Sample and record targets for precisely the supplied list. The experiment calls this on the
bounded prefix of the committed tweak list. -/
def initializeTargets [DecidableEq Tweak]
    (prob : Problem ι PkSeed Tweak M Y) (pk : PkSeed) :
    List Tweak → StateT (State Tweak M) ProbComp (List Y)
  | [] => pure []
  | t :: ts => do
      let x ← (prob.inputGen : StateT (State Tweak M) ProbComp M)
      let st ← get
      set (st.recordTarget prob.numTargets Prod.fst (t, x))
      let ys ← initializeTargets prob pk ts
      return prob.th.eval pk t x :: ys

/-- The opening oracle records every requested index. An out-of-range request returns the type's
fixed witness, as does EasyCrypt's `nth witness`; it cannot itself win because the final selected
index must refer to a recorded target. -/
@[simps]
def openOracle [Inhabited M] (targets : List (Tweak × M)) :
    QueryImpl (openSpec M) (StateT (List ℕ) ProbComp) where
  toFun j := do
    let opened ← get
    set (opened ++ [j])
    return (targets[j]?.map Prod.snd).getD default

/-- Private randomness and adaptive target opening for the inversion phase. -/
def findOracles [Inhabited M] (targets : List (Tweak × M)) :
    QueryImpl (unifSpec + openSpec M) (StateT (List ℕ) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (List ℕ) ProbComp) +
    openOracle targets

/-- The exact final-validity SM-DT-OpenPRE experiment. The committed tweak list is truncated before
target sampling. The selected index must exist, must never have been opened, and must name a valid
preimage of the corresponding recorded image. -/
noncomputable def experiment [DecidableEq Tweak] [DecidableEq Y] [Inhabited M]
    {prob : Problem ι PkSeed Tweak M Y}
    (adv : Adversary prob) : ProbComp Bool := do
  let pk ← prob.th.seedGen
  let ((privateState, tweaks), afterPick) ←
    (simulateQ (pickOracles prob pk) adv.pick).run .initial
  let (ys, gameState) ←
    (initializeTargets prob pk (tweaks.take prob.numTargets)).run afterPick
  let ((j, m), opened) ←
    (simulateQ (findOracles gameState.challenges)
      (adv.find privateState pk ys)).run []
  match gameState.challenges[j]? with
  | none => return false
  | some (t, x) =>
      return gameState.valid && decide (j ∉ opened) &&
        decide (prob.th.eval pk t m = prob.th.eval pk t x)

/-- The SM-DT-OpenPRE advantage: the probability that `experiment adv` returns `true`, that is,
that the adversary inverts a target it did not open. -/
noncomputable def advantage [DecidableEq Tweak] [DecidableEq Y] [Inhabited M]
    {prob : Problem ι PkSeed Tweak M Y}
    (adv : Adversary prob) : ℝ≥0∞ :=
  𝒟[experiment adv] {true}

/-! ## Run-level final-validity correspondence -/

section Reachable

variable [DecidableEq Tweak]

/-- Both summands of the commitment-phase oracle implementation maintain the monitor invariant:
private randomness leaves the state untouched, and the collection oracle records through
`SourceFinalValidity.State.recordCollection`. -/
theorem pickOracles_preservesInv (prob : Problem ι PkSeed Tweak M Y) (pk : PkSeed) :
    QueryImpl.PreservesInv (pickOracles prob pk)
      (SourceFinalValidity.Invariant prob.numTargets Prod.fst) :=
  (SourceFinalValidity.preservesInv_privateRandomness _).add
    (SourceFinalValidity.preservesInv_collectionOracle _ _ _ _)

/-- Target sampling maintains the monitor invariant: every retained tweak is recorded through
`SourceFinalValidity.State.recordTarget`, so a duplicate or collection-clashing tweak in the
committed list poisons the monitor exactly as an adversarial target query would. -/
theorem initializeTargets_preservesInv (prob : Problem ι PkSeed Tweak M Y) (pk : PkSeed)
    (ts : List Tweak) :
    StateT.PreservesInv (initializeTargets prob pk ts)
      (SourceFinalValidity.Invariant prob.numTargets Prod.fst) := by
  induction ts with
  | nil => exact StateT.preservesInv_pure _ _
  | cons t ts ih =>
      refine StateT.preservesInv_bind _ _ _ (StateT.preservesInv_monadLift _ _) fun x => ?_
      refine StateT.preservesInv_get_bind _ fun st hst => ?_
      refine StateT.preservesInv_bind _ _ _
        (StateT.preservesInv_set_of _ (hst.recordTarget prob.numTargets Prod.fst st (t, x)))
        fun _ => StateT.preservesInv_bind _ _ _ ih fun _ => StateT.preservesInv_pure _ _

/-- The sticky bit decides the final predicate on every state reachable through both monitor
phases: the commitment phase's collection queries followed by target sampling on the retained
prefix. The inversion phase carries its own opening state and never reaches the monitor, so this is
exactly the state whose `valid` field `experiment` reads. -/
theorem valid_eq_decide_valid_of_reachable {prob : Problem ι PkSeed Tweak M Y}
    (adv : Adversary prob) (pk : PkSeed)
    {w : (adv.State × List Tweak) × State Tweak M}
    (hw : w ∈ support ((simulateQ (pickOracles prob pk) adv.pick).run .initial))
    {z : List Y × State Tweak M}
    (hz : z ∈ support ((initializeTargets prob pk (w.1.2.take prob.numTargets)).run w.2)) :
    z.2.valid = decide (SourceFinalValidity.Valid prob.numTargets Prod.fst z.2) :=
  (initializeTargets_preservesInv prob pk _ w.2
    (OracleComp.simulateQ_run_preservesInv (pickOracles prob pk) _
      (pickOracles_preservesInv prob pk) adv.pick .initial
      (SourceFinalValidity.invariant_initial _ _) w hw) z hz).eq_decide _ _ _

end Reachable

/-! ## Oracle behavior pins -/

variable [Inhabited M] {targets : List (Tweak × M)} {j : ℕ} {opened : List ℕ}

/-- Opening always records the requested index, including an out-of-range one. -/
theorem openOracle_run :
    (openOracle targets j).run opened =
      pure ((targets[j]?.map Prod.snd).getD default, opened ++ [j]) := by
  simp [openOracle_apply]

end SM_DT_OpenPRE_SourceFinalValidity

end TweakableHash
