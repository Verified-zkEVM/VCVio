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
public import ToMathlib.MeasureTheory.Measure.Bool

/-!
# Source-final-validity SM-DT-UD

This file defines single-function, distinct-tweak, multi-target undetectability (SM-DT-UD) with the
final-validity semantics of its source games. SM-DT-UD asks an adversary to distinguish sampled
images of one tweakable hash from samples of an explicit output distribution. The experiment
samples a public seed and withholds it while the adversary, in the phase `pick`, selects target
tweaks through the challenge oracle and evaluates the shared hash collection. The experiment
reveals the seed only after it has removed those oracles, and the adversary, in the phase
`distinguish`, outputs a bit.

In the real world, a challenge at `t` samples `x ← inputGen` from the subspace `M'` and returns
`th.eval pk t (emb x)`. In the ideal world it returns `y ← outputGen`. Both worlds answer and record
every query in a `TweakableHash.SourceFinalValidity.State`. Its sticky validity bit checks the
target cap, distinct target tweaks, and the disjointness of target and collection tweaks, and only
the final conjunction of the experiment reads it; repeated collection-only tweaks remain valid.
The experiment `TweakableHash.SM_DT_UD_SourceFinalValidity.experiment world adv` outputs the
adversary's bit conjoined with the validity bit. The advantage
`TweakableHash.SM_DT_UD_SourceFinalValidity.advantage` is the distinguishing advantage
`|Pr[real = true] - Pr[ideal = true]|` of the two worlds, computed as
`MeasureTheory.Measure.boolDist`. Every declaration is in the namespace
`TweakableHash.SM_DT_UD_SourceFinalValidity`, which marks the presentation in its name.

The distributional predicates `Problem.HasUniformInputs` and `Problem.HasUniformOutputs` do not
identify this presentation with the rejection-on-arrival game `TweakableHash.SM_DT_UD_Experiment`,
in which an invalid challenge query gets no answer. The game conversion
`TweakableHash.SM_DT_UD_advantage_toSourceFinalValidity`, in `ToFinalValidity.lean`, relates the
two: it sends an adversary against the rejection-on-arrival game to one against this game with the
same advantage.

## Main definitions

* `TweakableHash.SM_DT_UD_SourceFinalValidity.World`: the real and the ideal world.
* `TweakableHash.SM_DT_UD_SourceFinalValidity.Problem`: the attacked hash, the subspace embedding,
  the input and output distributions, the collection and the target cap.
* `TweakableHash.SM_DT_UD_SourceFinalValidity.Problem.HasUniformInputs`,
  `TweakableHash.SM_DT_UD_SourceFinalValidity.Problem.HasUniformOutputs`: the input distribution is
  uniform on `M'`, and the output distribution is uniform on `Y`.
* `TweakableHash.SM_DT_UD_SourceFinalValidity.Adversary`: the phases `pick` and `distinguish`.
* `TweakableHash.SM_DT_UD_SourceFinalValidity.response`: one challenge response in a given world.
* `TweakableHash.SM_DT_UD_SourceFinalValidity.challengeOracle`,
  `TweakableHash.SM_DT_UD_SourceFinalValidity.oracles`: the challenge oracle that answers every
  query, and the three oracles over one monitor state.
* `TweakableHash.SM_DT_UD_SourceFinalValidity.experiment`: the experiment in one world.
* `TweakableHash.SM_DT_UD_SourceFinalValidity.RealSuccess`,
  `TweakableHash.SM_DT_UD_SourceFinalValidity.IdealSuccess`,
  `TweakableHash.SM_DT_UD_SourceFinalValidity.advantage`: the probabilities that the experiment
  returns `true` in each world, and the distance between them.

## Main statements

* `TweakableHash.SM_DT_UD_SourceFinalValidity.challengeOracle_run`: every challenge query is
  answered and recorded.
* `TweakableHash.SM_DT_UD_SourceFinalValidity.valid_eq_decide_valid_of_reachable`: on every state
  that `pick` can reach, the validity bit is `decide` of the final predicate.

## Implementation notes

The subspace of the hidden input is a type `M'` of its own together with an injective
`emb : M' → M`, as in `TweakableHash.SM_DT_PRE_Problem`. A subspace of `M` cut out by a predicate is
the case `M' := Subtype p`, `emb := Subtype.val` (`Subtype.val_injective`); the unrestricted notion
is exactly the case `M' := M`, `emb := id` (`Function.injective_id`). The parameter therefore
loses no generality. It lets bounds be stated in `|M'|` rather than `|M|`.
`Problem.HasUniformInputs` and `Problem.HasUniformOutputs` pick out the instance in which the hidden
input is uniform on the subspace and the ideal response is uniform on the output space. A
reduction meets a strict subspace when the challenge must have the distribution of the value that
the reduction substitutes it for, such as a digest in a hash chain.

## References

* [BDGHMS23] Barbosa, Dupressoir, Grégoire, Hülsing, Meijers and Strub, *Machine-Checked Security
  for XMSS as in RFC 8391 and SPHINCS+*, [ePrint 2023/408](https://eprint.iacr.org/2023/408),
  Figs. 5, 6 and 9, and `TweakableHashFunctions.Collection.SMDTUDC` in the accompanying EasyCrypt
  development.
* [HK22] Hülsing and Kudinov, *Recovering the Tight Security Proof of SPHINCS+*,
  [ePrint 2022/346](https://eprint.iacr.org/2022/346), Def. 4 and Def. 7.
* [DKKW25] Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum
  Ethereum*, [ePrint 2025/055](https://eprint.iacr.org/2025/055), §3.1 Def. 5 for the
  subspace-indexed uniform distributions. Its invalid-query behavior is rejection-on-arrival rather
  than final validity.
-/

@[expose] public section

namespace TweakableHash

open OracleComp OracleSpec ENNReal

variable {ι PkSeed Tweak M M' Y : Type}

namespace SM_DT_UD_SourceFinalValidity

/-! ## The game -/

/-- Which response distribution the challenge oracle uses. -/
inductive World
  /-- Sample a hidden input and evaluate the attacked tweakable hash. -/
  | real
  /-- Sample directly from the problem's output distribution. -/
  | ideal
deriving DecidableEq, Repr

/-- The challenge oracle takes a target tweak and returns a digest in both worlds. -/
abbrev challengeSpec (Tweak Y : Type) : OracleSpec Tweak := Tweak →ₒ Y

/-- An SM-DT-UD problem: attacked hash, the subspace its hidden inputs are drawn from, explicit
real and ideal sampling distributions, shared collection, and target cap. -/
structure Problem (ι PkSeed Tweak M M' Y : Type) where
  /-- The tweakable hash whose sampled images should be indistinguishable from `outputGen`. -/
  th : TweakableHash PkSeed Tweak M Y
  /-- The map into `M` of the subspace the real challenge world samples from. -/
  emb : M' → M
  /-- `emb` identifies `M'` with a subset of `M`. This is what makes the oracle's uniform draw on
  `M'` a uniform draw on a subset of cardinality `|M'|`: without injectivity the pushforward need
  not be uniform on its image, and the image need not have cardinality `|M'|`. No definition or
  proof in this module uses the field; it is a side condition carried for the reductions that state
  bounds in `|M'|`, as in `TweakableHash.SM_DT_PRE_Problem`. -/
  emb_injective : Function.Injective emb
  /-- Distribution of hidden inputs in the real challenge world, on the subspace `M'`. -/
  inputGen : ProbComp M'
  /-- Distribution of direct challenge outputs in the ideal world. -/
  outputGen : ProbComp Y
  /-- The rest of the collection, available during target selection at the same hidden seed. -/
  thColl : TweakableHashCollection ι PkSeed Tweak Y
  /-- The maximum number of challenge queries allowed by final validity. -/
  numTargets : ℕ

/-- One distributional hypothesis of a quantitative bound in `|M'|`: the hidden input is uniform
on the subspace, with full support. Keeping it separate from the game permits a more general
definition while making the reduction's additional hypothesis explicit.

Uniformity is asked of the subspace rather than of `M`, which is what lets a bound of the form
`q / |M'|` refer to a strict `M' ⊊ M`. Such a bound also requires the appropriate ideal-output
distribution, oracle model, and query budget. Compare
`TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.Problem.HasUniformInputs`, whose game samples from
the full message space and whose uniformity hypothesis is therefore the one on `M`. -/
def Problem.HasUniformInputs [SampleableType M']
    (prob : Problem ι PkSeed Tweak M M' Y) : Prop :=
  prob.inputGen = $ᵗ M'

/-- The ideal challenge distribution is uniform on the output space. Together with
`Problem.HasUniformInputs`, this selects the challenge distributions used by the standard
subspace-indexed SM-DT-UD experiment while leaving the abstract game available for other hybrids. -/
def Problem.HasUniformOutputs [SampleableType Y]
    (prob : Problem ι PkSeed Tweak M M' Y) : Prop :=
  prob.outputGen = $ᵗ Y

/-- The stand-alone SM-DT-UD problem, whose collection oracle is unqueryable. -/
def Problem.standalone (th : TweakableHash PkSeed Tweak M Y) (emb : M' → M)
    (emb_injective : Function.Injective emb)
    (inputGen : ProbComp M') (outputGen : ProbComp Y) (numTargets : ℕ) :
    Problem Empty PkSeed Tweak M M' Y where
  th := th
  emb := emb
  emb_injective := emb_injective
  inputGen := inputGen
  outputGen := outputGen
  thColl := .empty PkSeed Tweak Y
  numTargets := numTargets

/-- Target tweaks, collection tweaks, and the sticky final-validity bit. -/
abbrev State (Tweak : Type) : Type := SourceFinalValidity.State Tweak Tweak

/-- An SM-DT-UD adversary split exactly at the public-seed reveal. -/
structure Adversary (prob : Problem ι PkSeed Tweak M M' Y) where
  /-- Private state passed from target selection to the distinguishing phase. -/
  State : Type
  /-- Select target tweaks with private randomness and collection access, but without the seed. -/
  pick : OracleComp
    (unifSpec +
      (challengeSpec Tweak Y + SourceFinalValidity.collectionSpec prob.thColl)) State
  /-- After the seed is revealed and both oracles are removed, return the distinguishing bit. -/
  distinguish : State → PkSeed → ProbComp Bool

/-- One challenge response. Only this distribution differs between the real and ideal worlds. -/
def response (world : World)
    (prob : Problem ι PkSeed Tweak M M' Y) (pk : PkSeed) (t : Tweak) : ProbComp Y :=
  match world with
  | .real => do
      let x ← prob.inputGen
      return prob.th.eval pk t (prob.emb x)
  | .ideal => prob.outputGen

/-- The always-answering challenge oracle. Every query is appended to the target history; a cap,
duplicate-target, or collection clash poisons final validity without changing the response. -/
@[simps]
def challengeOracle [DecidableEq Tweak] (world : World)
    (prob : Problem ι PkSeed Tweak M M' Y) (pk : PkSeed) :
    QueryImpl (challengeSpec Tweak Y)
      (StateT (State Tweak) ProbComp) where
  toFun t := do
    let y ← (response world prob pk t :
      StateT (State Tweak) ProbComp Y)
    let st ← get
    set (st.recordTarget prob.numTargets id t)
    return y

/-- Challenge and collection access over one final-validity state and one hidden seed. -/
def oracles [DecidableEq Tweak] (world : World)
    (prob : Problem ι PkSeed Tweak M M' Y) (pk : PkSeed) :
    QueryImpl
      (unifSpec +
        (challengeSpec Tweak Y + SourceFinalValidity.collectionSpec prob.thColl))
      (StateT (State Tweak) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (State Tweak) ProbComp) +
    (challengeOracle world prob pk +
      SourceFinalValidity.collectionOracle (Q := Tweak) id prob.thColl pk)

/-- The source-final-validity SM-DT-UD experiment. The seed is hidden during `pick`, revealed to
`distinguish`, and success is the adversary's bit conjoined with the final validity monitor. -/
noncomputable def experiment [DecidableEq Tweak]
    (world : World) {prob : Problem ι PkSeed Tweak M M' Y}
    (adv : Adversary prob) : ProbComp Bool := do
  let pk ← prob.th.seedGen
  let (privateState, gameState) ←
    (simulateQ (oracles world prob pk) adv.pick).run .initial
  let b ← adv.distinguish privateState pk
  return gameState.valid && b

/-- The probability that the experiment returns `true` when challenges are sampled hash
images. -/
noncomputable def RealSuccess [DecidableEq Tweak]
    {prob : Problem ι PkSeed Tweak M M' Y} (adv : Adversary prob) : ℝ≥0∞ :=
  𝒟[experiment .real adv] {true}

/-- The probability that the experiment returns `true` when challenges are sampled directly from
`outputGen`. -/
noncomputable def IdealSuccess [DecidableEq Tweak]
    {prob : Problem ι PkSeed Tweak M M' Y} (adv : Adversary prob) : ℝ≥0∞ :=
  𝒟[experiment .ideal adv] {true}

/-- The source-final-validity SM-DT-UD advantage: the distinguishing advantage
`|Pr[real = true] - Pr[ideal = true]|`, computed as `MeasureTheory.Measure.boolDist` of the output
distributions of `experiment .real adv` and `experiment .ideal adv`. -/
noncomputable def advantage [DecidableEq Tweak]
    {prob : Problem ι PkSeed Tweak M M' Y} (adv : Adversary prob) : ℝ≥0∞ :=
  𝒟[experiment .real adv].boolDist 𝒟[experiment .ideal adv]

/-! ## Oracle behavior pins -/

variable [DecidableEq Tweak] {world : World}
  {prob : Problem ι PkSeed Tweak M M' Y} {pk : PkSeed} {t : Tweak}
  {st : State Tweak}

/-- Every challenge is answered and recorded, including challenges that poison final validity. -/
theorem challengeOracle_run :
    (challengeOracle world prob pk t).run st =
      (fun y => (y, st.recordTarget prob.numTargets id t)) <$>
        response world prob pk t := by
  simp [challengeOracle_apply, Functor.map_map]

/-! ## Run-level final-validity correspondence -/

section Reachable

/-- The target summand draws its response before writing the state, so the post-state is the same in
both worlds and the argument does not branch on `world`. -/
theorem challengeOracle_preservesInv (world : World) (prob : Problem ι PkSeed Tweak M M' Y)
    (pk : PkSeed) :
    QueryImpl.PreservesInv (challengeOracle world prob pk)
      (SourceFinalValidity.Invariant prob.numTargets id) :=
  fun t st hst z hz => by
    rw [challengeOracle_run, support_map, Set.mem_image] at hz
    obtain ⟨y, -, rfl⟩ := hz
    exact hst.recordTarget prob.numTargets id st t

/-- Every summand of the first-phase oracle implementation maintains the monitor invariant:
private randomness leaves the state untouched, and the challenge and collection oracles record
through `SourceFinalValidity.State.recordTarget` and
`SourceFinalValidity.State.recordCollection`. -/
theorem oracles_preservesInv (world : World) (prob : Problem ι PkSeed Tweak M M' Y) (pk : PkSeed) :
    QueryImpl.PreservesInv (oracles world prob pk)
      (SourceFinalValidity.Invariant prob.numTargets id) :=
  (SourceFinalValidity.preservesInv_privateRandomness _).add
    ((challengeOracle_preservesInv world prob pk).add
      (SourceFinalValidity.preservesInv_collectionOracle _ _ _ _))

/-- The sticky bit decides the final predicate on every reachable state: the run-level form of the
monitor invariant, obtained from the initial state and the two recording steps. This is what lets a
winning condition read `gameState.valid` and mean `SourceFinalValidity.Valid`. -/
theorem valid_eq_decide_valid_of_reachable (world : World)
    {prob : Problem ι PkSeed Tweak M M' Y} (adv : Adversary prob) (pk : PkSeed)
    {z : adv.State × State Tweak}
    (hz : z ∈ support ((simulateQ (oracles world prob pk) adv.pick).run .initial)) :
    z.2.valid = decide (SourceFinalValidity.Valid prob.numTargets id z.2) :=
  (OracleComp.simulateQ_run_preservesInv (oracles world prob pk) _
    (oracles_preservesInv world prob pk) adv.pick .initial
    (SourceFinalValidity.invariant_initial _ _) z hz).eq_decide _ _ _

end Reachable

end SM_DT_UD_SourceFinalValidity

end TweakableHash
