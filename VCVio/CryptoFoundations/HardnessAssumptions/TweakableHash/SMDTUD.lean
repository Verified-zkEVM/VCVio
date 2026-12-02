/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.Collection
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.SimSemantics.Append
public import ToMathlib.MeasureTheory.Measure.Bool

/-!
# Single-function, distinct-tweak, multi-target undetectability (SM-DT-UD)

This file defines SM-DT-UD for a tweakable hash `th`, in the presentation that rejects an invalid
query when it arrives. SM-DT-UD asks an adversary to distinguish sampled images of `th` from
samples of an explicit output distribution. The experiment samples a public seed
`pk ← th.seedGen` and withholds it while the adversary, in the phase `pick`, selects target tweaks
through the challenge oracle and evaluates the shared hash collection. The experiment reveals the
seed only after it has removed those oracles, and the adversary, in the phase `distinguish`, then
outputs a bit naming the world that answered it.

In the real world, a challenge at `t` samples `x ← inputGen` from the subspace `M'` and returns
`th.eval pk t (emb x)`. In the ideal world it returns `y ← outputGen`. The two worlds differ in
nothing else: `TweakableHash.SM_DT_UD_response` is the only definition that depends on the world,
and the tweak discipline, the recording and the refusal test are shared. The experiment
`TweakableHash.SM_DT_UD_Experiment world adv` outputs the adversary's bit, and the advantage
`TweakableHash.SM_DT_UD_Advantage` is the distinguishing advantage
`|Pr[real = true] - Pr[ideal = true]|` of the two worlds (HK22 Def. 4, DKKW25 Def. 5), computed as
`MeasureTheory.Measure.boolDist` of the two output distributions.

The prose below shortens the name to SM-UD; the declaration names keep the full label.

## Main definitions

* `TweakableHash.SM_DT_UD_World`: the real and the ideal world.
* `TweakableHash.SM_DT_UD_Problem`: the attacked hash, the subspace embedding, the input and output
  distributions, the collection and the target cap.
  `TweakableHash.SM_DT_UD_Problem.standalone` is the problem at the empty collection.
* `TweakableHash.SM_DT_UD_Problem.HasUniformInputs`,
  `TweakableHash.SM_DT_UD_Problem.HasUniformOutputs`: the input distribution is uniform on `M'`,
  and the output distribution is uniform on `Y`.
* `TweakableHash.SM_DT_UD_Adversary`: the phases `pick` and `distinguish`.
* `TweakableHash.SM_DT_UD_response`: one challenge response in a given world.
* `TweakableHash.SM_DT_UD_challengeOracle`, `TweakableHash.SM_DT_UD_oracles`: the challenge oracle
  in a given world, and the three oracles over one shared state.
* `TweakableHash.SM_DT_UD_Experiment`: the experiment in one world.
* `TweakableHash.SM_DT_UD_RealSuccess`, `TweakableHash.SM_DT_UD_IdealSuccess`,
  `TweakableHash.SM_DT_UD_Advantage`: the probabilities that the adversary outputs `true` in each
  world, and the distance between them.
* `TweakableHash.SM_DT_UD_registerTargets`: query the challenge oracle on a list of tweaks.

## Main statements

* `TweakableHash.SM_DT_UD_challengeOracle_run_of_fresh` and its `_real` and `_ideal` forms: an
  accepted query answers with one sample of its world's response and appends the tweak.
* `TweakableHash.SM_DT_UD_challengeOracle_run_of_refused`: a refused query returns `none`, leaves
  the state unchanged and draws nothing, in either world.
* `TweakableHash.SM_DT_UD_challengeOracle_run_two_queries`: two accepted queries record their
  tweaks in issue order.
* `TweakableHash.SM_DT_UD_registerTargets_run_of_fresh`: registering distinct fresh tweaks below the
  cap succeeds and appends them in order.
* `TweakableHash.SM_DT_UD_oracles_run_collection_repeated`: the game accepts a repeated collection
  tweak.

## Implementation notes

The challenge oracle enforces the tweak discipline when a query arrives. It answers `none`, the
source's `⊥`, when the target cap is reached, when the queried tweak already occurs in the challenge
history, or when a collection query has used it. A refused query leaves the state untouched and
**draws nothing**: refusal consumes no randomness in either world. The refusal of the two worlds
is literally the same term, including its sampling cost, as
`TweakableHash.SM_DT_UD_challengeOracle_run_of_refused` states. The module docstring of
`HardnessAssumptions/TweakableHash/Collection.lean` explains why the oracles, and not the winning
condition, enforce the tweak discipline. `TweakableHash.SM_DT_UD_SourceFinalValidity` is the
presentation of the same notion with a sticky monitor, which answers every query and checks the
discipline once at the end.

`numTargets` bounds the accepted challenge queries and is the only query bound in the game. It is
the source's `p`, the number of classical challenge-oracle queries. The source's `q`, the number of
queries to the hash function itself, belongs to the random-oracle analysis, in which `Th` is an
oracle rather than a function, and is not a parameter of this game.

The subspace of the hidden input is a type `M'` of its own together with an injective
`emb : M' → M`, as in `TweakableHash.SM_DT_PRE_Problem`. A subspace of `M` cut out by a predicate is
the case `M' := Subtype p`, `emb := Subtype.val` (`Subtype.val_injective`); the unrestricted notion
is exactly the case `M' := M`, `emb := id` (`Function.injective_id`). The parameter therefore
loses no generality. It lets bounds be stated in `|M'|` rather than `|M|`:
`TweakableHash.SM_DT_UD_Problem.HasUniformInputs` fixes `inputGen` to the uniform distribution on
the subspace, which a quantitative bound of the form `q / |M'|` needs, and
`TweakableHash.SM_DT_UD_Problem.HasUniformOutputs` fixes the ideal response to the uniform
distribution on `Y`.

## References

* [DKKW25] Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum
  Ethereum*, [ePrint 2025/055](https://eprint.iacr.org/2025/055), §3.1 Def. 5.
* [HK22] Hülsing and Kudinov, *Recovering the Tight Security Proof of SPHINCS+*,
  [ePrint 2022/346](https://eprint.iacr.org/2022/346), Def. 4 and Def. 7.
* [BDGHMS23] Barbosa, Dupressoir, Grégoire, Hülsing, Meijers and Strub, *Machine-Checked Security
  for XMSS as in RFC 8391 and SPHINCS+*, [ePrint 2023/408](https://eprint.iacr.org/2023/408),
  Figs. 5, 6 and 9.
-/

public section

namespace TweakableHash

open OracleComp OracleSpec ENNReal

variable {ι PkSeed Tweak M M' Y : Type}

/-! ## The game -/

/-- Which response distribution the challenge oracle uses. -/
inductive SM_DT_UD_World
  /-- Sample a hidden input and evaluate the attacked tweakable hash. -/
  | real
  /-- Sample directly from the problem's output distribution. -/
  | ideal
deriving DecidableEq, Repr

/-- The challenge oracle's signature: a query is a tweak alone, and the response is `Option Y`,
with `none` marking a refused query. -/
abbrev SM_DT_UD_challengeSpec (Tweak Y : Type) : OracleSpec Tweak := Tweak →ₒ Option Y

/-- An SM-UD problem: attacked hash, the subspace its hidden inputs are drawn from, explicit real
and ideal sampling distributions, shared collection, and target cap. -/
structure SM_DT_UD_Problem (ι PkSeed Tweak M M' Y : Type) where
  /-- The tweakable hash whose sampled images should be indistinguishable from `outputGen`. -/
  th : TweakableHash PkSeed Tweak M Y
  /-- The map into `M` of the subspace the real challenge world samples from. -/
  emb : M' → M
  /-- `emb` identifies `M'` with a subset of `M`. This is what makes the oracle's uniform draw on
  `M'` a uniform draw on a subset of `M`: under a non-injective `emb` the law of `emb x` is the
  pushforward of the uniform distribution, which is not uniform on the image. No definition or
  proof in this module uses the field; it is a side condition carried for the reductions that state
  bounds in `|M'|`, as in `TweakableHash.SM_DT_PRE_Problem`. -/
  emb_injective : Function.Injective emb
  /-- Distribution of hidden inputs in the real challenge world, on the subspace `M'`. -/
  inputGen : ProbComp M'
  /-- Distribution of direct challenge outputs in the ideal world. -/
  outputGen : ProbComp Y
  /-- The rest of the collection, evaluable by the adversary at the game's hidden seed. -/
  thColl : TweakableHashCollection ι PkSeed Tweak Y
  /-- The cap on accepted challenge-oracle queries. -/
  numTargets : ℕ

/-- The property on `inputGen` that a quantitative bound in `|M'|` requires: the hidden input is
uniform on the subspace, with full support. Keeping it separate from the game permits a more
general definition while making the reduction's additional hypothesis explicit.

Uniformity is asked of the subspace rather than of `M`, which is what lets a bound of the form
`q / |M'|` be stated at a strict `M' ⊊ M`. -/
@[expose] def SM_DT_UD_Problem.HasUniformInputs [SampleableType M']
    (prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y) : Prop :=
  prob.inputGen = $ᵗ M'

/-- The ideal challenge distribution is uniform on the output space. Together with
`SM_DT_UD_Problem.HasUniformInputs`, this selects the challenge distributions of the standard
subspace-indexed SM-UD experiment while leaving the abstract game available for other hybrids.
The source-final-validity presentation carries the same pair of predicates as
`TweakableHash.SM_DT_UD_SourceFinalValidity.Problem.HasUniformOutputs`. -/
def SM_DT_UD_Problem.HasUniformOutputs [SampleableType Y]
    (prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y) : Prop :=
  prob.outputGen = $ᵗ Y

/-- The stand-alone SM-UD problem, at the empty collection: the collection oracle's query type is
uninhabited, so the adversary has only the challenge oracle. -/
@[expose] def SM_DT_UD_Problem.standalone (th : TweakableHash PkSeed Tweak M Y) (emb : M' → M)
    (emb_injective : Function.Injective emb)
    (inputGen : ProbComp M') (outputGen : ProbComp Y) (numTargets : ℕ) :
    SM_DT_UD_Problem Empty PkSeed Tweak M M' Y where
  th := th
  emb := emb
  emb_injective := emb_injective
  inputGen := inputGen
  outputGen := outputGen
  thColl := .empty PkSeed Tweak Y
  numTargets := numTargets

/-- The state threaded through both oracles of the SM-UD game: the challenge history of accepted
target tweaks, and the list of tweaks spent on the collection oracle. The challenge history is
tweaks alone, since the winning condition is the adversary's own bit and needs no payload. -/
abbrev SM_DT_UD_State (Tweak : Type) : Type := List Tweak × List Tweak

/-- An SM-UD adversary, split exactly at the public-seed reveal. `pick` selects target tweaks
through the challenge oracle, may evaluate the rest of the collection, and has private uniform
randomness without access to the seed; `distinguish` receives the seed and the private state, and
has no oracle. -/
structure SM_DT_UD_Adversary (prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y) where
  /-- Private state carried from `pick` to `distinguish`. -/
  State : Type
  /-- Select target tweaks through the challenge oracle, with private uniform randomness and
  collection access. The public seed is not an input. -/
  pick : OracleComp
    (unifSpec + (SM_DT_UD_challengeSpec Tweak Y + collectionSpec prob.thColl)) State
  /-- After the seed is revealed and both oracles are removed, return the distinguishing bit. -/
  distinguish : State → PkSeed → ProbComp Bool

/-- One challenge response. Only this distribution differs between the real and ideal worlds. -/
@[expose] def SM_DT_UD_response (world : SM_DT_UD_World)
    (prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y) (pk : PkSeed) (t : Tweak) : ProbComp Y :=
  match world with
  | .real => do
      let x ← prob.inputGen
      return prob.th.eval pk t (prob.emb x)
  | .ideal => prob.outputGen

/-- The challenge oracle at a public seed, answering with a sample of the queried world's response
distribution and recording the queried tweak in the challenge history. A query is refused with
`none` when the target cap is reached, when its tweak already occurs in the challenge history, or
when its tweak has been spent on the collection oracle.

The refusal test is read off the state *before* anything is drawn, and the refusing branch is a
`pure`: a refused query leaves the state untouched and consumes no randomness. This also makes
its sampling cost independent of the world, even when `inputGen` and `outputGen` draw different
numbers of samples. Output-distribution equality alone would not establish this stronger
operational property: discarding a total sample can leave the advantage unchanged.

Accepted queries are appended, so the history is in issue order and its `j`-th entry is the `j`-th
target. -/
@[expose, simps] def SM_DT_UD_challengeOracle [DecidableEq Tweak] (world : SM_DT_UD_World)
    (prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y) (pk : PkSeed) :
    QueryImpl (SM_DT_UD_challengeSpec Tweak Y) (StateT (SM_DT_UD_State Tweak) ProbComp) where
  toFun t := do
    let s ← get
    if prob.numTargets ≤ s.1.length ∨ ¬ TweakFresh id s.1 s.2 t then
      return none
    else
      let y ← (SM_DT_UD_response world prob pk t :
        StateT (SM_DT_UD_State Tweak) ProbComp Y)
      set (s.1 ++ [t], s.2)
      return some y

/-- Both oracles of the SM-UD game over the shared state, at a public seed. The challenge history
is tweaks alone, so the collection oracle reads it through `id`. -/
@[expose] def SM_DT_UD_oracles [DecidableEq Tweak] (world : SM_DT_UD_World)
    (prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y) (pk : PkSeed) :
    QueryImpl (unifSpec + (SM_DT_UD_challengeSpec Tweak Y + collectionSpec prob.thColl))
      (StateT (SM_DT_UD_State Tweak) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (SM_DT_UD_State Tweak) ProbComp) +
    (SM_DT_UD_challengeOracle world prob pk +
      collectionOracle (Q := Tweak) id prob.thColl pk)

/-- The SM-UD experiment in one world. The seed is sampled, the first phase runs against both
oracles without it, the second phase runs with it and without them, and the experiment outputs the
adversary's bit. The tweak discipline is already enforced by the oracles, so the outcome reads the
adversary's bit and nothing else. -/
@[expose] noncomputable def SM_DT_UD_Experiment [DecidableEq Tweak] (world : SM_DT_UD_World)
    {prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y} (adv : SM_DT_UD_Adversary prob) :
    ProbComp Bool := do
  let pk ← prob.th.seedGen
  let (privateState, _) ← (simulateQ (SM_DT_UD_oracles world prob pk) adv.pick).run ([], [])
  adv.distinguish privateState pk

/-- The probability that the adversary outputs `true` when challenges are sampled hash images. -/
@[expose] noncomputable def SM_DT_UD_RealSuccess [DecidableEq Tweak]
    {prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y} (adv : SM_DT_UD_Adversary prob) : ℝ≥0∞ :=
  𝒟[SM_DT_UD_Experiment .real adv] {true}

/-- The probability that the adversary outputs `true` when challenges are sampled directly from
`outputGen`. -/
@[expose] noncomputable def SM_DT_UD_IdealSuccess [DecidableEq Tweak]
    {prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y} (adv : SM_DT_UD_Adversary prob) : ℝ≥0∞ :=
  𝒟[SM_DT_UD_Experiment .ideal adv] {true}

/-- The SM-UD advantage: the distinguishing advantage `|Pr[real = true] - Pr[ideal = true]|`,
computed as `MeasureTheory.Measure.boolDist` of the output distributions of
`SM_DT_UD_Experiment .real adv` and `SM_DT_UD_Experiment .ideal adv`. -/
@[expose] noncomputable def SM_DT_UD_Advantage [DecidableEq Tweak]
    {prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y} (adv : SM_DT_UD_Adversary prob) : ℝ≥0∞ :=
  𝒟[SM_DT_UD_Experiment .real adv].boolDist 𝒟[SM_DT_UD_Experiment .ideal adv]

/-! ## The accepted branches

Each world's accepted response is pinned separately, so a swap of the two is a broken proof rather
than a silent change of meaning. -/

section AcceptedBranches

variable [DecidableEq Tweak] {prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y} {pk : PkSeed}
  {t : Tweak} {qsChal twsColl : List Tweak}

/-- In the real world, a query with a tweak fresh to both histories, below the target cap, draws a
hidden input from the subspace and answers with the hash of its embedding. The tweak is appended to
the end of the challenge history. -/
theorem SM_DT_UD_challengeOracle_run_of_fresh_real (hlen : qsChal.length < prob.numTargets)
    (hfresh : TweakFresh id qsChal twsColl t) :
    (SM_DT_UD_challengeOracle .real prob pk t).run (qsChal, twsColl) =
      (fun x => (some (prob.th.eval pk t (prob.emb x)), (qsChal ++ [t], twsColl))) <$>
        prob.inputGen := by
  simp [SM_DT_UD_challengeOracle_apply, SM_DT_UD_response, Nat.not_le.mpr hlen, hfresh,
    Functor.map_map]

/-- In the ideal world, the same query answers with a sample of `outputGen`, independently of the
tweakable hash and of the subspace. -/
theorem SM_DT_UD_challengeOracle_run_of_fresh_ideal (hlen : qsChal.length < prob.numTargets)
    (hfresh : TweakFresh id qsChal twsColl t) :
    (SM_DT_UD_challengeOracle .ideal prob pk t).run (qsChal, twsColl) =
      (fun y => (some y, (qsChal ++ [t], twsColl))) <$> prob.outputGen := by
  simp [SM_DT_UD_challengeOracle_apply, SM_DT_UD_response, Nat.not_le.mpr hlen, hfresh,
    Functor.map_map]

/-- In either world, a query with a fresh tweak below the target cap answers with
`SM_DT_UD_response` and appends the tweak to the challenge history. -/
theorem SM_DT_UD_challengeOracle_run_of_fresh {world : SM_DT_UD_World}
    (hlen : qsChal.length < prob.numTargets) (hfresh : TweakFresh id qsChal twsColl t) :
    (SM_DT_UD_challengeOracle world prob pk t).run (qsChal, twsColl) =
      (fun y => (some y, (qsChal ++ [t], twsColl))) <$> SM_DT_UD_response world prob pk t := by
  simp [SM_DT_UD_challengeOracle, Nat.not_le.mpr hlen, hfresh]

end AcceptedBranches

/-! ## Registering a list of targets -/

section Registration

variable [DecidableEq Tweak] {world : SM_DT_UD_World}
  {prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y} {pk : PkSeed} {qsChal twsColl : List Tweak}

/-- A challenge query, run through the game's oracles, is the challenge oracle. -/
theorem SM_DT_UD_oracles_run_challenge (t : Tweak) (s : SM_DT_UD_State Tweak) :
    (simulateQ (SM_DT_UD_oracles world prob pk)
      (liftM ((unifSpec + (SM_DT_UD_challengeSpec Tweak Y + collectionSpec prob.thColl)).query
        (.inr (.inl t))))).run s =
      (SM_DT_UD_challengeOracle world prob pk t).run s := by
  rw [SM_DT_UD_oracles, QueryImpl.simulateQ_add_query_right, QueryImpl.add_apply_inl]

/-- A sampling program lifted to the game's oracle interface runs as itself and leaves the game
state unchanged. -/
theorem SM_DT_UD_oracles_run_liftComp {α : Type} (oa : ProbComp α) (s : SM_DT_UD_State Tweak) :
    (simulateQ (SM_DT_UD_oracles world prob pk) (liftComp oa _)).run s =
      (fun a => (a, s)) <$> oa := by
  rw [SM_DT_UD_oracles, QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget,
    simulateQ_ofLift_eq_self]
  simp

/-- Ask the challenge oracle for each tweak of a list in order, and return the answers. If a
query is refused the result is `none`. -/
def SM_DT_UD_registerTargets (prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y) :
    List Tweak → OracleComp
      (unifSpec + (SM_DT_UD_challengeSpec Tweak Y + collectionSpec prob.thColl))
      (Option (List Y))
  | [] => pure (some [])
  | t :: ts => do
      let answer ← liftM ((unifSpec + (SM_DT_UD_challengeSpec Tweak Y +
        collectionSpec prob.thColl)).query (.inr (.inl t)))
      match answer with
      | none => pure none
      | some y => do
          let rest ← SM_DT_UD_registerTargets prob ts
          pure (rest.map (y :: ·))

/-- Registering a list of distinct fresh tweaks that fits below the target cap: every query is
accepted, the answers are `SM_DT_UD_response` at each tweak in order, and the tweaks are appended
to the challenge history. -/
theorem SM_DT_UD_registerTargets_run_of_fresh (ts : List Tweak) (hnodup : ts.Nodup)
    (hfresh : ∀ t ∈ ts, TweakFresh id qsChal twsColl t)
    (hcap : qsChal.length + ts.length ≤ prob.numTargets) :
    (simulateQ (SM_DT_UD_oracles world prob pk) (SM_DT_UD_registerTargets prob ts)).run
        (qsChal, twsColl) =
      (fun ys => (some ys, (qsChal ++ ts, twsColl))) <$>
        ts.mapM (SM_DT_UD_response world prob pk) := by
  induction ts generalizing qsChal with
  | nil => simp [SM_DT_UD_registerTargets]
  | cons t ts ih =>
    have ht : t ∉ ts := (List.nodup_cons.mp hnodup).1
    have hlen : qsChal.length < prob.numTargets := by
      simp only [List.length_cons] at hcap
      omega
    have hfresh' : ∀ t' ∈ ts, TweakFresh id (qsChal ++ [t]) twsColl t' := by
      intro t' ht'
      obtain ⟨hres, hcoll⟩ := hfresh t' (List.mem_cons_of_mem t ht')
      refine ⟨?_, hcoll⟩
      rw [not_tweakReserved_iff] at hres ⊢
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hres e he
      · rw [List.mem_singleton.mp he]
        intro heq
        exact ht ((id_eq t ▸ heq : t = t') ▸ ht')
    have hcap' : (qsChal ++ [t]).length + ts.length ≤ prob.numTargets := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hcap ⊢
      omega
    simp only [SM_DT_UD_registerTargets, simulateQ_bind, StateT.run_bind]
    rw [SM_DT_UD_oracles_run_challenge,
      SM_DT_UD_challengeOracle_run_of_fresh hlen (hfresh t (List.mem_cons_self ..))]
    simp only [bind_map_left, simulateQ_bind, StateT.run_bind,
      ih (List.nodup_cons.mp hnodup).2 hfresh' hcap']
    simp [map_bind, Functor.map_map, bind_pure_comp]

end Registration

/-! ## The refusing branch

Refusal is world-independent and draws nothing. The general statement is
`SM_DT_UD_challengeOracle_run_of_refused`, whose right-hand side is a `pure` at an arbitrary world;
the three named causes are its corollaries. -/

section RefusingBranch

variable [DecidableEq Tweak] {world : SM_DT_UD_World}
  {prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y} {pk : PkSeed} {t : Tweak}
  {qsChal twsColl : List Tweak}

/-- A refused query returns `none`, leaves the state untouched, and draws nothing, in either
world and by the same term.

This is the central convention of the game, and the types of the definitions do not enforce it.
One statement covers both worlds because `world` is universally quantified, and the right-hand side
is a `pure`: no sample of `SM_DT_UD_response` is taken. Moving a draw before the refusal test
could change the sampling cost even when discarding that total sample keeps the output
distribution and the advantage unchanged. -/
theorem SM_DT_UD_challengeOracle_run_of_refused
    (hrefused : prob.numTargets ≤ qsChal.length ∨ ¬ TweakFresh id qsChal twsColl t) :
    (SM_DT_UD_challengeOracle world prob pk t).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  simp [SM_DT_UD_challengeOracle_apply, hrefused]

/-- A query reusing a tweak already in the challenge history is refused, and the state is
unchanged. -/
theorem SM_DT_UD_challengeOracle_run_of_reused (hmem : t ∈ qsChal) :
    (SM_DT_UD_challengeOracle world prob pk t).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) :=
  SM_DT_UD_challengeOracle_run_of_refused (Or.inr fun hfresh => hfresh.1 ⟨t, hmem, rfl⟩)

/-- A query at the target cap is refused, and the state is unchanged. -/
theorem SM_DT_UD_challengeOracle_run_of_full (hlen : prob.numTargets ≤ qsChal.length) :
    (SM_DT_UD_challengeOracle world prob pk t).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) :=
  SM_DT_UD_challengeOracle_run_of_refused (Or.inl hlen)

/-- A query at a tweak already spent on the collection oracle is refused, and the state is
unchanged. This is the half of the two tweak sets' disjointness that the challenge oracle enforces;
`collectionOracle_run_of_challenge_clash` is the other. -/
theorem SM_DT_UD_challengeOracle_run_of_collection_clash (hmem : t ∈ twsColl) :
    (SM_DT_UD_challengeOracle world prob pk t).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) :=
  SM_DT_UD_challengeOracle_run_of_refused (Or.inr fun hfresh => hfresh.2 hmem)

end RefusingBranch

/-! ## Issue order, and the collection half

The two facts a single query cannot see: that accepted challenge tweaks are recorded in issue
order, and that repeating a collection-only tweak is accepted. -/

section IssueOrder

variable [DecidableEq Tweak] {world : SM_DT_UD_World}
  {prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y} {pk : PkSeed} {t₁ t₂ : Tweak}

/-- Two accepted challenge queries at distinct tweaks record them in issue order, and each accepted
query takes exactly one sample of its world's response distribution, in that order.

Stated over two queries because the append order is invisible at one: consing instead of appending
would give `[t₂, t₁]` here and misattribute every target index, while leaving every single-query
statement true. Stating it at an arbitrary `world` covers both worlds at once, and keeping both
draws on the right-hand side pins that the first accepted query samples even though its answer is
discarded. -/
theorem SM_DT_UD_challengeOracle_run_two_queries (hne : t₁ ≠ t₂) (hcap : 2 ≤ prob.numTargets) :
    ((SM_DT_UD_challengeOracle world prob pk t₁).run ([], []) >>= fun r =>
        (SM_DT_UD_challengeOracle world prob pk t₂).run r.2) =
      (SM_DT_UD_response world prob pk t₁ >>= fun _ =>
        (fun y => (some y, ([t₁, t₂], ([] : List Tweak)))) <$>
          SM_DT_UD_response world prob pk t₂) := by
  have h₁ : ¬ prob.numTargets ≤ 0 := by omega
  have h₂ : ¬ prob.numTargets ≤ 1 := by omega
  simp [SM_DT_UD_challengeOracle_apply, TweakFresh, TweakReserved, h₁, h₂, hne.symm,
    StateT.run_bind, Functor.map_map]

end IssueOrder

section CollectionHalf

variable [DecidableEq Tweak] {world : SM_DT_UD_World}
  {prob : SM_DT_UD_Problem ι PkSeed Tweak M M' Y} {pk : PkSeed}
  {qsChal twsColl : List Tweak}

/-- Repeating a collection tweak is accepted through the game's own oracle bundle: querying the
same collection member at the same tweak twice in a row is answered both times, and both
occurrences are appended. Only disjointness from the target tweaks is required, not distinctness
among the collection tweaks themselves.

Stated through `SM_DT_UD_oracles` rather than `collectionOracle` alone, so it fails if the game
wires up a collection oracle that enforces self-distinctness. -/
theorem SM_DT_UD_oracles_run_collection_repeated (q : (i : ι) × Tweak × prob.thColl.Msg i)
    (hnew : ¬ TweakReserved id qsChal q.2.1) :
    ((SM_DT_UD_oracles world prob pk (.inr (.inr q))).run (qsChal, twsColl) >>= fun r =>
        (SM_DT_UD_oracles world prob pk (.inr (.inr q))).run r.2) =
      pure (some (prob.thColl.eval q.1 pk q.2.1 q.2.2),
        (qsChal, twsColl ++ [q.2.1, q.2.1])) := by
  simp [SM_DT_UD_oracles, collectionOracle_apply, hnew]

end CollectionHalf

-- Derived instance names embed the game's underscore-separated structure name.
attribute [nolint defsWithUnderscore]
  instDecidableEqSM_DT_UD_World instReprSM_DT_UD_World instReprSM_DT_UD_World.repr

end TweakableHash
