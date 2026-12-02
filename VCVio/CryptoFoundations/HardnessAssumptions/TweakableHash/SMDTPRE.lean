/-
Copyright (c) 2026 Nicolas Consigny, Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny, Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.Collection
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import VCVio.OracleComp.SimSemantics.Append

/-!
# Single-function, distinct-tweak, multi-target preimage resistance (SM-DT-PRE)

This file defines SM-DT-PRE for a tweakable hash `th`, in the presentation that rejects an invalid
query when it arrives. The game has the two phases of SM-DT-TCR: the experiment samples a public
seed `pk ← th.seedGen`, withholds it while the adversary selects targets, and then reveals it after
removing the oracles. The challenge oracle is different. The adversary sends only a tweak `t`; the
oracle draws a message `x` uniformly from a subspace `M'` of the message space, answers with
`th.eval pk t (emb x)`, and records `(t, x)`. In the second phase, `invert`, the adversary outputs
an index `j` and a message `m : M'`.

The adversary wins when the challenge history has a `j`-th target `(t, x)` and
`th.eval pk t (emb m) = th.eval pk t (emb x)`. Any preimage wins: unlike SM-TCR, `m` need not
differ from `x`. The advantage `TweakableHash.SM_DT_PRE_Advantage` is the probability of winning.
The challenge oracle answers `none`, and draws and records nothing, when the target cap is reached,
when the tweak already occurs in the challenge history, or when a collection query has used it.

The prose below shortens the names to SM-PRE and SM-TCR; the declaration names keep the full label.

The adversary, not the challenger, chooses the tweaks. This makes the game usable in a reduction,
which has to place its challenges at the addresses where the simulated scheme uses them.

## Main definitions

* `TweakableHash.SM_DT_PRE_Problem`: the attacked hash, the subspace embedding `emb : M' → M`, the
  collection and the target cap. `TweakableHash.SM_DT_PRE_Problem.standalone` is the problem at
  the empty collection.
* `TweakableHash.SM_DT_PRE_Adversary`: the two phases `choose` and `invert`.
* `TweakableHash.SM_DT_PRE_challengeOracle`: the challenge oracle at a public seed.
* `TweakableHash.SM_DT_PRE_oracles`: private randomness, the challenge oracle and the collection
  oracle over one shared state.
* `TweakableHash.SM_DT_PRE_Experiment`, `TweakableHash.SM_DT_PRE_Advantage`: the experiment and
  the probability that it returns `true`.
* `TweakableHash.SM_DT_PRE_registerTargets`: query the challenge oracle on a list of tweaks.

## Main statements

* `TweakableHash.SM_DT_PRE_challengeOracle_run_of_fresh`: an accepted query draws its message,
  answers with the hash and appends the target to the challenge history.
* `TweakableHash.SM_DT_PRE_challengeOracle_run_of_reused`,
  `TweakableHash.SM_DT_PRE_challengeOracle_run_of_full`,
  `TweakableHash.SM_DT_PRE_challengeOracle_run_of_collection_clash`: the three causes of rejection.
* `TweakableHash.SM_DT_PRE_registerTargets_run_of_fresh`: registering distinct fresh tweaks below
  the cap succeeds, with one draw per tweak.

## Implementation notes

Because `M'` is a type of its own together with an injective `emb : M' → M`, the adversary's
output lies in the subspace by its type, with no check at run time. A subspace of `M` cut out by a
predicate is the case `M' := Subtype p`, `emb := Subtype.val` (`Subtype.val_injective`); the
unrestricted notion is `M' := M`, `emb := id` (`Function.injective_id`). A strict subspace is needed
when the challenge must have the distribution of the value that a reduction substitutes it for, such
as a digest in a hash chain. SM-TCR has no subspace, since its challenge oracle draws nothing.

`numTargets` bounds the accepted challenge queries and is the only query bound in the game. The
module docstring of `HardnessAssumptions/TweakableHash/Collection.lean` explains why the oracles,
and not the winning condition, enforce the tweak discipline.

## References

* [HK22] Hülsing and Kudinov, *Recovering the Tight Security Proof of SPHINCS+*,
  [ePrint 2022/346](https://eprint.iacr.org/2022/346), Def. 3 and Def. 7.
* [BDHMS24] Barbosa, Dupressoir, Hülsing, Meijers and Strub, *A Tight Security Proof for SPHINCS+,
  Formally Verified*, [ePrint 2024/910](https://eprint.iacr.org/2024/910), Fig. 7 for the
  collection oracle. Their preimage notion is SM-DT-OpenPRE (Fig. 10, challenge oracle in Fig. 11),
  the nearest analogue of this game but not the same game.
* [DKKW25] Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum
  Ethereum*, [ePrint 2025/055](https://eprint.iacr.org/2025/055), §3.1 Def. 4.
-/

@[expose] public section

namespace TweakableHash

open OracleComp OracleSpec ENNReal

variable {ι PkSeed Tweak M M' Y : Type}

/-! ## The game -/

/-- The challenge oracle's signature: a query is a tweak alone, since the oracle picks the message,
and the response is `Option Y`, with `none` marking a rejected query. -/
abbrev SM_DT_PRE_challengeSpec (Tweak Y : Type) : OracleSpec Tweak := Tweak →ₒ Option Y

/-- An SM-PRE problem: the tweakable hash under attack, the subspace `M'` of its message space that
the challenge oracle samples from, the collection its other members form, and the bound on the
number of targets. -/
structure SM_DT_PRE_Problem (ι PkSeed Tweak M M' Y : Type) where
  /-- The tweakable hash whose preimage resistance is in question. -/
  th : TweakableHash PkSeed Tweak M Y
  /-- The map into `M` of the subspace the challenge oracle samples from. -/
  emb : M' → M
  /-- `emb` identifies `M'` with a subset of `M`. This is what makes the oracle's uniform draw on
  `M'` a uniform draw on a subset of `M`: under a non-injective `emb` the law of `emb x` is the
  pushforward of the uniform distribution, which is not uniform on the image. -/
  emb_injective : Function.Injective emb
  /-- The rest of the collection, evaluable by the adversary at the game's seed. -/
  thColl : TweakableHashCollection ι PkSeed Tweak Y
  /-- The cap on accepted challenge-oracle queries. -/
  numTargets : ℕ

/-- The stand-alone SM-PRE problem, at the empty collection: the collection oracle's query type is
uninhabited, so the adversary has only the challenge oracle. -/
def SM_DT_PRE_Problem.standalone (th : TweakableHash PkSeed Tweak M Y) (emb : M' → M)
    (emb_injective : Function.Injective emb) (numTargets : ℕ) :
    SM_DT_PRE_Problem Empty PkSeed Tweak M M' Y where
  th := th
  emb := emb
  emb_injective := emb_injective
  thColl := .empty PkSeed Tweak Y
  numTargets := numTargets

/-- The state threaded through both oracles of the SM-PRE game: the challenge history of accepted
`(tweak, sampled message)` targets, and the list of tweaks spent on the collection oracle. -/
abbrev SM_DT_PRE_State (Tweak M' : Type) : Type := List (Tweak × M') × List Tweak

/-- An SM-PRE adversary. `choose` selects tweaks through the challenge oracle, may evaluate the rest
of the collection, and has private uniform randomness without access to the public seed; `invert`
receives the seed and the private state, and has no oracle. -/
structure SM_DT_PRE_Adversary (prob : SM_DT_PRE_Problem ι PkSeed Tweak M M' Y) where
  /-- Private state carried from `choose` to `invert`. -/
  State : Type
  /-- Select tweaks through the challenge oracle, with private uniform randomness and collection
  access. The public seed is not an input. -/
  choose : OracleComp
    (unifSpec + (SM_DT_PRE_challengeSpec Tweak Y + collectionSpec prob.thColl)) State
  /-- Given the revealed public seed, name a target index and a preimage in `M'`. -/
  invert : State → PkSeed → ProbComp (ℕ × M')

/-- The challenge oracle at a public seed: it draws a message uniformly from `M'`, answers with the
hash of that message under the queried tweak, and records the pair in the challenge history. A query
is rejected with `none` when the target cap is reached, when its tweak already occurs in the
challenge history, or when its tweak has been spent on the collection oracle; a rejected query
leaves the state untouched and draws nothing.

Accepted queries are appended, so the history is in issue order and its `j`-th entry is the `j`-th
target. -/
@[simps]
noncomputable def SM_DT_PRE_challengeOracle [DecidableEq Tweak] [SampleableType M']
    (prob : SM_DT_PRE_Problem ι PkSeed Tweak M M' Y) (pk : PkSeed) :
    QueryImpl (SM_DT_PRE_challengeSpec Tweak Y) (StateT (SM_DT_PRE_State Tweak M') ProbComp) where
  toFun t := do
    let (qsChal, twsColl) ← get
    if prob.numTargets ≤ qsChal.length ∨ ¬ TweakFresh Prod.fst qsChal twsColl t then
      return none
    else
      let x ← (($ᵗ M' : ProbComp M') : StateT (SM_DT_PRE_State Tweak M') ProbComp M')
      set (qsChal ++ [(t, x)], twsColl)
      return some (prob.th.eval pk t (prob.emb x))

/-- Both oracles of the SM-PRE game over the shared state, at a public seed. -/
noncomputable def SM_DT_PRE_oracles [DecidableEq Tweak] [SampleableType M']
    (prob : SM_DT_PRE_Problem ι PkSeed Tweak M M' Y) (pk : PkSeed) :
    QueryImpl (unifSpec + (SM_DT_PRE_challengeSpec Tweak Y + collectionSpec prob.thColl))
      (StateT (SM_DT_PRE_State Tweak M') ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (SM_DT_PRE_State Tweak M') ProbComp) +
    (SM_DT_PRE_challengeOracle prob pk +
      collectionOracle (Q := Tweak × M') Prod.fst prob.thColl pk)

/-- The SM-PRE experiment. It samples the public seed, runs `choose` against both oracles without
the seed, then runs `invert` with the seed and without the oracles. The adversary wins by naming a
recorded target `j` and any message of `M'` whose image under the `j`-th recorded tweak agrees with
that of the `j`-th recorded message. An index outside the challenge history loses. -/
noncomputable def SM_DT_PRE_Experiment [DecidableEq Tweak] [DecidableEq Y] [SampleableType M']
    {prob : SM_DT_PRE_Problem ι PkSeed Tweak M M' Y} (adv : SM_DT_PRE_Adversary prob) :
    ProbComp Bool := do
  let pk ← prob.th.seedGen
  let (st, qsChal, _) ← (simulateQ (SM_DT_PRE_oracles prob pk) adv.choose).run ([], [])
  let (j, m) ← adv.invert st pk
  match qsChal[j]? with
  | none => return false
  | some (t, x) =>
      return decide (prob.th.eval pk t (prob.emb m) = prob.th.eval pk t (prob.emb x))

/-- The SM-PRE advantage of an adversary: the probability that `SM_DT_PRE_Experiment adv` returns
`true`, that is, that the adversary inverts one of its targets. -/
noncomputable def SM_DT_PRE_Advantage [DecidableEq Tweak] [DecidableEq Y] [SampleableType M']
    {prob : SM_DT_PRE_Problem ι PkSeed Tweak M M' Y} (adv : SM_DT_PRE_Adversary prob) : ℝ≥0∞ :=
  𝒟[SM_DT_PRE_Experiment adv] {true}

/-! ## Basic properties and conventions -/

variable [DecidableEq Tweak] [SampleableType M'] {prob : SM_DT_PRE_Problem ι PkSeed Tweak M M' Y}
  {pk : PkSeed} {t : Tweak} {qsChal : List (Tweak × M')} {twsColl : List Tweak}

/-- A query with a tweak fresh to both histories, below the target cap, draws its message from `M'`,
answers with the hash of that message and appends it to the end of the challenge history. -/
theorem SM_DT_PRE_challengeOracle_run_of_fresh (hlen : qsChal.length < prob.numTargets)
    (hfresh : TweakFresh Prod.fst qsChal twsColl t) :
    (SM_DT_PRE_challengeOracle prob pk t).run (qsChal, twsColl) =
      (fun x => (some (prob.th.eval pk t (prob.emb x)), (qsChal ++ [(t, x)], twsColl))) <$>
        ($ᵗ M') := by
  simp [SM_DT_PRE_challengeOracle_apply, Nat.not_le.mpr hlen, hfresh, Functor.map_map]

/-- A query reusing a tweak already in the challenge history is rejected, and the state is
unchanged. -/
theorem SM_DT_PRE_challengeOracle_run_of_reused (x : M') (hmem : (t, x) ∈ qsChal) :
    (SM_DT_PRE_challengeOracle prob pk t).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  have hres : TweakReserved Prod.fst qsChal t := ⟨(t, x), hmem, rfl⟩
  simp [SM_DT_PRE_challengeOracle_apply, TweakFresh, hres]

/-- A query at the target cap is rejected, and the state is unchanged. -/
theorem SM_DT_PRE_challengeOracle_run_of_full (hlen : prob.numTargets ≤ qsChal.length) :
    (SM_DT_PRE_challengeOracle prob pk t).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  simp [SM_DT_PRE_challengeOracle_apply, hlen]

/-- A query at a tweak already spent on the collection oracle is rejected, and the state is
unchanged. This is the half of the two tweak sets' disjointness that the challenge oracle enforces;
`collectionOracle_run_of_challenge_clash` is the other. -/
theorem SM_DT_PRE_challengeOracle_run_of_collection_clash (hmem : t ∈ twsColl) :
    (SM_DT_PRE_challengeOracle prob pk t).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  simp [SM_DT_PRE_challengeOracle_apply, TweakFresh, hmem]

/-! ## Registering a list of targets -/

section Registration

variable {prob : SM_DT_PRE_Problem ι PkSeed Tweak M M' Y}
  {pk : PkSeed} {qsChal : List (Tweak × M')} {twsColl : List Tweak}

/-- A challenge query, run through the game's oracles, is the challenge oracle. -/
theorem SM_DT_PRE_oracles_run_challenge (t : Tweak) (s : SM_DT_PRE_State Tweak M') :
    (simulateQ (SM_DT_PRE_oracles prob pk)
      (liftM ((unifSpec + (SM_DT_PRE_challengeSpec Tweak Y + collectionSpec prob.thColl)).query
        (.inr (.inl t))))).run s =
      (SM_DT_PRE_challengeOracle prob pk t).run s := by
  rw [SM_DT_PRE_oracles, QueryImpl.simulateQ_add_query_right, QueryImpl.add_apply_inl]

/-- A sampling program lifted to the game's oracle interface runs as itself and leaves the game
state unchanged. -/
theorem SM_DT_PRE_oracles_run_liftComp {α : Type} (oa : ProbComp α)
    (s : SM_DT_PRE_State Tweak M') :
    (simulateQ (SM_DT_PRE_oracles prob pk) (liftComp oa _)).run s = (fun a => (a, s)) <$> oa := by
  rw [SM_DT_PRE_oracles, QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget,
    simulateQ_ofLift_eq_self]
  simp

/-- Ask the challenge oracle for each tweak of a list in order, and return the answers. If a
query is refused the result is `none`. -/
def SM_DT_PRE_registerTargets (prob : SM_DT_PRE_Problem ι PkSeed Tweak M M' Y) :
    List Tweak → OracleComp
      (unifSpec + (SM_DT_PRE_challengeSpec Tweak Y + collectionSpec prob.thColl))
      (Option (List Y))
  | [] => pure (some [])
  | t :: ts => do
      let answer ← liftM ((unifSpec + (SM_DT_PRE_challengeSpec Tweak Y +
        collectionSpec prob.thColl)).query (.inr (.inl t)))
      match answer with
      | none => pure none
      | some y => do
          let rest ← SM_DT_PRE_registerTargets prob ts
          pure (rest.map (y :: ·))

/-- Registering a list of distinct fresh tweaks that fits below the target cap: every query is
accepted, each draws a hidden input and answers with the hash of its embedding, and the tweaks
with their hidden inputs are appended to the challenge history in order. -/
theorem SM_DT_PRE_registerTargets_run_of_fresh (ts : List Tweak) (hnodup : ts.Nodup)
    (hfresh : ∀ t ∈ ts, TweakFresh Prod.fst qsChal twsColl t)
    (hcap : qsChal.length + ts.length ≤ prob.numTargets) :
    (simulateQ (SM_DT_PRE_oracles prob pk) (SM_DT_PRE_registerTargets prob ts)).run
        (qsChal, twsColl) =
      (fun xs => (some (List.zipWith (fun t x => prob.th.eval pk t (prob.emb x)) ts xs),
          (qsChal ++ ts.zip xs, twsColl))) <$> ts.mapM (fun _ => ($ᵗ M' : ProbComp M')) := by
  induction ts generalizing qsChal with
  | nil => simp [SM_DT_PRE_registerTargets]
  | cons t ts ih =>
    have ht : t ∉ ts := (List.nodup_cons.mp hnodup).1
    have hlen : qsChal.length < prob.numTargets := by
      simp only [List.length_cons] at hcap
      omega
    have hfresh' : ∀ x : M', ∀ t' ∈ ts, TweakFresh Prod.fst (qsChal ++ [(t, x)]) twsColl t' := by
      intro x t' ht'
      obtain ⟨hres, hcoll⟩ := hfresh t' (List.mem_cons_of_mem t ht')
      refine ⟨?_, hcoll⟩
      rw [not_tweakReserved_iff] at hres ⊢
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hres e he
      · rw [List.mem_singleton.mp he]
        intro heq
        exact ht ((show t = t' from heq) ▸ ht')
    have hcap' : ∀ x : M', (qsChal ++ [(t, x)]).length + ts.length ≤ prob.numTargets := by
      intro x
      simp only [List.length_append, List.length_cons, List.length_nil] at hcap ⊢
      omega
    simp only [SM_DT_PRE_registerTargets, simulateQ_bind, StateT.run_bind]
    rw [SM_DT_PRE_oracles_run_challenge,
      SM_DT_PRE_challengeOracle_run_of_fresh hlen (hfresh t (List.mem_cons_self ..))]
    simp only [bind_map_left, simulateQ_bind, StateT.run_bind]
    simp only [fun x => ih (List.nodup_cons.mp hnodup).2 (hfresh' x) (hcap' x)]
    simp [map_bind, Functor.map_map, bind_pure_comp]

end Registration

end TweakableHash
