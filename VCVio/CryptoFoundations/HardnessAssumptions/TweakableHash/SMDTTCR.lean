/-
Copyright (c) 2026 Nicolas Consigny, Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny, Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.Collection
public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import VCVio.OracleComp.QueryTracking.RunLog
public import VCVio.OracleComp.SimSemantics.OptionT.Answer
public import VCVio.OracleComp.SimSemantics.Append

/-!
# Single-function, distinct-tweak, multi-target target-collision resistance (SM-DT-TCR)

This file defines SM-DT-TCR for a tweakable hash `th`, in the presentation that rejects an invalid
query when it arrives. The game runs in two phases.

1. The experiment samples a public seed `pk ← th.seedGen` and withholds it. In the first phase,
   `choose`, the adversary selects up to `numTargets` targets: it sends `(tweak, message)` pairs to
   the challenge oracle, which answers with `th.eval pk tweak message` and records the pair. It may
   also evaluate the other members of the collection through `TweakableHash.collectionOracle`, and
   it has its own uniform randomness.
2. In the second phase, `forge`, the adversary receives `pk` and its private state, has no oracle,
   and outputs an index `j` and a message `m`.

The adversary wins when the challenge history has a `j`-th target `(t, mⱼ)`, `m ≠ mⱼ`, and
`th.eval pk t m = th.eval pk t mⱼ`. The advantage `TweakableHash.SM_DT_TCR_Advantage` is the
probability of winning. The challenge oracle answers `none`, and records nothing, when the target
cap is reached, when the tweak already occurs in the challenge history, or when a collection query
has used the tweak.

The prose below shortens the name to SM-TCR; the declaration names keep the full label.

## Main definitions

* `TweakableHash.SM_DT_TCR_Problem`: the attacked hash, the collection and the target cap.
  `TweakableHash.SM_DT_TCR_Problem.standalone` is the problem at the empty collection.
* `TweakableHash.SM_DT_TCR_Adversary`: the two phases `choose` and `forge`.
* `TweakableHash.SM_DT_TCR_challengeOracle`: the challenge oracle at a public seed.
* `TweakableHash.SM_DT_TCR_oracles`: private randomness, the challenge oracle and the collection
  oracle over one shared state.
* `TweakableHash.SM_DT_TCR_IsCollision`: the winning condition, on the challenge history and the
  adversary's output.
* `TweakableHash.SM_DT_TCR_Experiment`, `TweakableHash.SM_DT_TCR_Advantage`: the experiment and
  the probability that it returns `true`.
* `TweakableHash.SM_DT_TCR_registerTargets`: query the challenge oracle on a list of targets.
* `TweakableHash.SM_DT_TCR_registerProgram`: run a program over the hash oracle with every query
  sent to the challenge oracle.

## Main statements

* `TweakableHash.SM_DT_TCR_challengeOracle_run_of_fresh`: an accepted query is answered with its
  hash and appended to the challenge history.
* `TweakableHash.SM_DT_TCR_challengeOracle_run_of_reused`,
  `TweakableHash.SM_DT_TCR_challengeOracle_run_of_full`,
  `TweakableHash.SM_DT_TCR_challengeOracle_run_of_collection_clash`: the three causes of rejection.
* `TweakableHash.SM_DT_TCR_registerTargets_run_of_fresh`: registering distinct fresh targets below
  the cap succeeds and appends them in order.
* `TweakableHash.SM_DT_TCR_registerProgram_run_of_fresh`: when the program's queries have
  distinct fresh tweaks and fit under the cap, the registered program returns what the program
  returns against the hash and appends its queries to the challenge history.
* `TweakableHash.SM_DT_TCR_isCollision_eq_true_iff`: the winning condition in words.

## Implementation notes

`SM_DT_TCR_Experiment` samples the seed and passes it only to `SM_DT_TCR_Adversary.forge`; it never
reaches `SM_DT_TCR_Adversary.choose`. The two phases are separate fields of different types,
`OracleComp (unifSpec + (SM_DT_TCR_challengeSpec … + collectionSpec …))` and `ProbComp`. So the
removal of the oracles once the seed is revealed is a fact about types, not a convention the
experiment follows at run time: `forge` has no oracle to query.

`numTargets` bounds the accepted challenge queries and is the only query bound in the game. The
module docstring of `HardnessAssumptions/TweakableHash/Collection.lean` explains why the oracles,
and not the winning condition, enforce the tweak discipline.

## References

* [HK22] Hülsing and Kudinov, *Recovering the Tight Security Proof of SPHINCS+*,
  [ePrint 2022/346](https://eprint.iacr.org/2022/346), Def. 2 and Def. 7.
* [BDHMS24] Barbosa, Dupressoir, Hülsing, Meijers and Strub, *A Tight Security Proof for SPHINCS+,
  Formally Verified*, [ePrint 2024/910](https://eprint.iacr.org/2024/910), Fig. 5 and Fig. 6.
* [DKKW25] Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum
  Ethereum*, [ePrint 2025/055](https://eprint.iacr.org/2025/055), §3.1 Def. 3.
-/

@[expose] public section

namespace TweakableHash

open OracleComp OracleSpec ENNReal

variable {ι PkSeed Tweak M Y : Type}

/-! ## The game -/

/-- The challenge oracle's signature: a query is a `(tweak, message)` pair, and the response is
`Option Y`, with `none` marking a rejected query. -/
abbrev SM_DT_TCR_challengeSpec (Tweak M Y : Type) : OracleSpec (Tweak × M) :=
  (Tweak × M) →ₒ Option Y

/-- An SM-TCR problem: the tweakable hash under attack, the collection its other members form, and
the bound on the number of targets the adversary may select. -/
structure SM_DT_TCR_Problem (ι PkSeed Tweak M Y : Type) where
  /-- The tweakable hash whose target-collision resistance is in question. -/
  th : TweakableHash PkSeed Tweak M Y
  /-- The rest of the collection, evaluable by the adversary at the game's seed. -/
  thColl : TweakableHashCollection ι PkSeed Tweak Y
  /-- The cap on accepted challenge-oracle queries. -/
  numTargets : ℕ

/-- The stand-alone SM-TCR problem, at the empty collection: the collection oracle's query type is
uninhabited, so the adversary has only the challenge oracle. -/
def SM_DT_TCR_Problem.standalone (th : TweakableHash PkSeed Tweak M Y) (numTargets : ℕ) :
    SM_DT_TCR_Problem Empty PkSeed Tweak M Y where
  th := th
  thColl := .empty PkSeed Tweak Y
  numTargets := numTargets

/-- The state threaded through both oracles of the SM-TCR game: the challenge history of accepted
`(tweak, message)` targets, and the list of tweaks spent on the collection oracle. -/
abbrev SM_DT_TCR_State (Tweak M : Type) : Type := List (Tweak × M) × List Tweak

/-- An SM-TCR adversary. `choose` selects targets through the challenge oracle, may evaluate the
rest of the collection, and has private uniform randomness without access to the public seed;
`forge` receives the seed and the private state, and has no oracle. -/
structure SM_DT_TCR_Adversary (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y) where
  /-- Private state carried from `choose` to `forge`. -/
  State : Type
  /-- Select targets through the challenge oracle, with private uniform randomness and collection
  access. The public seed is not an input. -/
  choose : OracleComp
    (unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y + collectionSpec prob.thColl)) State
  /-- Given the revealed public seed, name a target index and a colliding message. -/
  forge : State → PkSeed → ProbComp (ℕ × M)

/-- The challenge oracle at a public seed, answering with the hash of the queried `(tweak, message)`
pair and recording that pair in the challenge history. A query is rejected with `none` when the
target cap is reached, when its tweak already occurs in the challenge history, or when its tweak has
been spent on the collection oracle; a rejected query leaves the state untouched.

Accepted queries are appended, so the history is in issue order and its `j`-th entry is the `j`-th
target. -/
@[simps]
def SM_DT_TCR_challengeOracle [DecidableEq Tweak]
    (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y) (pk : PkSeed) :
    QueryImpl (SM_DT_TCR_challengeSpec Tweak M Y) (StateT (SM_DT_TCR_State Tweak M) ProbComp) where
  toFun tm := do
    let (qsChal, twsColl) ← get
    if prob.numTargets ≤ qsChal.length ∨ ¬ TweakFresh Prod.fst qsChal twsColl tm.1 then
      return none
    else
      set (qsChal ++ [tm], twsColl)
      return some (prob.th.eval pk tm.1 tm.2)

/-- Both oracles of the SM-TCR game over the shared state, at a public seed. -/
def SM_DT_TCR_oracles [DecidableEq Tweak] (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y)
    (pk : PkSeed) :
    QueryImpl (unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y + collectionSpec prob.thColl))
      (StateT (SM_DT_TCR_State Tweak M) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (SM_DT_TCR_State Tweak M) ProbComp) +
    (SM_DT_TCR_challengeOracle prob pk +
      collectionOracle (Q := Tweak × M) Prod.fst prob.thColl pk)

/-- The winning condition, on a challenge history and the adversary's output: the output names a
recorded target `j` and a message that differs from the `j`-th recorded message and has the same
hash under its tweak. An index outside the challenge history loses. -/
def SM_DT_TCR_IsCollision [DecidableEq M] [DecidableEq Y]
    (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y) (pk : PkSeed) (qsChal : List (Tweak × M))
    (out : ℕ × M) : Bool :=
  match qsChal[out.1]? with
  | none => false
  | some (t, mj) => decide (out.2 ≠ mj ∧ prob.th.eval pk t out.2 = prob.th.eval pk t mj)

/-- The SM-TCR experiment. It samples the public seed, runs `choose` against both oracles without
the seed, then runs `forge` with the seed and without the oracles. The adversary wins when
`SM_DT_TCR_IsCollision` holds on the challenge history that `choose` recorded. -/
noncomputable def SM_DT_TCR_Experiment [DecidableEq Tweak] [DecidableEq M] [DecidableEq Y]
    {prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y} (adv : SM_DT_TCR_Adversary prob) :
    ProbComp Bool := do
  let pk ← prob.th.seedGen
  let (st, qsChal, _) ← (simulateQ (SM_DT_TCR_oracles prob pk) adv.choose).run ([], [])
  let out ← adv.forge st pk
  return SM_DT_TCR_IsCollision prob pk qsChal out

/-- The SM-TCR advantage of an adversary: the probability that `SM_DT_TCR_Experiment adv` returns
`true`, that is, that the adversary finds a collision with one of its targets. -/
noncomputable def SM_DT_TCR_Advantage [DecidableEq Tweak] [DecidableEq M] [DecidableEq Y]
    {prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y} (adv : SM_DT_TCR_Adversary prob) : ℝ≥0∞ :=
  𝒟[SM_DT_TCR_Experiment adv] {true}

/-! ## The winning condition -/

section IsCollision

variable [DecidableEq M] [DecidableEq Y] {prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y}
  {pk : PkSeed} {qsChal : List (Tweak × M)} {j : ℕ} {t : Tweak} {m mj : M}

/-- An index past the end of the challenge history loses. -/
theorem SM_DT_TCR_isCollision_of_length_le (hj : qsChal.length ≤ j) :
    SM_DT_TCR_IsCollision prob pk qsChal (j, m) = false := by
  simp [SM_DT_TCR_IsCollision, List.getElem?_eq_none hj]

/-- Submitting the recorded message back loses: the message has to differ from the recorded
one. -/
theorem SM_DT_TCR_isCollision_of_replay (hj : qsChal[j]? = some (t, mj)) :
    SM_DT_TCR_IsCollision prob pk qsChal (j, mj) = false := by
  simp [SM_DT_TCR_IsCollision, hj]

/-- A message that differs from the one recorded at slot `j` and has the same hash under the
recorded tweak wins. -/
theorem SM_DT_TCR_isCollision_of_collision (hj : qsChal[j]? = some (t, mj)) (hne : m ≠ mj)
    (hcol : prob.th.eval pk t m = prob.th.eval pk t mj) :
    SM_DT_TCR_IsCollision prob pk qsChal (j, m) = true := by
  simp [SM_DT_TCR_IsCollision, hj, hne, hcol]

/-- A collision of the hash whose first input is the target recorded at slot `j` wins with its
second input. -/
theorem SM_DT_TCR_isCollision_of_isCollision {c : TweakableHash.Collision Tweak M}
    (hj : qsChal[j]? = some (c.tweak, c.first)) (hc : prob.th.IsCollision pk c) :
    SM_DT_TCR_IsCollision prob pk qsChal (j, c.second) = true :=
  SM_DT_TCR_isCollision_of_collision hj hc.1.symm hc.2.symm

/-- The winning condition holds exactly when the named slot is recorded, the message differs from
the recorded one and the two have the same hash under the recorded tweak. -/
theorem SM_DT_TCR_isCollision_eq_true_iff :
    SM_DT_TCR_IsCollision prob pk qsChal (j, m) = true ↔
      ∃ t mj, qsChal[j]? = some (t, mj) ∧ m ≠ mj ∧
        prob.th.eval pk t m = prob.th.eval pk t mj := by
  unfold SM_DT_TCR_IsCollision
  cases h : qsChal[j]? with
  | none => simp
  | some q => obtain ⟨t, mj⟩ := q; simp

end IsCollision

/-! ## Basic properties and conventions -/

variable [DecidableEq Tweak] {prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y} {pk : PkSeed}
  {t : Tweak} {m : M} {qsChal : List (Tweak × M)} {twsColl : List Tweak}

/-- A query with a tweak fresh to both histories, below the target cap, is answered with the hash
and appended to the end of the challenge history. -/
theorem SM_DT_TCR_challengeOracle_run_of_fresh (hlen : qsChal.length < prob.numTargets)
    (hfresh : TweakFresh Prod.fst qsChal twsColl t) :
    (SM_DT_TCR_challengeOracle prob pk (t, m)).run (qsChal, twsColl) =
      pure (some (prob.th.eval pk t m), (qsChal ++ [(t, m)], twsColl)) := by
  simp [SM_DT_TCR_challengeOracle_apply, Nat.not_le.mpr hlen, hfresh]

/-- A query reusing a tweak already in the challenge history is rejected, and the state is
unchanged. -/
theorem SM_DT_TCR_challengeOracle_run_of_reused (m' : M) (hmem : (t, m') ∈ qsChal) :
    (SM_DT_TCR_challengeOracle prob pk (t, m)).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  have hres : TweakReserved Prod.fst qsChal t := ⟨(t, m'), hmem, rfl⟩
  simp [SM_DT_TCR_challengeOracle_apply, TweakFresh, hres]

/-- A query at the target cap is rejected, and the state is unchanged. -/
theorem SM_DT_TCR_challengeOracle_run_of_full (hlen : prob.numTargets ≤ qsChal.length) :
    (SM_DT_TCR_challengeOracle prob pk (t, m)).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  simp [SM_DT_TCR_challengeOracle_apply, hlen]

/-- A query at a tweak already spent on the collection oracle is rejected, and the state is
unchanged. This is the half of the two tweak sets' disjointness that the challenge oracle enforces;
`collectionOracle_run_of_challenge_clash` is the other. -/
theorem SM_DT_TCR_challengeOracle_run_of_collection_clash (hmem : t ∈ twsColl) :
    (SM_DT_TCR_challengeOracle prob pk (t, m)).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  simp [SM_DT_TCR_challengeOracle_apply, TweakFresh, hmem]

/-! ## Registering a list of targets -/

/-- A challenge query, run through the game's oracles, is the challenge oracle. -/
theorem SM_DT_TCR_oracles_run_challenge (q : Tweak × M) (s : SM_DT_TCR_State Tweak M) :
    (simulateQ (SM_DT_TCR_oracles prob pk)
      (liftM ((unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y + collectionSpec prob.thColl)).query
        (.inr (.inl q))))).run s =
      (SM_DT_TCR_challengeOracle prob pk q).run s := by
  rw [SM_DT_TCR_oracles, QueryImpl.simulateQ_add_query_right, QueryImpl.add_apply_inl]

/-- A sampling program lifted to the game's oracle interface runs as itself and leaves the game
state unchanged. -/
theorem SM_DT_TCR_oracles_run_liftComp {α : Type} (oa : ProbComp α)
    (s : SM_DT_TCR_State Tweak M) :
    (simulateQ (SM_DT_TCR_oracles prob pk) (liftComp oa _)).run s = (fun a => (a, s)) <$> oa := by
  rw [SM_DT_TCR_oracles, QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget,
    simulateQ_ofLift_eq_self]
  simp

/-- Ask the challenge oracle for each target of a list in order, and return the answers. If a
query is refused the result is `none`. -/
def SM_DT_TCR_registerTargets (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y) :
    List (Tweak × M) → OracleComp
      (unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y + collectionSpec prob.thColl))
      (Option (List Y))
  | [] => pure (some [])
  | q :: qs => do
      let answer ← liftM ((unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y +
        collectionSpec prob.thColl)).query (.inr (.inl q)))
      match answer with
      | none => pure none
      | some y => do
          let rest ← SM_DT_TCR_registerTargets prob qs
          pure (rest.map (y :: ·))

/-- Registering a list of targets with distinct fresh tweaks that fits below the target cap:
every query is accepted and answered with its hash, and the targets are appended to the challenge
history in order. -/
theorem SM_DT_TCR_registerTargets_run_of_fresh (qs : List (Tweak × M))
    (hnodup : (qs.map Prod.fst).Nodup)
    (hfresh : ∀ q ∈ qs, TweakFresh Prod.fst qsChal twsColl q.1)
    (hcap : qsChal.length + qs.length ≤ prob.numTargets) :
    (simulateQ (SM_DT_TCR_oracles prob pk) (SM_DT_TCR_registerTargets prob qs)).run
        (qsChal, twsColl) =
      pure (some (qs.map fun q => prob.th.eval pk q.1 q.2), (qsChal ++ qs, twsColl)) := by
  induction qs generalizing qsChal with
  | nil => simp [SM_DT_TCR_registerTargets]
  | cons q qs ih =>
    obtain ⟨t, m⟩ := q
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hlen : qsChal.length < prob.numTargets := by
      simp only [List.length_cons] at hcap
      omega
    have hfresh' : ∀ q' ∈ qs, TweakFresh Prod.fst (qsChal ++ [(t, m)]) twsColl q'.1 := by
      intro q' hq'
      obtain ⟨hres, hcoll⟩ := hfresh q' (List.mem_cons_of_mem _ hq')
      refine ⟨?_, hcoll⟩
      rw [not_tweakReserved_iff] at hres ⊢
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hres e he
      · rw [List.mem_singleton.mp he]
        intro heq
        have hmem : q'.1 ∈ qs.map Prod.fst := List.mem_map_of_mem hq'
        exact hnodup.1 ((show t = q'.1 from heq) ▸ hmem)
    have hcap' : (qsChal ++ [(t, m)]).length + qs.length ≤ prob.numTargets := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hcap ⊢
      omega
    simp only [SM_DT_TCR_registerTargets, simulateQ_bind, StateT.run_bind]
    rw [SM_DT_TCR_oracles_run_challenge,
      SM_DT_TCR_challengeOracle_run_of_fresh hlen (hfresh (t, m) (List.mem_cons_self ..))]
    simp only [pure_bind, simulateQ_bind, StateT.run_bind, ih hnodup.2 hfresh' hcap']
    simp

/-! ## Registering a program over the hash

`SM_DT_TCR_registerTargets` asks the challenge oracle for a list of targets fixed in advance. A
reduction that computes its key material through the challenge oracle makes adaptive queries
instead: each hash input is built from earlier answers. Such a computation is a program over the
hash oracle `(Tweak × M) →ₒ Y`. `OracleComp.OptionalAnswer.program` turns it into a program over
the challenge oracle that stops at the first refusal, and `SM_DT_TCR_registerProgram` is that
program on the game's interface. `SM_DT_TCR_registerProgram_run_of_fresh` describes its run
through the run of the program against the hash itself (`TweakableHash.evalImpl`) and its query
log (`OracleComp.runLog`). -/

section register

variable {α : Type}

/-- The tweakable hash at a seed, as the deterministic handler of the hash oracle. -/
@[reducible] def evalImpl (th : TweakableHash PkSeed Tweak M Y) (pk : PkSeed) :
    QueryImpl ((Tweak × M) →ₒ Y) Id :=
  .ofFn fun q => th.eval pk q.1 q.2

/-- A program over the challenge oracle, lifted to the game's interface and run through the
game's oracles, runs against the challenge oracle. -/
theorem SM_DT_TCR_oracles_run_liftComp_challenge
    (p : OracleComp (SM_DT_TCR_challengeSpec Tweak M Y) α) (s : SM_DT_TCR_State Tweak M) :
    (simulateQ (SM_DT_TCR_oracles prob pk)
      (liftComp (liftComp p (SM_DT_TCR_challengeSpec Tweak M Y + collectionSpec prob.thColl))
        (unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y + collectionSpec prob.thColl)))).run s =
      (simulateQ (SM_DT_TCR_challengeOracle prob pk) p).run s := by
  rw [SM_DT_TCR_oracles, QueryImpl.simulateQ_add_liftComp_right,
    QueryImpl.simulateQ_add_liftComp_left]

/-- A program over the hash oracle, with every query sent to the challenge oracle of the game.
The result is `none` from the first refused query on. -/
def SM_DT_TCR_registerProgram (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y)
    (prog : OracleComp ((Tweak × M) →ₒ Y) α) :
    OracleComp (unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y + collectionSpec prob.thColl))
      (Option α) :=
  liftComp (liftComp (OracleComp.OptionalAnswer.program prog)
    (SM_DT_TCR_challengeSpec Tweak M Y + collectionSpec prob.thColl)) _

/-- A program over the hash oracle, run against the challenge oracle from the state
`(qsChal, twsColl)`. Let `qs` be the queries it makes against the hash itself. If their tweaks are
distinct and fresh for both histories, and they fit below the target cap, then every query is
accepted: the run returns the value the program has against the hash, and appends `qs` to the
challenge history. -/
theorem SM_DT_TCR_challengeOracle_run_program_of_fresh (prog : OracleComp ((Tweak × M) →ₒ Y) α)
    {qs : List (Tweak × M)}
    (hqs : (OracleComp.runLog (prob.th.evalImpl pk) prog).map (·.1) = qs)
    (hnodup : (qs.map Prod.fst).Nodup)
    (hfresh : ∀ q ∈ qs, TweakFresh Prod.fst qsChal twsColl q.1)
    (hcap : qsChal.length + qs.length ≤ prob.numTargets) :
    (simulateQ (SM_DT_TCR_challengeOracle prob pk)
        (OracleComp.OptionalAnswer.program prog)).run (qsChal, twsColl) =
      pure (some (evalWithAnswerFn (prob.th.evalImpl pk) prog), (qsChal ++ qs, twsColl)) := by
  induction prog using OracleComp.inductionOn generalizing qsChal qs with
  | pure x =>
    obtain rfl : qs = [] := by simpa using hqs.symm
    simp [OracleComp.OptionalAnswer.program_pure]
  | query_bind q oa ih =>
    obtain ⟨t, m⟩ := q
    rw [OracleComp.runLog_query_bind, List.map_cons] at hqs
    subst hqs
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hlen : qsChal.length < prob.numTargets := by
      simp only [List.length_cons] at hcap
      omega
    have hfresh' : ∀ q' ∈ (OracleComp.runLog (prob.th.evalImpl pk)
        (oa (prob.th.evalImpl pk (t, m)))).map (·.1),
        TweakFresh Prod.fst (qsChal ++ [(t, m)]) twsColl q'.1 := by
      intro q' hq'
      obtain ⟨hres, hcoll⟩ := hfresh q' (List.mem_cons_of_mem _ hq')
      refine ⟨?_, hcoll⟩
      rw [not_tweakReserved_iff] at hres ⊢
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hres e he
      · rw [List.mem_singleton.mp he]
        intro heq
        have hmem : q'.1 ∈ ((OracleComp.runLog (prob.th.evalImpl pk)
            (oa (prob.th.evalImpl pk (t, m)))).map (·.1)).map Prod.fst :=
          List.mem_map_of_mem hq'
        exact hnodup.1 ((show t = q'.1 from heq) ▸ hmem)
    have hcap' : (qsChal ++ [(t, m)]).length + ((OracleComp.runLog (prob.th.evalImpl pk)
        (oa (prob.th.evalImpl pk (t, m)))).map (·.1)).length ≤ prob.numTargets := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hcap ⊢
      omega
    rw [OracleComp.OptionalAnswer.program_query_bind, simulateQ_bind, StateT.run_bind,
      simulateQ_spec_query,
      SM_DT_TCR_challengeOracle_run_of_fresh hlen (hfresh _ List.mem_cons_self), pure_bind,
      evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query]
    simpa using ih _ rfl hnodup.2 hfresh' hcap'

/-- `SM_DT_TCR_challengeOracle_run_program_of_fresh` through the game's oracles: the registered
program returns the value the program has against the hash and appends its queries to the
challenge history. -/
theorem SM_DT_TCR_registerProgram_run_of_fresh (prog : OracleComp ((Tweak × M) →ₒ Y) α)
    {qs : List (Tweak × M)}
    (hqs : (OracleComp.runLog (prob.th.evalImpl pk) prog).map (·.1) = qs)
    (hnodup : (qs.map Prod.fst).Nodup)
    (hfresh : ∀ q ∈ qs, TweakFresh Prod.fst qsChal twsColl q.1)
    (hcap : qsChal.length + qs.length ≤ prob.numTargets) :
    (simulateQ (SM_DT_TCR_oracles prob pk) (SM_DT_TCR_registerProgram prob prog)).run
        (qsChal, twsColl) =
      pure (some (evalWithAnswerFn (prob.th.evalImpl pk) prog), (qsChal ++ qs, twsColl)) := by
  rw [SM_DT_TCR_registerProgram, SM_DT_TCR_oracles_run_liftComp_challenge,
    SM_DT_TCR_challengeOracle_run_program_of_fresh prog hqs hnodup hfresh hcap]

end register

end TweakableHash
