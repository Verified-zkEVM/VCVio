/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Matthias Meijers
-/

module

public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.SMDTTCR

/-!
# End-to-end canaries for SM-DT-TCR and the collection oracle

The pins in `HardnessAssumptions/TweakableHash/` stop at an oracle's `run`; these run the whole
game, winning condition included, on a collapsing tweakable hash where every pair of messages
collides. What is being measured is therefore the bookkeeping, not the hash: which queries the
oracles accept, in what order the challenge history records them, and which index the winning
condition then reads.

`oracle_separation_canary` checks both directions of the security-critical tweak-separation rule. A
collection query at an existing challenge tweak must return `none`; the adversary branches on that
rejection, so forgetting the check turns its toy collision into a loss. In the other order, a
challenge query at a tweak already spent on the collection oracle is rejected and leaves no target
to forge against.

The remaining canaries are chosen so that each one is the sole canary whose verdict changes under
one specific weakening of the oracles: prepending rather than appending an accepted target, dropping
the target cap, dropping the challenge-history tweak check, and reading an index the challenge
history does not have. A canary that merely restates an oracle pin would not separate those.

`win_coin` pins that the target-selection phase can sample. A reduction that simulates a signer
needs coins before the seed is revealed, so `SM_DT_TCR_Adversary.choose` runs against a `unifSpec`
summand; this canary stops elaborating if that summand goes away.
-/

@[expose] public section

open OracleComp OracleSpec TweakableHash

namespace SMDTTCRTest

/-! ## A collapsing tweakable hash

A one-element seed type keeps `seedGen` deterministic, and a constant `eval` makes every message a
collision, so a canary that loses can only be losing on the tweak discipline or the index lookup. -/

inductive Seed
  | only

instance : Unique Seed where
  default := .only
  uniq x := by cases x; rfl

@[simp] lemma uniformSample_seed : ($ᵗ Seed : ProbComp Seed) = pure .only := rfl

def hash : TweakableHash Seed Bool Bool Bool where
  seedGen := $ᵗ Seed
  eval _ _ _ := false

def collection : TweakableHashCollection Unit Seed Bool Bool where
  Msg _ := Bool
  eval _ _ _ _ := false

def problem : SM_DT_TCR_Problem Unit Seed Bool Bool Bool where
  th := hash
  thColl := collection
  numTargets := 1

/-- The same problem at a cap of two, for the canaries that need a second accepted target. -/
def problemTwo : SM_DT_TCR_Problem Unit Seed Bool Bool Bool :=
  { problem with numTargets := 2 }

@[simp] lemma problem_seedGen : problem.th.seedGen = pure .only := rfl

@[simp] lemma problem_eval (pk : Seed) (tweak message : Bool) :
    problem.th.eval pk tweak message = false := rfl

@[simp] lemma problemTwo_th : problemTwo.th = problem.th := rfl

/-! ## Queries

The two caps share one collection, so a single spec abbreviation serves adversaries against either
problem. -/

abbrev Specs := unifSpec + (SM_DT_TCR_challengeSpec Bool Bool Bool + collectionSpec problem.thColl)

/-- Query the challenge oracle on `(tweak, message)`. -/
def challenge (tweak message : Bool) : OracleComp Specs (Option Bool) :=
  liftM (Specs.query (.inr (.inl (tweak, message))))

/-- Query the collection oracle on its sole member at `(tweak, message)`. -/
def collectionQuery (tweak : Bool) (message : problem.thColl.Msg ()) :
    OracleComp Specs (Option Bool) :=
  liftM (Specs.query (.inr (.inr ⟨(), tweak, message⟩)))

/-- Draw a private coin, without the public seed. -/
def coin : OracleComp Specs (Fin 2) := liftM (Specs.query (.inl 1))

/-! ## Adversaries -/

/-- Place one target, then collide with it. -/
def challengeOnly : SM_DT_TCR_Adversary problem where
  State := Unit
  choose := do
    let _ ← challenge false false
    return ()
  forge _ _ := pure (0, true)

/-- Challenge first, then touch the same tweak through the collection oracle, carrying that
oracle's answer into the second phase. Forging `true` collides and `false` does not, so the game's
verdict reports whether the collection query was rejected. -/
def challengeThenCollection : SM_DT_TCR_Adversary problem where
  State := Option Bool
  choose := do
    let _ ← challenge false false
    collectionQuery false false
  forge answer _ := match answer with
    | none => pure (0, true)
    | some _ => pure (0, false)

/-- Spend the tweak on the collection oracle before challenging at it. -/
def collectionThenChallenge : SM_DT_TCR_Adversary problem where
  State := Unit
  choose := do
    let _ ← collectionQuery false false
    let _ ← challenge false false
    return ()
  forge _ _ := pure (0, true)

/-- Two challenge queries at distinct tweaks against a cap of one, forging at the second. -/
def overCap : SM_DT_TCR_Adversary problem where
  State := Unit
  choose := do
    let _ ← challenge true false
    let _ ← challenge false false
    return ()
  forge _ _ := pure (1, true)

/-- Two challenge queries at the *same* tweak with different messages, below the cap, forging
against the second. -/
def reusedTweak : SM_DT_TCR_Adversary problemTwo where
  State := Unit
  choose := do
    let _ ← challenge true false
    let _ ← challenge true true
    return ()
  forge _ _ := pure (1, false)

/-- Two targets whose messages differ, forging the second one's own message at index `1`. Colliding
with a message requires differing from it, so this loses exactly when index `1` holds the *second*
target. -/
def order : SM_DT_TCR_Adversary problemTwo where
  State := Unit
  choose := do
    let _ ← challenge true false
    let _ ← challenge false true
    return ()
  forge _ _ := pure (1, true)

/-- Place one target and forge against an index the challenge history does not have. -/
def outOfRange : SM_DT_TCR_Adversary problem where
  State := Unit
  choose := do
    let _ ← challenge true false
    return ()
  forge _ _ := pure (5, true)

/-- Flip a coin during target selection, carry it into the second phase, and collide. -/
def coinFlip : SM_DT_TCR_Adversary problem where
  State := Fin 2
  choose := do
    let b ← coin
    let _ ← challenge true false
    return b
  forge _ _ := pure (0, true)

/-! ## Transcripts

One equation per adversary, fixing both the answers it receives and the histories it leaves. -/

private lemma run_challengeOnly :
    (simulateQ (SM_DT_TCR_oracles problem .only) challengeOnly.choose).run ([], []) =
      pure ((), ([(false, false)], [])) := by
  rfl

private lemma run_challengeThenCollection :
    (simulateQ (SM_DT_TCR_oracles problem .only) challengeThenCollection.choose).run ([], []) =
      pure (none, ([(false, false)], [])) := by
  rfl

private lemma run_collectionThenChallenge :
    (simulateQ (SM_DT_TCR_oracles problem .only) collectionThenChallenge.choose).run ([], []) =
      pure ((), ([], [false])) := by
  rfl

private lemma run_overCap :
    (simulateQ (SM_DT_TCR_oracles problem .only) overCap.choose).run ([], []) =
      pure ((), ([(true, false)], [])) := by
  rfl

private lemma run_reusedTweak :
    (simulateQ (SM_DT_TCR_oracles problemTwo .only) reusedTweak.choose).run ([], []) =
      pure ((), ([(true, false)], [])) := by
  rfl

private lemma run_order :
    (simulateQ (SM_DT_TCR_oracles problemTwo .only) order.choose).run ([], []) =
      pure ((), ([(true, false), (false, true)], [])) := by
  rfl

private lemma run_outOfRange :
    (simulateQ (SM_DT_TCR_oracles problem .only) outOfRange.choose).run ([], []) =
      pure ((), ([(true, false)], [])) := by
  rfl

private lemma run_coinFlip :
    (simulateQ (SM_DT_TCR_oracles problem .only) coinFlip.choose).run ([], []) =
      (do let b ← (liftM (unifSpec.query 1) : ProbComp (Fin 2));
          pure (b, ([(true, false)], []))) := by
  rfl

/-! ## Verdicts -/

/-- Both query orders enforce challenge/collection tweak separation. -/
theorem oracle_separation_canary :
    SM_DT_TCR_Experiment challengeOnly = pure true ∧
      SM_DT_TCR_Experiment challengeThenCollection = pure true ∧
      SM_DT_TCR_Experiment collectionThenChallenge = pure false := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [SM_DT_TCR_Experiment, problem_seedGen, pure_bind]
    rw [run_challengeOnly]
    simp [challengeOnly, problem_eval, SM_DT_TCR_IsCollision]
  · simp only [SM_DT_TCR_Experiment, problem_seedGen, pure_bind]
    rw [run_challengeThenCollection]
    simp [challengeThenCollection, problem_eval, SM_DT_TCR_IsCollision]
  · simp only [SM_DT_TCR_Experiment, problem_seedGen, pure_bind]
    rw [run_collectionThenChallenge]
    rfl

/-- A challenge query past the target cap is rejected, so the second target never exists. -/
theorem lose_overCap : SM_DT_TCR_Experiment overCap = pure false := by
  simp only [SM_DT_TCR_Experiment, problem_seedGen, pure_bind]
  rw [run_overCap]
  simp [overCap, problem_eval, SM_DT_TCR_IsCollision]

/-- A second challenge query at a tweak already in the challenge history is rejected even below the
cap, so no second target exists to forge against. -/
theorem lose_reusedTweak : SM_DT_TCR_Experiment reusedTweak = pure false := by
  simp only [SM_DT_TCR_Experiment, problemTwo_th, problem_seedGen, pure_bind]
  rw [run_reusedTweak]
  simp [reusedTweak, problem_eval, SM_DT_TCR_IsCollision]

/-- Accepted targets are appended, so index `1` holds the second one and forging its own message
fails to differ from it. -/
theorem lose_order : SM_DT_TCR_Experiment order = pure false := by
  simp only [SM_DT_TCR_Experiment, problemTwo_th, problem_seedGen, pure_bind]
  rw [run_order]
  simp [order, problem_eval, SM_DT_TCR_IsCollision]

/-- An index outside the challenge history loses. -/
theorem lose_outOfRange : SM_DT_TCR_Experiment outOfRange = pure false := by
  simp only [SM_DT_TCR_Experiment, problem_seedGen, pure_bind]
  rw [run_outOfRange]
  simp [outOfRange, problem_eval, SM_DT_TCR_IsCollision]

/-- The coin drawn during target selection is threaded through to the result, and the collision
wins on either draw. -/
theorem win_coin :
    SM_DT_TCR_Experiment coinFlip =
      (liftM (unifSpec.query 1) : ProbComp (Fin 2)) >>= fun _ => pure true := by
  simp only [SM_DT_TCR_Experiment, problem_seedGen, pure_bind]
  rw [run_coinFlip]
  simp [coinFlip, problem_eval, SM_DT_TCR_IsCollision]

/-! ## Registering a list of targets

`SM_DT_TCR_registerTargets` asks for each target in order. Two targets with distinct tweaks under
a cap of two are both accepted and recorded in order. Under a cap of one the second is refused, so
the result is `none` and only the first is recorded; the same happens when the second target
repeats the first one's tweak. -/

/-- Two distinct tweaks under a cap of two: both answered, recorded in order. -/
example :
    (simulateQ (SM_DT_TCR_oracles problemTwo Seed.only)
      (SM_DT_TCR_registerTargets problemTwo [(true, false), (false, true)])).run ([], []) =
      pure (some [false, false], ([(true, false), (false, true)], [])) :=
  SM_DT_TCR_registerTargets_run_of_fresh (prob := problemTwo) _ (by decide)
    (by simp [TweakFresh, TweakReserved]) (by decide)

/-- The same list under a cap of one: the second query is refused, the result is `none`, and
only the first target is recorded. -/
example :
    (simulateQ (SM_DT_TCR_oracles problem Seed.only)
      (SM_DT_TCR_registerTargets problem [(true, false), (false, true)])).run ([], []) =
      pure (none, ([(true, false)], [])) := by
  simp only [SM_DT_TCR_registerTargets, simulateQ_bind, StateT.run_bind,
    SM_DT_TCR_oracles_run_challenge]
  rw [SM_DT_TCR_challengeOracle_run_of_fresh (by decide) (by simp [TweakFresh, TweakReserved])]
  simp only [pure_bind, simulateQ_bind, StateT.run_bind, SM_DT_TCR_oracles_run_challenge]
  rw [SM_DT_TCR_challengeOracle_run_of_full (by decide)]
  simp

/-- A repeated tweak under a cap of two: the second query is refused and the result is `none`. -/
example :
    (simulateQ (SM_DT_TCR_oracles problemTwo Seed.only)
      (SM_DT_TCR_registerTargets problemTwo [(true, false), (true, true)])).run ([], []) =
      pure (none, ([(true, false)], [])) := by
  simp only [SM_DT_TCR_registerTargets, simulateQ_bind, StateT.run_bind,
    SM_DT_TCR_oracles_run_challenge]
  rw [SM_DT_TCR_challengeOracle_run_of_fresh (by decide) (by simp [TweakFresh, TweakReserved])]
  simp only [pure_bind, simulateQ_bind, StateT.run_bind, SM_DT_TCR_oracles_run_challenge]
  rw [SM_DT_TCR_challengeOracle_run_of_reused false (by simp)]
  simp

/-- A lifted coin flip runs through the game's oracles as itself and leaves the state alone. -/
example (state : SM_DT_TCR_State Bool Bool) :
    (simulateQ (SM_DT_TCR_oracles problem Seed.only)
      (liftComp ($ᵗ Bool : ProbComp Bool) _)).run state = (fun b => (b, state)) <$> ($ᵗ Bool) :=
  SM_DT_TCR_oracles_run_liftComp _ state

/-! ## Registering a program over the hash oracle

`chained` asks for the hash of `(false, true)` and then for the hash at tweak `true` of the answer,
so its second target is not known before the first answer. `xorHash` makes that visible: the second
target is `(true, true)` because the first answer is `true`. Under a cap of two the registration
returns the value the hash gives and records both targets. A query is refused, and the result is
`none`, when the history already holds its tweak, when the cap is reached, when its tweak was spent
on the collection oracle, and at the second query of `repeated`, which reuses the tweak `false`. -/

/-- A hash whose value depends on its input: the exclusive or of tweak and message. -/
def xorHash : TweakableHash Seed Bool Bool Bool where
  seedGen := $ᵗ Seed
  eval _ tweak message := tweak != message

/-- The stand-alone problem of `xorHash` at a cap of `n` targets. -/
def xorProblem (n : ℕ) : SM_DT_TCR_Problem Empty Seed Bool Bool Bool :=
  .standalone xorHash n

/-- Hash `(false, true)`, then hash the answer under the tweak `true`. -/
def chained : OracleComp ((Bool × Bool) →ₒ Bool) Bool := do
  let y ← liftM (((Bool × Bool) →ₒ Bool).query (false, true))
  liftM (((Bool × Bool) →ₒ Bool).query (true, y))

/-- Hash `(false, true)`, then hash the answer under the same tweak. -/
def repeated : OracleComp ((Bool × Bool) →ₒ Bool) Bool := do
  let y ← liftM (((Bool × Bool) →ₒ Bool).query (false, true))
  liftM (((Bool × Bool) →ₒ Bool).query (false, y))

/-- Hash `(true, false)`. -/
def single : OracleComp ((Bool × Bool) →ₒ Bool) Bool :=
  liftM (((Bool × Bool) →ₒ Bool).query (true, false))

/-- Against the hash itself, `chained` makes two queries, the second one carrying the first
answer, and returns `false`. -/
lemma runLog_chained (n : ℕ) :
    (OracleComp.runLog ((xorProblem n).th.evalImpl Seed.only) chained).map (·.1) =
      [(false, true), (true, true)] := by
  simp [chained, xorProblem, xorHash, SM_DT_TCR_Problem.standalone]

lemma evalWithAnswerFn_chained (n : ℕ) :
    evalWithAnswerFn ((xorProblem n).th.evalImpl Seed.only) chained = false := by
  simp [chained, xorProblem, xorHash, SM_DT_TCR_Problem.standalone]

/-- Under a cap of two, registering `chained` returns the same value and records both targets:
the cap is reached exactly. -/
example :
    (simulateQ (SM_DT_TCR_oracles (xorProblem 2) Seed.only)
      (SM_DT_TCR_registerProgram (xorProblem 2) chained)).run ([], []) =
      pure (some false, ([(false, true), (true, true)], [])) := by
  rw [SM_DT_TCR_registerProgram_run_of_fresh chained (runLog_chained 2) (by decide)
    (by simp [TweakFresh, TweakReserved]) (by decide), evalWithAnswerFn_chained]
  rfl

/-- From a history that holds a target at the tweak `false`, and with a collection history at
another tweak, `single` is accepted and appended. -/
example :
    (simulateQ (SM_DT_TCR_oracles (xorProblem 2) Seed.only)
      (SM_DT_TCR_registerProgram (xorProblem 2) single)).run ([(false, false)], [false]) =
      pure (some true, ([(false, false), (true, false)], [false])) := by
  rw [SM_DT_TCR_registerProgram_run_of_fresh single (qs := [(true, false)]) (by simp [single])
    (by decide) (by simp [TweakFresh, TweakReserved]) (by decide)]
  simp [single, xorProblem, xorHash, SM_DT_TCR_Problem.standalone]

/-- A program without queries returns its value and leaves the state alone, even at a cap of
zero. -/
example (tws : List Bool) :
    (simulateQ (SM_DT_TCR_oracles (xorProblem 0) Seed.only)
      (SM_DT_TCR_registerProgram (xorProblem 0)
        (pure true : OracleComp ((Bool × Bool) →ₒ Bool) Bool))).run ([], tws) =
      pure (some true, ([], tws)) := by
  rw [SM_DT_TCR_registerProgram_run_of_fresh _ (qs := []) (by simp) (by simp) (by simp)
    (by simp)]
  rfl

/-- From a history that already holds a target at the tweak `false`, the first query of `chained`
is refused and nothing is recorded. -/
example :
    (simulateQ (SM_DT_TCR_challengeOracle (xorProblem 3) Seed.only)
      (OracleComp.OptionalAnswer.program chained)).run ([(false, false)], []) =
      pure (none, ([(false, false)], [])) := by
  rw [chained, OracleComp.OptionalAnswer.program_query_bind, simulateQ_bind, StateT.run_bind,
    simulateQ_spec_query, SM_DT_TCR_challengeOracle_run_of_reused false (by simp)]
  simp

/-- A tweak spent on the collection oracle is refused. -/
example :
    (simulateQ (SM_DT_TCR_challengeOracle (xorProblem 2) Seed.only)
      (OracleComp.OptionalAnswer.program chained)).run ([], [false]) =
      pure (none, ([], [false])) := by
  rw [chained, OracleComp.OptionalAnswer.program_query_bind, simulateQ_bind, StateT.run_bind,
    simulateQ_spec_query, SM_DT_TCR_challengeOracle_run_of_collection_clash (by simp)]
  simp

/-- Under a cap of one the second query of `chained` is refused: the result is `none` and only the
first target is recorded. -/
example :
    (simulateQ (SM_DT_TCR_challengeOracle (xorProblem 1) Seed.only)
      (OracleComp.OptionalAnswer.program chained)).run ([], []) =
      pure (none, ([(false, true)], [])) := by
  rw [chained, OracleComp.OptionalAnswer.program_query_bind, simulateQ_bind, StateT.run_bind,
    simulateQ_spec_query,
    SM_DT_TCR_challengeOracle_run_of_fresh (by decide) (by simp [TweakFresh, TweakReserved])]
  simp only [pure_bind]
  rw [← bind_pure (liftM _), OracleComp.OptionalAnswer.program_query_bind, simulateQ_bind,
    StateT.run_bind, simulateQ_spec_query, SM_DT_TCR_challengeOracle_run_of_full (by decide)]
  simp

/-- `repeated` reuses a tweak, so its second query is refused even under a cap of two. -/
example :
    (simulateQ (SM_DT_TCR_challengeOracle (xorProblem 2) Seed.only)
      (OracleComp.OptionalAnswer.program repeated)).run ([], []) =
      pure (none, ([(false, true)], [])) := by
  rw [repeated, OracleComp.OptionalAnswer.program_query_bind, simulateQ_bind, StateT.run_bind,
    simulateQ_spec_query,
    SM_DT_TCR_challengeOracle_run_of_fresh (by decide) (by simp [TweakFresh, TweakReserved])]
  simp only [pure_bind]
  rw [← bind_pure (liftM _), OracleComp.OptionalAnswer.program_query_bind, simulateQ_bind,
    StateT.run_bind, simulateQ_spec_query,
    SM_DT_TCR_challengeOracle_run_of_reused true (by simp)]
  simp

/-! ## The winning condition

`SM_DT_TCR_IsCollision` reads the named slot of the challenge history. Under the collapsing `hash`
a different message at a recorded slot wins, the recorded message itself loses, and so does an
index past the history or into the empty one. With two recorded targets the verdict depends on the
slot named. Under `xorHash` two messages collide only when they are equal, so no output wins. -/

example : SM_DT_TCR_IsCollision problemTwo Seed.only [(true, false)] (0, true) = true := by
  decide

example : SM_DT_TCR_IsCollision problemTwo Seed.only [(true, false)] (0, false) = false := by
  decide

example : SM_DT_TCR_IsCollision problemTwo Seed.only [(true, false)] (1, true) = false := by
  decide

example : SM_DT_TCR_IsCollision problemTwo Seed.only [] (0, true) = false := by
  decide

/-- The message `true` collides with the first target and replays the second. -/
example :
    SM_DT_TCR_IsCollision problemTwo Seed.only [(true, false), (false, true)] (0, true) = true ∧
      SM_DT_TCR_IsCollision problemTwo Seed.only [(true, false), (false, true)] (1, true) =
        false := by
  decide

example (out : ℕ × Bool) :
    SM_DT_TCR_IsCollision (xorProblem 2) Seed.only [(true, false)] out = false := by
  obtain ⟨_ | j, m⟩ := out <;> cases m <;> simp [SM_DT_TCR_IsCollision, xorProblem, xorHash,
    SM_DT_TCR_Problem.standalone]

/-- The condition as an equivalence: the first target is the only slot `true` can win at. -/
example (j : ℕ) :
    SM_DT_TCR_IsCollision problemTwo Seed.only [(true, false), (false, true)] (j, true) = true ↔
      j = 0 := by
  rw [SM_DT_TCR_isCollision_eq_true_iff]
  constructor
  · rintro ⟨t, mj, hj, hne, -⟩
    match j, hj with
    | 0, _ => rfl
    | 1, hj => exact absurd (Prod.mk.inj (Option.some.inj hj)).2 hne
  · rintro rfl
    exact ⟨true, false, rfl, by decide, rfl⟩

/-- The arms of the winning condition, at the collapsing hash. -/
example : SM_DT_TCR_IsCollision problemTwo Seed.only [(true, false)] (0, true) = true :=
  SM_DT_TCR_isCollision_of_collision (t := true) (mj := false) rfl (by decide) rfl

/-- A collision of the hash whose first input is the recorded target wins with its second. -/
example : SM_DT_TCR_IsCollision problemTwo Seed.only [(true, false)] (0, true) = true :=
  SM_DT_TCR_isCollision_of_isCollision (c := ⟨true, false, true⟩) rfl (by decide)

example : SM_DT_TCR_IsCollision problemTwo Seed.only [(true, false)] (0, false) = false :=
  SM_DT_TCR_isCollision_of_replay (t := true) rfl

example : SM_DT_TCR_IsCollision problemTwo Seed.only [(true, false)] (4, true) = false :=
  SM_DT_TCR_isCollision_of_length_le (by decide)

end SMDTTCRTest
