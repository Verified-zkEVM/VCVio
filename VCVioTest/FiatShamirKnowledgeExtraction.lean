/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.FiatShamir.Sigma.LoggedExtraction
public import VCVio.CryptoFoundations.FiatShamir.Sigma.ReprogramExtraction
meta import VCVio.CryptoFoundations.FiatShamir.Sigma.ReprogramExtraction

/-!
# Fiat–Shamir final-query and replay-cost boundaries

The verifier in this fixture accepts independently of its challenge. A final query is still
needed to put a zero-query prover's proof into the forkable log. An adaptive prover makes that
final query either a cache hit or a fresh request, depending on its first answer.

The extraction by reprogramming one random-oracle entry (`FiatShamir.reprogramTranscripts`) finds
two accepting transcripts with distinct challenges for `noQuery`, finds one transcript at `k = 0`,
and never succeeds at `k = 3`, above the two challenges. For `adaptive`, a first answer `false`
at `((), false)` makes that entry the proof's own index, so reprogramming it changes the
commitment and the rerun aborts.
-/

public section

open OracleComp OracleSpec FiatShamir

namespace FiatShamirKnowledgeExtractionTest

/-- An always-valid relation with a challenge-independent verifier. -/
@[expose]
def protocol : SigmaProtocol ProbComp Unit Unit Bool Unit Bool Unit (fun _ _ => true) where
  commit _ _ := pure (false, ())
  respond _ _ _ _ := pure ()
  verify _ _ _ _ := true
  sim _ := pure false
  extract _ _ _ _ := pure ()

/-- Deterministic generation of the fixture's sole instance and witness. -/
@[expose]
def relation : GenerableRelation Unit Unit (fun _ _ => true) where
  gen := pure ((), ())
  gen_sound _ _ _ := rfl

/-- A proof emitted without consulting the random oracle. -/
@[expose]
def noQuery : KnowledgeProver Unit Bool Bool Unit Unit :=
  fun _ _ => pure (false, ())

/-- The first hash answer chooses the final proof's commitment. -/
@[expose]
def adaptive : KnowledgeProver Unit Bool Bool Unit Unit :=
  fun _ _ => do
    let reply ← HasQuery.query (spec := Unit × Bool →ₒ Bool) ((), false)
    pure (reply, ())

/-- Fixed replies for inspecting structural executions of the wrapped oracle. -/
@[expose]
def answers (reply : Bool) : QueryImpl (Fork.wrappedSpec Bool) Id :=
  QueryImpl.ofFn (fun n : ℕ => (0 : Fin (n + 1))) + QueryImpl.ofFn (fun _ : Unit => reply)

theorem noQuery_bound : nmaHashQueryBound Unit (noQuery () ()) 0 :=
  isQueryBoundP_pure _ _ _

theorem adaptive_bound : nmaHashQueryBound Unit (adaptive () ()) 1 := by
  change IsQueryBoundP
    ((liftM ((unifSpec + (Unit × Bool →ₒ Bool)).query (.inr ((), false))) :
      OracleComp (unifSpec + (Unit × Bool →ₒ Bool)) Bool) >>= fun reply => pure (reply, ())) _ 1
  simp

example : nmaHashQueryBound Unit
    ((proverWithFinalQuery protocol relation Unit noQuery ()).main ()) 1 :=
  proverWithFinalQuery_hash_bound protocol relation Unit noQuery () () 0 noQuery_bound

example : IsQueryBoundP
    (nmaForkExtract protocol relation Unit
      (proverWithFinalQuery protocol relation Unit noQuery ()) 0 ()) (· = .inr ()) 2 :=
  knowledgeExtractor_challenge_bound protocol relation Unit noQuery () () 0 noQuery_bound

example : IsQueryBoundP
    (nmaForkExtract protocol relation Unit
      (proverWithFinalQuery protocol relation Unit adaptive ()) 1 ()) (· = .inr ()) 4 :=
  knowledgeExtractor_challenge_bound protocol relation Unit adaptive () () 1
    adaptive_bound

example : evalWithAnswerFn (answers false)
    ((fun t => t.queryLog.length) <$>
      Fork.runTrace protocol relation Unit (proverWithFinalQuery protocol relation Unit noQuery ())
        ()) = 1 := rfl

example : evalWithAnswerFn (answers false)
    ((fun t => t.queryLog.length) <$>
      Fork.runTrace protocol relation Unit (proverWithFinalQuery protocol relation Unit adaptive ())
        ()) = 1 := rfl

example : evalWithAnswerFn (answers true)
    ((fun t => t.queryLog.length) <$>
      Fork.runTrace protocol relation Unit (proverWithFinalQuery protocol relation Unit adaptive ())
        ()) = 2 := rfl

example : evalWithAnswerFn (answers false)
    ((fun t => (Fork.forkPoint _ _ _ Unit 0 t).isSome) <$>
      Fork.runTrace protocol relation Unit (proverWithFinalQuery protocol relation Unit noQuery ())
        ()) = true := rfl

example :
    let acc := knowledgeAcceptance protocol relation Unit noQuery () ()
    acc * (acc / (0 + 1 : ENNReal) - challengeSpaceInv Bool) ≤
      Pr{let w ← knowledgeExtractor protocol relation Unit noQuery () 0 ()}[(fun _ _ => true) () w =
        true] := by
  simpa only [Nat.cast_zero] using knowledgeExtractor_success protocol relation Unit
    (by intro x pc c₁ c₂ p₁ p₂ hne hv₁ hv₂ w hw; rfl)
    noQuery () () 0 noQuery_bound

/-! ## Replaying the managed oracle from a log -/

example : IsQueryBoundP
    (loggedNmaForkExtract protocol relation Unit
      (proverWithFinalQuery protocol relation Unit adaptive ()) 1 ()) (· = .inr ()) 4 :=
  loggedKnowledgeExtractor_challenge_bound protocol relation Unit adaptive () () 1 adaptive_bound

example : loggedKnowledgeExtractor protocol relation Unit noQuery () 0 =
    knowledgeExtractor protocol relation Unit noQuery () 0 :=
  loggedKnowledgeExtractor_eq_knowledgeExtractor protocol relation Unit noQuery () 0

attribute [local implicit_reducible] nmaForkBudget

/-- Script the live challenges and inspect both projected leaves and any unused answers. -/
private noncomputable def runLogged (xs : List Bool) :=
  let x := Fork.runTrace protocol relation Unit
    (proverWithFinalQuery protocol relation Unit adaptive ()) ()
  let s : (Fork.wrappedSpec Bool).toPFunctor.Supply := fun
    | .inl _ => []
    | .inr () => xs
  (PFunctor.Supply.run (loggedFork (extractionView Unit 1 <$> x)
    (nmaForkBudget 1) (.inr ()) ExtractionView.selected) s).map fun r =>
    (r.1.map fun (a, b) => (a.selected, b.selected, a.target, b.target, a.challenge, b.challenge),
     r.2 (.inr ()))

-- A fresh final query selects the second miss. Replay consumes no live answer for the first.
example : runLogged [true, false, true] =
    some (some (some 1, some 1, ((), true), ((), true), some false, some true), []) := by
  simp only [runLogged, loggedFork_eq_forkByTrace]
  rfl

-- A cache hit selects the first miss. On replay the changed commitment needs another query.
example : runLogged [false, true] = none := by
  simp only [runLogged, loggedFork_eq_forkByTrace]
  rfl

example : runLogged [false, true, false] = some (none, []) := by
  simp only [runLogged, loggedFork_eq_forkByTrace]
  rfl

-- The collision path also runs the second prover to completion.
example : runLogged [false, false, true] = some (none, [true]) := by
  simp only [runLogged, loggedFork_eq_forkByTrace]
  rfl

/-! ## Reprogramming -/

/-- The outcomes of the reprogramming search, in the order of its coins: the commitment and the
transcripts found, and the number of prover runs. -/
def reprogramCheck : IO Unit := do
  let two := Rewinding.samplerOutcomes (reprogramTranscripts protocol Unit 2 noQuery () ())
  unless two = [(some (false, [(true, ()), (false, ())]), 2),
      (some (false, [(false, ()), (true, ())]), 2)] do
    throw <| IO.userError s!"reprogramTranscripts: unexpected outcomes at k = 2: {two}"
  let zero := Rewinding.samplerOutcomes (reprogramTranscripts protocol Unit 0 noQuery () ())
  unless zero = [(some (false, [(true, ())]), 1), (some (false, [(false, ())]), 1)] do
    throw <| IO.userError s!"reprogramTranscripts: unexpected outcomes at k = 0: {zero}"
  let three := Rewinding.samplerOutcomes (reprogramTranscripts protocol Unit 3 noQuery () ())
  unless three = [(none, 2), (none, 2)] do
    throw <| IO.userError s!"reprogramTranscripts: unexpected outcomes at k = 3: {three}"
  let adapt := Rewinding.samplerOutcomes (reprogramTranscripts protocol Unit 2 adaptive () ())
  unless adapt = [(some (true, [(true, ()), (false, ())]), 2),
      (some (true, [(false, ()), (true, ())]), 2), (none, 2), (none, 2)] do
    throw <| IO.userError s!"reprogramTranscripts: unexpected outcomes for adaptive: {adapt}"

run_cmd liftM reprogramCheck

-- A rejected selection still consumes its first path; it does not replay a second one.
example : contextFork (pure () : OracleComp coinSpec Unit)
    (fun _ => 0) () (fun _ => none) = pure none := rfl

end FiatShamirKnowledgeExtractionTest
