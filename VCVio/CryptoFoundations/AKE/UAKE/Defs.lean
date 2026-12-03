/-
Copyright (c) 2026 Galois Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Hamlin
-/

module
public import VCVio.CryptoFoundations.AKE.UAKE.Party
public import VCVio.CryptoFoundations.AKE.UAKE.Transcript
public import VCVio.CryptoFoundations.SecExp.Measure
public import VCVio.OracleComp.ProbCompLift
public import VCVio.CryptoFoundations.AKE.UAKE.Runtime

/-!
# UAKE Core Definitions

This file defines a Unilaterally Authenticated Key Exchange (UAKE) scheme from
Dodis and Fiore 2017 (https://eprint.iacr.org/2017/109.pdf). A UAKE scheme is a
possibly interactive scheme between two parties: A keyed party T, and an
unkeyed party U. The security game measures key indistinguishability and authentication
of T to U (but not vice-versa). Defining a scheme does not establish either property.

NOTE: The UAKE security game assumes that a scheme is well-formed: namely that
when run honestly, it transfers exactly `Scheme.rounds` messages, that both
parties produce outputs only once the protocol is complete, and that party T
speaks last. We capture the round-count and output constraints via the
`Scheme.WellFormed` predicate, but not the T-speaks-last convention.

`Scheme.Admissible` additionally requires coherent runtime semantics, correctness, and
honest completion with accepted keys. The raw experiments and scores are also defined for
inadmissible schemes so that malformed or insecure examples can be analyzed. Conditional
correctness alone permits both parties always to reject.

Model simplifications
* **Rejected protocol messages:** DF'17 does not talk about what happens when a
  protocol message is rejected, but it seems necessary to model this in real
  protocols. We allow protocol messages to be rejected, in which case we a)
  drop the message from the transcript and b) continue the session. Other
  choices would be to record the message and either halt the session (which
  prevents the adversary from retrying) or continue (allowing the adversary to
  win by injecting a rejected dummy message that prevents transcript matching).
* **WLOG protocol assumptions:** DF'17 assumes (explicitly) that T speaks last.
  We do not enforce this in our model. However, since the ping-pong predicate
  depends on the parity of `Scheme.rounds` to determine who should speak first,
  a protocol with a correct value of `rounds` (ensured by `Scheme.WellFormed`)
  where T does *not* speak last is trivially insecure (assuming U ever accepts
  in an honest run).
* **No 1-round protocols:** Our model can represent only ≥2-round protocols,
  since a party's init function has no variant to indicate that it is done at
  that stage. However, note that DF'17 also do not consider UAKE protocols with
  fewer than 2 rounds.
* Like DF'17, the UAKE definition here does *not* model corruption of long-term
  secrets, so neither KCI nor forward secrecy is modeled.
-/

public section

open OracleSpec OracleComp

namespace AKE.UAKE

variable {K UK TK W : Type} {m : Type → Type}

/-- A UAKE scheme with a fixed number of rounds. The keyed (authenticated) party
  is T; the unkeyed (unauthenticated) party is U. -/
structure Scheme (m : Type → Type) (K UK TK W : Type) where
  /-- The total number of protocol messages sent (not round trips) in an honest
    execution of the protocol, which we assume to be fixed for a given
    protocol. This is not enforced structurally but is captured by the
    `Scheme.WellFormed` predicate below. We use this field in conjunction with
    the "T speaks last" convention of DF'17 to determine the first speaker in
    the ping-pong predicates used in the security game. -/
  rounds : ℕ
  /-- Create the initial key material used by U and T. In the security game,
    this is called just once by the challenger (as opposed to T's init
    function, which is called each time a new party instance is spun up by the
    adversary), so the parameters it creates are long term and global. -/
  setup : m (UK × TK)
  /-- Unkeyed (unauthenticated) party -/
  U : Party m UK W (Option K)
  /-- Keyed (authenticated) party -/
  T : Party m TK W (Option K)

/-- The UAKE correctness experiment (Def. 7). The parties' keys are sampled
  using the setup routine, then both parties are run honestly to completion.
  The protocol is correct if both (honest) parties output the same key (or
  either party outputs ⊥). -/
@[expose] def CorrectExp [DecidableEq K] [Monad m] (proto : Scheme m K UK TK W) : m Bool := do
  let (uk, tk) ← proto.setup
  let (uOut, tOut, _) ← proto.U.runHonest proto.T uk tk (proto.rounds + 1)
  return decide (uOut.join = none ∨ tOut.join = none ∨ uOut.join = tOut.join)

/-- True if the correctness experiment always returns true. -/
@[expose] def PerfectlyCorrect [DecidableEq K] [Monad m] (proto : Scheme m K UK TK W)
    (runtime : ProbCompRuntime m) : Prop :=
  runtime.evalDist (CorrectExp proto) {true} = 1

/-- Test whether an honest run returns an accepted key at both parties. -/
@[expose] def HonestCompletionExp [Monad m] (proto : Scheme m K UK TK W) : m Bool := do
  let (uk, tk) ← proto.setup
  let (uOut, tOut, _) ← proto.U.runHonest proto.T uk tk (proto.rounds + 1)
  return uOut.join.isSome && tOut.join.isSome

/-- Honest execution completes with two accepted keys and no missing runtime mass. -/
@[expose] def Scheme.HonestlyCompletes [Monad m] (proto : Scheme m K UK TK W)
    (runtime : ProbCompRuntime m) : Prop :=
  runtime.evalDist (HonestCompletionExp proto) {true} = 1

/-- True if
  1. both parties output iff the protocol run is complete, and
  2. an honest run of the protocol transfers exactly `rounds` messages.

  This does *not* enforce the WLOG T-speaks-last convention from DF'17. -/
@[expose] def Scheme.WellFormed [Monad m] [MonadAttach m]
    (proto : Scheme m K UK TK W) : Prop :=
  proto.U.OutputsOnlyAtCompletion ∧ proto.T.OutputsOnlyAtCompletion ∧
    ∀ uk tk, (uk, tk) ∈ support proto.setup →
      ∀ uOut tOut ms, (uOut, tOut, ms) ∈
          support (proto.U.runHonest proto.T uk tk (proto.rounds + 1)) →
        ms.length = proto.rounds

/-- The structural protocol, honest execution, and probabilistic runtime satisfy the
admission conditions for interpreting the UAKE security game. -/
@[expose] def Scheme.Admissible [DecidableEq K] [Monad m] [MonadAttach m]
    [EvalDistSemantics m] (proto : Scheme m K UK TK W) (runtime : ProbCompRuntime m) : Prop :=
  RuntimeCoherent runtime ∧ proto.WellFormed ∧ PerfectlyCorrect proto runtime ∧
    proto.HonestlyCompletes runtime

/-- The state of a single copy of the T oracle state in the UAKE security
  experiment. -/
structure TSession (proto : Scheme m K UK TK W) where
  /-- T's state -/
  state : proto.T.State
  /-- The transcript for this session -/
  transcript : Transcript W
  /-- The final key output by T for this session:
    * none: Session has not yet completed, assuming a well-formed party
      who satisfies `Party.OutputsOnlyAtCompletion`
    * some none: Session completed with T outputing ⊥
    * some (some k): Session completed with T outputing k -/
  key : Option (Option K)
  /-- Whether the key for this session has been revealed to the adversary
    through a reveal query -/
  revealed : Bool

/-- Challenge environment for the UAKE security experiment -/
structure Env (proto : Scheme m K UK TK W) where
  /-- The global clock, incremented once for each message sent by a party -/
  clock : ℕ
  /-- The challenge session -/
  challenge : Session proto.U.State W
  /-- Whether the challenge session has completed -/
  challengeDone : Bool
  /-- List of sessions the adversary has opened with copies of T -/
  tSessions : List (TSession proto)

/-- Adversary's oracle operations for UAKE security experiment -/
inductive Op (W : Type) where
  /-- Start a new session. Returns the new session id and the initial protocol
    message (or ⊥ if T is not the first speaker). -/
  | openT : Op W
  /-- Increment an existing session with a given message. Returns the next
    protocol message. -/
  | stepT : ℕ → W → Op W
  /-- Reveal the key for this session. This is a no-op until the session is
    complete. -/
  | revealT : ℕ → Op W
  /-- Increment the challenge session (created up front) -/
  | stepChallenge : W → Op W

/-- Response types for the session, message, and key-reveal operations. -/
@[expose] def oracleSpec (K W : Type) : OracleSpec (Op W)
  | .openT => ℕ × Option W
  | .stepT _ _ => W ⊕ Unit
  | .revealT _ => Option K
  | .stepChallenge _ => W ⊕ Unit

/-- Logic for the UAKE experiment's `Op` queries: the T-session and
  challenge-session oracles. -/
@[expose, simps] def opImpl [Monad m] (proto : Scheme m K UK TK W) (tk : TK) :
    QueryImpl (oracleSpec K W) (StateT (Env proto) m) where
  toFun op :=
    match op with
    | .openT => do
        let r ← (proto.T.init tk : m _)
        let env ← get
        let (tr, c') := recordOpt ⟨[]⟩ r.opening env.clock
        let sid := env.tSessions.length
        let t0 : TSession proto := ⟨r.state, tr, none, false⟩
        set { env with clock := c', tSessions := env.tSessions ++ [t0] }
        pure (sid, r.opening)
    | .stepT sid w => do
        let env ← get
        match env.tSessions[sid]? with
        | none => pure (.inr ())
        | some t =>
          match t.key with
          | some _ => pure (.inr ())
          | none => do
            match ← (proto.T.step t.state w : m _) with
            | .reject => pure (.inr ())
            | .acceptAndSend st' w' done =>
                let (tr1, c1) := recordOne t.transcript w env.clock
                let (tr2, c2) := recordOne tr1 w' c1
                let key ← if done then (proto.T.output st' : m _) else pure none
                let t' : TSession proto := ⟨st', tr2, key, t.revealed⟩
                set { env with clock := c2, tSessions := env.tSessions.set sid t' }
                pure (.inl w')
            | .complete st' =>
                let (tr1, c1) := recordOne t.transcript w env.clock
                let key ← (proto.T.output st' : m _)
                let t' : TSession proto := ⟨st', tr1, key, t.revealed⟩
                set { env with clock := c1, tSessions := env.tSessions.set sid t' }
                pure (.inr ())
    | .revealT sid => do
        let env ← get
        match env.tSessions[sid]? with
        | none => pure none
        | some t =>
          match t.key with
          | none => pure none
          | some key =>
            set { env with tSessions := env.tSessions.set sid { t with revealed := true } }
            pure key
    | .stepChallenge w => do
        let env ← get
        if env.challengeDone then pure (.inr ())
        else do
            match ← (proto.U.step env.challenge.state w : m _) with
            | .reject => pure (.inr ())
            | .acceptAndSend st' w' done =>
                let (tr1, c1) := recordOne env.challenge.transcript w env.clock
                let (tr2, c2) := recordOne tr1 w' c1
                set { env with clock := c2, challenge := ⟨st', tr2⟩, challengeDone := done }
                pure (.inl w')
            | .complete st' =>
                let (tr1, c1) := recordOne env.challenge.transcript w env.clock
                set { env with clock := c1, challenge := ⟨st', tr1⟩, challengeDone := true }
                pure (.inr ())

/-- Full oracle for the UAKE experiment. `unifSpec` queries (the adversary's
  coin flips) are forwarded to the ambient monad; the remaining queries are
  handled by `opImpl`. -/
@[expose] def oracleImpl [Monad m] (lift : ProbCompLift m) (proto : Scheme m K UK TK W) (tk : TK) :
    QueryImpl (unifSpec + oracleSpec K W) (StateT (Env proto) m) :=
  let unifImpl : QueryImpl unifSpec (StateT (Env proto) m) := ⟨fun q =>
    liftM (lift.liftProbComp ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) q))⟩
  unifImpl + opImpl proto tk

/-- An adversary in the UAKE security game -/
structure Adversary (proto : Scheme m K UK TK W) where
  /-- Private state retained across the challenge-key delivery. -/
  State : Type
  /-- Interact with the challenge party and any number of keyed-party sessions. -/
  challenge : UK → Option W → OracleComp (unifSpec + oracleSpec K W) State
  /-- Guess the hidden bit after receiving the candidate session key. -/
  post : State → Option K → OracleComp (unifSpec + oracleSpec K W) Bool

/-- Challenge output and the transcript snapshot taken before key delivery. -/
structure ChallengeResult (proto : Scheme m K UK TK W) where
  /-- Accepted challenge key, or `none` for rejection or incompletion. -/
  K0 : Option K
  /-- Challenge-session transcript. -/
  challengeTr : Transcript W
  /-- Keyed-party transcripts at the end of the challenge phase. -/
  oracleTrs : List (Transcript W)

/-- Run the adversary's challenge phase and retain its state and all keyed-party sessions. -/
@[expose] def challengeSession [Monad m] (lift : ProbCompLift m)
    {proto : Scheme m K UK TK W} (A : Adversary proto) (uk : UK) (tk : TK) :
    m (ChallengeResult proto × (A.State × Env proto × TK)) := do
  let u0 ← proto.U.init uk
  let (tr0, c0) := recordOpt ⟨[]⟩ u0.opening 0
  let init : Env proto := ⟨c0, ⟨u0.state, tr0⟩, false, []⟩
  let (st, env) ← (simulateQ (oracleImpl lift proto tk) (A.challenge uk u0.opening)).run init
  let k0 ← (proto.U.output env.challenge.state : m _)
  pure (⟨k0.join, env.challenge.transcript, env.tSessions.map (·.transcript)⟩,
    (st, env, tk))

/-- True if an oracle session matches challenge transcript, meaning that the
  adversary is trivial: It simply relayed the oracle session in the challenge. -/
@[expose] def isPingPong [DecidableEq W] {proto : Scheme m K UK TK W}
    (cr : ChallengeResult proto) : Bool :=
  pingPong (proto.rounds % 2 == 1) cr.oracleTrs cr.challengeTr

/-- True if the challenge transcript is ping-pong and a session whose transcript
  matches has been revealed to the adversary through a reveal query. -/
@[expose] def fullPingPong [DecidableEq W] {proto : Scheme m K UK TK W}
    (tSessions : List (TSession proto)) (cr : ChallengeResult proto) : Bool :=
  pingPong (proto.rounds % 2 == 1)
    ((tSessions.filter (·.revealed)).map (·.transcript)) cr.challengeTr

/-- Final stage in the security experiment:
  1. Pick between `Kb = K1` (if `b = true`) or `Kb = K0` (otherwise)
  2. Finalize the challenge oracle so the adversary can't continue the
     challenge session by setting `env.challengeDone = true`
  3. Give the adversary Kb (and continued oracle access to copies of T) and let
     it make a guess b'
  4. Declare the adversary a winner if b' = b and the challenge session is not
     full ping-pong (in which case it wins w.p. 1/2) -/
@[expose] def finalize [DecidableEq W] [Monad m] (lift : ProbCompLift m)
    {proto : Scheme m K UK TK W} (A : Adversary proto)
    (st : A.State × Env proto × TK) (cr : ChallengeResult proto) (b : Bool) (K1 : Option K) :
    m Bool := do
  let (aSt, env, tk) := st
  let Kb := if b then K1 else cr.K0
  let env := { env with challengeDone := true }
  let (b', env') ← (simulateQ (oracleImpl lift proto tk) (A.post aSt Kb)).run env
  if fullPingPong env'.tSessions cr then lift.liftProbComp ($ᵗ Bool) else pure (b' == b)

/-- The security experiment from Sec. 3 of DF'17:
  1. Run setup
  2. Choose a uniform challenge bit `b`
  3. Run A with oracle access to copies of T and the challenge session
  4. Declare the adversary a winner if it did *not* relay the challenge session
     and the challenge key is not ⊥
  5. Run finalize, either with `K0 = K1 = ⊥` if the challenge key was ⊥, or on
     the challenge key K0 and a uniformly chosen K1 -/
@[expose] def Exp [SampleableType K] [DecidableEq W] [Monad m] (lift : ProbCompLift m)
    {proto : Scheme m K UK TK W} (A : Adversary proto) : m Bool := do
  let (uk, tk) ← proto.setup
  let b ← lift.liftProbComp ($ᵗ Bool)
  let (cr, st) ← challengeSession lift A uk tk
  if cr.K0.isNone then
    let K1 := none
    finalize lift A st cr b K1
  else if !isPingPong cr then
    return true
  else
    let K1 ← some <$> lift.liftProbComp ($ᵗ K)
    finalize lift A st cr b K1

/-- An adversary's advantage in the UAKE security experiment as expressed in
  Def. 8 of DF'17. This allows theorems about UAKE to be expressed exactly as
  they are in the paper. Note however, that the UAKE game in the paper is total
  (`Pr{let x ← ...}[x = true] + Pr{let x ← ...}[x = false] = 1`), since aborts in functions
  comprising a UAKE scheme are not considered. For example, `Scheme.setup`
  could abort if the `m` monad allows for this, inflating the adversary's
  advantage with no substantive attack. For a more meaningful security notion
  in the presence of aborts, we define `UAKE.boolBiasAdvantage`, below. -/
@[expose] noncomputable def advantage [SampleableType K] [DecidableEq W] [Monad m]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m)
    (A : Adversary proto) : ℝ :=
  |(runtime.evalDist (Exp runtime.toProbCompLift A) {true}).toReal - 1 / 2|

/-- An adversary's advantage in the UAKE game, expressed using the standard
  `boolBiasAdvantage` idiom. This does not correspond to the advantage defined
  in Def. 8 of DF'17 (unless the monad and runtime underlying `UAKE.Scheme` is
  total), but it allows expressing UAKE security in cases where the security
  experiment could abort. -/
@[expose] noncomputable def boolBiasAdvantage [SampleableType K] [DecidableEq W] [Monad m]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m)
    (A : Adversary proto) : ℝ :=
  (runtime.evalDist (Exp runtime.toProbCompLift A)).boolBias.toReal

/-- The canonical UAKE experiment has full successful-output mass. -/
instance instIsProbabilityMeasureExp [SampleableType K] [DecidableEq W]
    {proto : Scheme ProbComp K UK TK W}
    (A : Adversary proto) :
    MeasureTheory.IsProbabilityMeasure (ProbCompRuntime.probComp.evalDist
      (Exp ProbCompRuntime.probComp.toProbCompLift A)) := by
  rw [ProbCompRuntime.probComp_evalDist]
  infer_instance

/-- When the UAKE experiment has full successful-output mass, `UAKE.boolBiasAdvantage` is
  exactly twice `UAKE.advantage`. -/
lemma boolBiasAdvantage_eq_two_mul_advantage [SampleableType K] [DecidableEq W] [Monad m]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m) (A : Adversary proto)
    [MeasureTheory.IsProbabilityMeasure (runtime.evalDist (Exp runtime.toProbCompLift A))] :
    boolBiasAdvantage runtime A = 2 * advantage runtime A := by
  unfold boolBiasAdvantage advantage
  rw [MeasureTheory.Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure,
    ENNReal.toReal_mul, ENNReal.absDiff_toReal (MeasureTheory.measure_ne_top _ _) (by simp)]
  simp [one_div, ENNReal.toReal_inv]

end AKE.UAKE
