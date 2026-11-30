/-
Copyright (c) 2024 Devon Tuma, 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Bolton Bailey
-/
module

public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.MeasureTVDist.Basic
public import VCVio.EvalDist.EvalDistEq
public import VCVio.CryptoFoundations.IdenSchemeWithAbort

/-!
# Challenge-Verify Protocols

`ChallengeVerifyProtocol` is the bare commit–challenge–response interaction: the prover commits,
the verifier replies with a single uniformly drawn challenge, the prover responds, and the
verifier deterministically accepts or rejects. It carries no witness-extraction or simulation
data, so it is the right interface for consumers that only run the protocol. `SigmaProtocol`
(`VCVio.CryptoFoundations.SigmaProtocol`) extends it with a simulator and a witness extractor.

This file states the properties that only concern the interaction:

- completeness: `PerfectlyComplete`;
- honest-verifier zero-knowledge: the transcript distribution `realTranscript`, `HVZK`,
  `PerfectHVZK`, `simCommitPredictability` and `simChalUniformGivenCommit`;
- `UniqueResponses`;
- soundness as an interactive *argument*: `Sound` / `PerfectlySound`, statistical soundness
  against arbitrary provers, obtained by quantifying existentially over the response once the
  challenge has been drawn uniformly;
- special soundness relative to an extractor supplied as a parameter: `SpeciallySoundAt` /
  `SpeciallySound`. When the extractor is bundled as data, use the corresponding
  `SigmaProtocol` properties instead.

`Sound` allows unbounded provers, so it is too strong for protocols whose soundness rests on a
computational or idealized assumption, such as a protocol built from a hash function modelled as a
random oracle; such soundness statements are stated in their own model, against a bounded prover
or with an explicit error term for the assumption.

## The participants' monad

The structure is parameterized by the monad `m` in which the participants compute. Taking
`m := ProbComp` gives the usual protocol whose only randomness is uniform sampling; a general `m`
also admits provers that query oracles. The probability-bearing properties
(`PerfectlyComplete`, `HVZK`, `PerfectHVZK`, `simCommitPredictability`,
`simChalUniformGivenCommit`) are stated against the measure semantics `[EvalDistSemantics m]`.
Lemmas that reason about them add `[LawfulEvalDistSemantics m]`, under which the denotation of a
protocol run decomposes along its binds. The support-bearing property `SpeciallySound` uses the
possible outputs given by `[MonadAttach m]`. `ProbComp` carries all of these structures.

`PerfectlyComplete` quantifies over the verifier's challenge pointwise, so its statement needs no
sampling structure on `m`. At `m := ProbComp` it is equivalent to the sampled form, which draws
the challenge uniformly (`perfectlyComplete_iff_evalDist_uniform_challenge_eq_one`). The
transcript `realTranscript`, and with it `HVZK` and `PerfectHVZK`, draws the challenge as
`liftM ($ᵗ Chal)` and so asks for `[SampleableType Chal] [MonadLiftT ProbComp m]`; at
`m := ProbComp` the lifted draw is the plain uniform sample (`realTranscript_probComp`).
The soundness properties `Sound` and `PerfectlySound` have the challenge as their only
randomness, since the commitment and response are quantified and `verify` is deterministic; they
draw `$ᵗ Chal` in `ProbComp` and need neither a lift into `m` nor a probability semantics on it.

In a general monad these structures are independent of one another, with two consequences:

- Nothing requires the `MonadLiftT ProbComp m` instance to preserve distributions, so the lifted
  challenge need not be uniform under `[EvalDistSemantics m]`, and `HVZK` and `PerfectHVZK` are
  relative to the chosen lift.
- Nothing requires the possible outputs of `[MonadAttach m]` to agree with the outputs of positive
  mass, so `SpeciallySound` and the probability-bearing properties need not describe the same
  semantics. For `OracleComp spec` the two agree when every oracle answer has positive mass
  (`mem_support_iff_evalDist_singleton_pos_of_fullSupport`), as it does in `ProbComp`.

## Type Parameters

- `m`: the monad in which the participants' computations live
- `Stmt`: statement (public key)
- `Wit`: witness (secret key)
- `Commit`: public commitment
- `PrvState`: private prover state (retained between commit and respond)
- `Chal`: verifier challenge (drawn uniformly)
- `Resp`: prover response
- `rel`: the relation proven by the protocol

## Coercion to `IdenSchemeWithAbort`

Every `ProbComp`-valued `ChallengeVerifyProtocol` can be viewed as a non-aborting
`IdenSchemeWithAbort` via `ChallengeVerifyProtocol.toIdenSchemeWithAbort`, which wraps
`respond` with `some`.
-/

public section

universe u v

open OracleSpec OracleComp

/-- A commit–challenge–response protocol for statements in `Stmt` and witnesses in `Wit`, where
`rel : Stmt → Wit → Bool` is the proposition proven by the protocol.

Commitments are split into a public part `Commit` (revealed to the verifier) and a private part
`PrvState` (retained by the prover). The verifier sends a single challenge, drawn uniformly from
`Chal`; since that challenge is its only message, the protocol is public-coin. Prover responses
are in `Resp`, and verification is deterministic.

The prover's computations live in the monad `m`. Taking `m := ProbComp` gives a protocol whose
only randomness is uniform sampling. A general `m` also admits provers that query oracles, with
one semantic caveat: the measure semantics of `OracleComp spec` under
`[OracleSpec.AnswerMeasure spec]` draws a fresh independent answer for every query, so the
probability-bearing properties at a bare oracle monad are meaningful only for oracles whose
intended semantics is an independent answer per query (e.g. genuine sampling oracles). A shared
random oracle — such as the hash oracle of the Kilian or Fiat-Shamir transforms, where equal
inputs must receive equal answers — must first be interpreted through the caching layer
(`OracleSpec.cachingOracle`, `OracleSpec.withCacheOverlay`) before taking its denotation.

This is the interaction alone. A Σ-protocol additionally carries a witness extractor; see
`SigmaProtocol`, which extends this structure. -/
structure ChallengeVerifyProtocol (m : Type → Type u)
    (Stmt Wit Commit PrvState Chal Resp : Type) (rel : Stmt → Wit → Bool) where
  /-- Generate a commitment to prove knowledge of a valid witness. -/
  commit (stmt : Stmt) (wit : Wit) : m (Commit × PrvState)
  /-- Given a previous private state, respond to the challenge. -/
  respond (stmt : Stmt) (wit : Wit) (prvState : PrvState) (chal : Chal) : m Resp
  /-- Deterministic verification: check that the response satisfies the challenge. -/
  verify (stmt : Stmt) (commit : Commit) (chal : Chal) (resp : Resp) : Bool

namespace ChallengeVerifyProtocol

variable {m : Type → Type u} {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}

section complete

/-- A protocol is perfectly complete if, on valid statement-witness pairs, the honest prover
convinces the verifier with probability `1` on every challenge the verifier might send.

Since the verifier's challenge is drawn uniformly, quantifying over the challenge pointwise is
equivalent to drawing it and asking for acceptance probability `1`, but the pointwise form needs
no sampling structure on `m`, and is the shape that consumers such as the Fischlin transform use.
At `m := ProbComp` the equivalence with the sampled form is
`perfectlyComplete_iff_evalDist_uniform_challenge_eq_one`. -/
@[expose]
def PerfectlyComplete [Monad m] [EvalDistSemantics m]
    (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel) : Prop :=
  ∀ x w, rel x w = true → ∀ ω,
    𝒟[do
      let (pc, sc) ← σ.commit x w
      let π ← σ.respond x w sc ω
      return σ.verify x pc ω π] {true} = 1

/-- Sampled-challenge form of `PerfectlyComplete` at `m := ProbComp`: the honest run that draws
its challenge uniformly accepts with probability `1`. -/
theorem PerfectlyComplete.evalDist_uniform_challenge_eq_one [SampleableType Chal]
    {σ : ChallengeVerifyProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel}
    (hc : σ.PerfectlyComplete) {x : Stmt} {w : Wit} (h : rel x w = true) :
    𝒟[do
      let (pc, sc) ← σ.commit x w
      let ω ← $ᵗ Chal
      let π ← σ.respond x w sc ω
      return σ.verify x pc ω π] {true} = 1 := by
  apply (evalDist_apply_setOf_eq_one_iff_forall_mem_support _ (· = true)).mpr
  intro b hb
  simp only [mem_support_bind_iff, mem_support_pure_iff] at hb
  obtain ⟨⟨pc, sc⟩, hpc, ω, -, π, hπ, rfl⟩ := hb
  refine (evalDist_apply_setOf_eq_one_iff_forall_mem_support _ (· = true)).mp (hc x w h ω) _ ?_
  simp only [mem_support_bind_iff, mem_support_pure_iff]
  exact ⟨(pc, sc), hpc, π, hπ, rfl⟩

/-- Converse of `PerfectlyComplete.evalDist_uniform_challenge_eq_one` at `m := ProbComp`: if the
honest run that draws its challenge uniformly accepts with probability `1`, then it accepts with
probability `1` on every individual challenge, since the uniform draw can return every challenge.
Together with the forward direction this gives
`perfectlyComplete_iff_evalDist_uniform_challenge_eq_one`. -/
theorem perfectlyComplete_of_evalDist_uniform_challenge_eq_one [SampleableType Chal]
    {σ : ChallengeVerifyProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel}
    (hc : ∀ x w, rel x w = true →
      𝒟[do
        let (pc, sc) ← σ.commit x w
        let ω ← $ᵗ Chal
        let π ← σ.respond x w sc ω
        return σ.verify x pc ω π] {true} = 1) :
    σ.PerfectlyComplete := by
  intro x w h ω
  apply (evalDist_apply_setOf_eq_one_iff_forall_mem_support _ (· = true)).mpr
  intro b hb
  simp only [mem_support_bind_iff, mem_support_pure_iff] at hb
  obtain ⟨⟨pc, sc⟩, hpc, π, hπ, rfl⟩ := hb
  refine (evalDist_apply_setOf_eq_one_iff_forall_mem_support _ (· = true)).mp (hc x w h) _ ?_
  simp only [mem_support_bind_iff, mem_support_pure_iff]
  exact ⟨(pc, sc), hpc, ω, mem_support_uniformSample Chal, π, hπ, rfl⟩

/-- At `m := ProbComp`, the pointwise-challenge form `PerfectlyComplete` is equivalent to the
sampled form that draws the challenge uniformly and asks for acceptance probability `1`. -/
theorem perfectlyComplete_iff_evalDist_uniform_challenge_eq_one [SampleableType Chal]
    (σ : ChallengeVerifyProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel) :
    σ.PerfectlyComplete ↔ ∀ x w, rel x w = true →
      𝒟[do
        let (pc, sc) ← σ.commit x w
        let ω ← $ᵗ Chal
        let π ← σ.respond x w sc ω
        return σ.verify x pc ω π] {true} = 1 :=
  ⟨fun hc _ _ h => hc.evalDist_uniform_challenge_eq_one h,
    perfectlyComplete_of_evalDist_uniform_challenge_eq_one⟩

end complete

end ChallengeVerifyProtocol

namespace ChallengeVerifyProtocol

variable {m : Type → Type u} {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}

section hvzk

open scoped ENNReal

variable [Monad m]

section transcript

variable [SampleableType Chal] [MonadLiftT ProbComp m]

/-- The honest prover's transcript distribution, with the verifier's challenge drawn uniformly
and lifted into the participants' monad. The lift is not required to preserve distributions, so
outside `ProbComp` the challenge is uniform only if the chosen `MonadLiftT ProbComp m` makes it
so. -/
@[expose]
def realTranscript (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (x : Stmt) (w : Wit) :
    m (Commit × Chal × Resp) := do
  let (pc, sc) ← σ.commit x w
  let ω ← (liftM ($ᵗ Chal) : m Chal)
  let π ← σ.respond x w sc ω
  return (pc, ω, π)

/-- At `m := ProbComp` the lifted challenge draw is the plain uniform sample, so `realTranscript`
is the ordinary Σ-protocol transcript distribution. -/
theorem realTranscript_probComp
    (σ : ChallengeVerifyProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    (x : Stmt) (w : Wit) :
    σ.realTranscript x w = do
      let (pc, sc) ← σ.commit x w
      let ω ← $ᵗ Chal
      let π ← σ.respond x w sc ω
      return (pc, ω, π) := rfl

variable [EvalDistSemantics m]

/-- Honest-verifier zero-knowledge: the real transcript distribution is within total variation
distance `ζ_zk` of the simulated one, measured in the discrete structure on transcripts.

The real transcript is `σ.realTranscript x w`, so the property is relative to the chosen
`MonadLiftT ProbComp m`.
The simulated transcript is produced by `simTranscript` given only the statement `x`.

Note: the `sim` field of `SigmaProtocol` only produces a public commitment. For HVZK we need
a full transcript simulator `Stmt → m (Commit × Chal × Resp)`. We parameterize by this
simulator, which also keeps the property available on a bare `ChallengeVerifyProtocol`. -/
@[expose]
def HVZK (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (simTranscript : Stmt → m (Commit × Chal × Resp)) (ζ_zk : ℝ≥0∞) : Prop :=
  ∀ x w, rel x w = true →
    letI : MeasurableSpace (Commit × Chal × Resp) := ⊤
    measureETVDist (σ.realTranscript x w) (simTranscript x) ≤ ζ_zk

/-- Exact honest-verifier zero-knowledge: the real transcript is equal in distribution to the
simulated one. As with `HVZK`, this is relative to the chosen `MonadLiftT ProbComp m`. -/
@[expose]
def PerfectHVZK (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (simTranscript : Stmt → m (Commit × Chal × Resp)) : Prop :=
  ∀ x w, rel x w = true → σ.realTranscript x w =ᵈ simTranscript x

/-- The perfect HVZK property is equivalent to the approximate HVZK property with `ζ_zk = 0`. -/
@[grind =]
theorem perfectHVZK_iff_hvzk_zero [LawfulMonad m] [LawfulEvalDistSemantics m]
    (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (simTranscript : Stmt → m (Commit × Chal × Resp)) :
    σ.PerfectHVZK simTranscript ↔ σ.HVZK simTranscript 0 := by
  simp only [PerfectHVZK, HVZK, evalDistEq_iff_evalDist_eq, nonpos_iff_eq_zero,
    measureETVDist_eq_zero_iff]

end transcript

variable [EvalDistSemantics m]

/-- The simulator's commitment marginal has predictability at most `β`: no single
commitment value is output with probability exceeding `β`. Equivalently, the commitment
has min-entropy at least `-log₂ β`.

This is a companion assumption to `HVZK` that bounds the collision probability of
programmed cache entries in the Fiat-Shamir CMA-to-NMA reduction. For Schnorr,
`β = 1/|G|` because the commitment `g^r` is uniform over the group.

The `_σ : ChallengeVerifyProtocol …` argument is dummy (the predicate only depends on
`simTranscript` and `β`); it is present to enable field-notation usage like
`σ.simCommitPredictability simTranscript β`. -/
@[expose]
def simCommitPredictability
    (_σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (simTranscript : Stmt → m (Commit × Chal × Resp)) (β : ℝ≥0∞) : Prop :=
  ∀ x : Stmt, ∀ c₀ : Commit, Pr{let t ← simTranscript x}[t.1 = c₀] ≤ β

/-- Conditional uniformity of the simulator's challenge given its commitment, expressed
in product form: for any statement `x` admitting a witness, any commit value `c₀`, and
any challenge value `ch₀`, the joint mass of `(commit, chal) = (c₀, ch₀)` factors as the mass
of `commit = c₀` times `1 / |Chal|`.

This is a strengthening of `simCommitPredictability` (which only bounds the commit
marginal). Where the latter says "no commit value is too likely", `simChalUniformGivenCommit`
says "the challenge is uniform conditional on any commit value", which is exactly the
hypothesis required by `measureETVDist_simulateQ_run_le_prEvent_bad` when bridging the Fiat-Shamir
programming-oracle and no-programming-oracle worlds: cache misses on programmed points
return the simulator's challenge, and the bridge needs that challenge to be marginally
uniform conditional on the simulator's commit (which is what gets compared against the
random oracle's would-be answer).

The product form `P[(c₀, ch₀)] = P[c₀] * 1/|Chal|` avoids conditional-probability
ambiguities when `P[c₀] = 0` and is the most directly-usable shape inside the total-variation
calculation.

The `rel pk sk = true` hypothesis is needed because typical Schnorr-style simulators only
satisfy this when `pk` admits a witness (the proof uses a witness-indexed bijection on the
response variable); for statements outside the relation's image, the simulator's joint may
have any structure. -/
@[expose]
def simChalUniformGivenCommit [Fintype Chal]
    (_σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (simTranscript : Stmt → m (Commit × Chal × Resp)) : Prop :=
  ∀ (pk : Stmt) (sk : Wit), rel pk sk = true →
    ∀ (c₀ : Commit) (ch₀ : Chal),
      Pr{let t ← simTranscript pk}[t.1 = c₀ ∧ t.2.1 = ch₀] =
        Pr{let t ← simTranscript pk}[t.1 = c₀] * (Fintype.card Chal : ℝ≥0∞)⁻¹

end hvzk

section uniqueResponses

/-- A protocol has unique responses if for any statement, commitment, and challenge,
there is at most one valid response. This property is required by the Fischlin transform
and holds for most common Σ-protocols (Schnorr, Guillou-Quisquater, etc.). -/
@[expose]
def UniqueResponses
    (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel) : Prop :=
  ∀ x pc ω p₁ p₂,
    σ.verify x pc ω p₁ = true → σ.verify x pc ω p₂ = true → p₁ = p₂

end uniqueResponses

section toIdenSchemeWithAbort

/-- Every `ProbComp`-valued `ChallengeVerifyProtocol` can be viewed as a non-aborting
`IdenSchemeWithAbort` by wrapping the response in `some`. -/
@[expose]
def toIdenSchemeWithAbort
    (σ : ChallengeVerifyProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel) :
    IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel where
  commit := σ.commit
  respond := fun stmt wit prvState chal => some <$> σ.respond stmt wit prvState chal
  verify := σ.verify

instance : Coe (ChallengeVerifyProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    (IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel) :=
  ⟨toIdenSchemeWithAbort⟩

end toIdenSchemeWithAbort

end ChallengeVerifyProtocol

namespace ChallengeVerifyProtocol

variable {m : Type → Type u} {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}

section sound

open scoped NNReal

variable [SampleableType Chal]

/-- Soundness of a challenge-verify protocol as an interactive argument, against arbitrary — even
computationally unbounded and adaptive — provers: for every statement outside the relation's
language and every adversarially chosen commitment, the probability over the verifier's uniform
challenge that *some* response would be accepted is at most `soundnessError`.

Because the protocol is public-coin and `verify` is deterministic, quantifying existentially over
the response after the challenge is drawn dominates every prover strategy, so no prover model is
needed: whatever computation produces the response, it can do no better than the best response for
the sampled challenge. -/
@[expose]
def Sound (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (soundnessError : ℝ≥0) : Prop :=
  ∀ x : Stmt, (¬ ∃ w : Wit, rel x w) → ∀ pc : Commit,
    Pr{let chal ← $ᵗ Chal}[∃ resp : Resp, σ.verify x pc chal resp = true]
      ≤ soundnessError

/-- A protocol is perfectly sound if it is sound with no error: outside the language, the set of
challenges admitting any accepted response has probability zero. -/
@[expose]
def PerfectlySound (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel) :
    Prop :=
  σ.Sound 0

end sound

section speciallySound

variable [MonadAttach m]

/-- Special soundness at a particular statement, relative to an extractor `extract` that recovers a
witness from two accepting transcripts: given two accepting transcripts with the same commitment but
different challenges, the extracted witness is valid.

The extractor is taken as a parameter rather than being a field of `ChallengeVerifyProtocol`, since
a protocol's interaction (`commit`/`respond`/`verify`) is independent of any particular
witness-extraction strategy. For a protocol that does bundle an extractor, see
`SigmaProtocol.SpeciallySoundAt`. -/
@[expose]
def SpeciallySoundAt (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (extract : Chal → Resp → Chal → Resp → m Wit) (x : Stmt) : Prop :=
  ∀ pc ω₁ ω₂ p₁ p₂, ω₁ ≠ ω₂ →
    σ.verify x pc ω₁ p₁ = true → σ.verify x pc ω₂ p₂ = true →
    ∀ w ∈ support (extract ω₁ p₁ ω₂ p₂), rel x w = true

/-- A protocol is specially sound (relative to `extract`) if `SpeciallySoundAt` holds for all
statements. -/
@[expose]
def SpeciallySound (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (extract : Chal → Resp → Chal → Resp → m Wit) : Prop :=
  ∀ x, SpeciallySoundAt σ extract x

/-- Special soundness immediately validates any witness returned by the extractor from two accepting
transcripts with the same statement and commitment and with distinct challenges. -/
theorem extract_sound_of_speciallySoundAt
    (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    {extract : Chal → Resp → Chal → Resp → m Wit} {x : Stmt}
    (hss : σ.SpeciallySoundAt extract x)
    {pc : Commit} {ω₁ ω₂ : Chal} {p₁ p₂ : Resp} (hω : ω₁ ≠ ω₂)
    (hv₁ : σ.verify x pc ω₁ p₁ = true) (hv₂ : σ.verify x pc ω₂ p₂ = true)
    {w : Wit} (hw : w ∈ support (extract ω₁ p₁ ω₂ p₂)) :
    rel x w = true :=
  hss pc ω₁ ω₂ p₁ p₂ hω hv₁ hv₂ w hw

end speciallySound

end ChallengeVerifyProtocol
