/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.MeasureTVDist.Basic
public import VCVio.EvalDist.EvalDistEq
public import VCVio.CryptoFoundations.IdenSchemeWithAbort

/-!
# Challenge-Verify Protocols and Sigma Protocols

This file defines three-move public-coin protocols and their standard properties: completeness,
special soundness and honest-verifier zero-knowledge (HVZK). In such a protocol the prover sends a
commitment, the verifier answers with a uniformly drawn challenge, the prover sends a response,
and the verifier accepts or rejects deterministically. A Σ-protocol is such a protocol together
with a simulator and a witness extractor. The Fiat-Shamir transform (`FiatShamir`) and the
Fischlin transform (`Fischlin`) turn a Σ-protocol into a signature scheme.

`ChallengeVerifyProtocol` is the interaction alone. It carries no extraction or simulation data
and suits code that only runs the protocol. `SigmaProtocol` extends it with the fields `sim` and
`extract`. Properties of the interaction (`PerfectlyComplete`, `HVZK`, `PerfectHVZK`,
`UniqueResponses` and the transcript distribution `realTranscript`) are stated on
`ChallengeVerifyProtocol` and apply to a `SigmaProtocol` through its parent projection.
`SpeciallySound` is stated on `SigmaProtocol`, since it is a property of `extract`.

## Main definitions

* `ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel`: the commit, respond and
  verify algorithms of a three-move protocol for the relation `rel`, run in the monad `m`.
* `SigmaProtocol`: a `ChallengeVerifyProtocol` with a commitment simulator `sim` and a witness
  extractor `extract`.
* `ChallengeVerifyProtocol.PerfectlyComplete`: for every pair `(x, w)` with `rel x w` and every
  challenge, the honest run accepts with probability `1`.
* `SigmaProtocol.SpeciallySound`: from two accepting transcripts with the same commitment and
  distinct challenges, `extract` returns only valid witnesses.
* `SigmaProtocol.TranscriptsSpeciallySoundAt`: `k`-special soundness for an extractor reading a
  list of transcripts; `SigmaProtocol.pairExtract` reads two of them with `extract`.
* `ChallengeVerifyProtocol.realTranscript`: the honest transcript with a uniform challenge.
* `ChallengeVerifyProtocol.HVZK`, `ChallengeVerifyProtocol.PerfectHVZK`: the honest transcript
  is within total variation distance `ζ_zk` of, or equal in distribution to, the output of a
  simulator that sees only the statement.
* `ChallengeVerifyProtocol.UniqueResponses`: each statement, commitment and challenge has at
  most one accepting response.
* `ChallengeVerifyProtocol.toIdenSchemeWithAbort`: a protocol over `ProbComp` as an
  identification scheme with aborts that never aborts.

## Main statements

* `SigmaProtocol.transcriptsSpeciallySoundAt_two_of_speciallySoundAt`: special soundness is
  `2`-special soundness of `pairExtract` on lists of transcripts.
* `ChallengeVerifyProtocol.perfectlyComplete_iff_evalDist_uniform_challenge_eq_one`: at
  `m := ProbComp`, perfect completeness for every challenge is equivalent to acceptance with
  probability `1` when the challenge is drawn uniformly.
* `ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero`: perfect HVZK is HVZK with `ζ_zk = 0`.

## Implementation notes

**Bundled extractor.** Damgård's treatment leaves the extractor existentially quantified inside
the special soundness property. This file bundles it as data, which lets the Fischlin transform
and the Fiat-Shamir proofs name and run it. Code that needs neither the extractor nor the
simulator should take a `ChallengeVerifyProtocol`.

**The participants' monad.** Both structures take the monad `m` in which the participants
compute. Taking `m := ProbComp` gives the usual protocol whose only randomness is uniform
sampling. A general `m` also admits provers that query oracles. The probability properties
(`PerfectlyComplete`, `HVZK`, `PerfectHVZK`, `simCommitPredictability`,
`simChalUniformGivenCommit`) are stated with the measure semantics `[EvalDistSemantics m]`.
Lemmas about them add `[LawfulEvalDistSemantics m]`, under which the distribution of a protocol
run decomposes along its binds. `SpeciallySound` is stated with the possible outputs given by
`[MonadAttach m]`. `ProbComp` has all of these structures, and the Fiat-Shamir and Fischlin
developments take `m := ProbComp`.

Since `PerfectlyComplete` quantifies over every challenge, its statement needs no sampling
structure on `m`. At `m := ProbComp` it is equivalent to the form that draws the challenge
uniformly (`perfectlyComplete_iff_evalDist_uniform_challenge_eq_one`). The transcript
`realTranscript`, and with it `HVZK` and `PerfectHVZK`, draws the challenge as
`liftM ($ᵗ Chal)` and needs `[SampleableType Chal] [MonadLiftT ProbComp m]`. At
`m := ProbComp` the lifted draw is the plain uniform sample (`realTranscript_probComp`).

In a general monad these structures are independent of one another, with two consequences:

- Nothing requires the `MonadLiftT ProbComp m` instance to preserve distributions, so the lifted
  challenge need not be uniform under `[EvalDistSemantics m]`, and `HVZK` and `PerfectHVZK` are
  relative to the chosen lift.
- Nothing requires the possible outputs of `[MonadAttach m]` to agree with the outputs of positive
  mass. As a result, `SpeciallySound` and the probability properties need not describe the same
  semantics. For `OracleComp spec` the two agree when every oracle answer has positive mass
  (`mem_support_iff_evalDist_singleton_pos_of_fullSupport`), as it does in `ProbComp`.

**Type parameters.**

- `m`: the monad in which the participants compute
- `Stmt`: statement (public key)
- `Wit`: witness (secret key)
- `Commit`: public commitment
- `PrvState`: private prover state, kept from the commitment to the response
- `Chal`: verifier challenge, drawn uniformly
- `Resp`: prover response
- `rel`: the relation proven by the protocol

**Coercion to `IdenSchemeWithAbort`.** Every `ProbComp`-valued `ChallengeVerifyProtocol` is a
non-aborting `IdenSchemeWithAbort` via `ChallengeVerifyProtocol.toIdenSchemeWithAbort`, which
wraps `respond` with `some`.

## References

* Ivan Damgård, *On Σ-protocols*, lecture notes, Aarhus University.
-/

@[expose] public section

universe u v

open OracleSpec OracleComp

/-- A commit–challenge–response protocol for statements in `Stmt` and witnesses in `Wit`, where
`rel : Stmt → Wit → Bool` is the relation proven by the protocol.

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
random oracle, such as the hash oracle of the Kilian or Fiat-Shamir transforms, must answer
equal inputs equally. It must first be run through a cache (`OracleSpec.cachingOracle`,
`OracleSpec.withCacheOverlay`) before its distribution is taken.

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

/-- A Σ-protocol: a `ChallengeVerifyProtocol` together with a commitment simulator `sim` and
the witness extractor `extract` that special soundness (`SigmaProtocol.SpeciallySound`) is
about. The simulator and the extractor compute in the same monad `m` as the prover.

The extractor is data rather than an existential inside special soundness, which lets proofs
run it: the Fischlin transform and the Fiat-Shamir security proof both do. Code that needs
neither `extract` nor `sim` should take a `ChallengeVerifyProtocol`, which every
`SigmaProtocol` provides through its parent projection. -/
structure SigmaProtocol (m : Type → Type u)
    (Stmt Wit Commit PrvState Chal Resp : Type) (rel : Stmt → Wit → Bool)
    extends ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel where
  /-- Produce a public commitment from the statement alone, without the witness. No property in
  this file uses it: `ChallengeVerifyProtocol.HVZK` takes a full transcript simulator as an
  argument instead. -/
  sim (stmt : Stmt) : m Commit
  /-- Compute a witness from the challenges and responses `(chal₁, resp₁)`, `(chal₂, resp₂)` of
  two accepting transcripts that share a commitment. -/
  extract (chal₁ : Chal) (resp₁ : Resp) (chal₂ : Chal) (resp₂ : Resp) : m Wit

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

namespace SigmaProtocol

variable {m : Type → Type u} [MonadAttach m]
  {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}

section speciallySound

/-- Special soundness at the statement `x`: for every commitment `pc`, distinct challenges
`ω₁ ≠ ω₂` and responses `p₁`, `p₂` such that both transcripts `(pc, ω₁, p₁)` and
`(pc, ω₂, p₂)` verify for `x`, every possible output `w` of `σ.extract ω₁ p₁ ω₂ p₂` satisfies
`rel x w`. -/
def SpeciallySoundAt (σ : SigmaProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (x : Stmt) : Prop :=
  ∀ pc ω₁ ω₂ p₁ p₂, ω₁ ≠ ω₂ →
    σ.verify x pc ω₁ p₁ = true → σ.verify x pc ω₂ p₂ = true →
    ∀ w ∈ support (σ.extract ω₁ p₁ ω₂ p₂), rel x w = true

/-- A Σ-protocol is specially sound if `SpeciallySoundAt` holds for every statement: from any
two accepting transcripts with the same commitment and distinct challenges, the extractor
returns only valid witnesses.

This is a property of the possible outputs given by `[MonadAttach m]`, which in a general monad
need not agree with the outputs of positive mass under a measure semantics on `m`. -/
def SpeciallySound (σ : SigmaProtocol m Stmt Wit Commit PrvState Chal Resp rel) : Prop :=
  ∀ x, SpeciallySoundAt σ x

/-- Special soundness immediately validates any witness returned by the Σ-protocol extractor from
two accepting transcripts with the same statement and commitment and with distinct challenges. -/
theorem extract_sound_of_speciallySoundAt
    (σ : SigmaProtocol m Stmt Wit Commit PrvState Chal Resp rel) {x : Stmt}
    (hss : σ.SpeciallySoundAt x)
    {pc : Commit} {ω₁ ω₂ : Chal} {p₁ p₂ : Resp} (hω : ω₁ ≠ ω₂)
    (hv₁ : σ.verify x pc ω₁ p₁ = true) (hv₂ : σ.verify x pc ω₂ p₂ = true)
    {w : Wit} (hw : w ∈ support (σ.extract ω₁ p₁ ω₂ p₂)) :
    rel x w = true :=
  hss pc ω₁ ω₂ p₁ p₂ hω hv₁ hv₂ w hw

/-- `k`-special soundness at the statement `x` for an extractor reading a list of transcripts:
every possible output of `ext x pc T` is a valid witness when `T` holds `k` transcripts with the
commitment `pc` and pairwise distinct challenges that all verify for `x`. -/
def TranscriptsSpeciallySoundAt (σ : SigmaProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (k : ℕ) (ext : Stmt → Commit → List (Chal × Resp) → m Wit) (x : Stmt) : Prop :=
  ∀ (pc : Commit) (T : List (Chal × Resp)),
    (∀ p ∈ T, σ.verify x pc p.1 p.2 = true) → (T.map Prod.fst).Nodup → T.length = k →
    ∀ w ∈ support (ext x pc T), rel x w = true

/-- The extractor of `σ` on lists of transcripts: `σ.extract` on a list of two transcripts, and
`fb` on any other list. -/
def pairExtract (σ : SigmaProtocol m Stmt Wit Commit PrvState Chal Resp rel) (fb : m Wit) :
    Stmt → Commit → List (Chal × Resp) → m Wit
  | _, _, [p₁, p₂] => σ.extract p₁.1 p₁.2 p₂.1 p₂.2
  | _, _, _ => fb

/-- Special soundness at `x` is `2`-special soundness of `pairExtract` on lists of transcripts. -/
theorem transcriptsSpeciallySoundAt_two_of_speciallySoundAt
    (σ : SigmaProtocol m Stmt Wit Commit PrvState Chal Resp rel) (fb : m Wit) {x : Stmt}
    (h : σ.SpeciallySoundAt x) : σ.TranscriptsSpeciallySoundAt 2 (σ.pairExtract fb) x := by
  intro pc T hT hnd hlen w hw
  match T, hlen with
  | [p₁, p₂], _ =>
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hnd
    exact h pc p₁.1 p₂.1 p₁.2 p₂.2 hnd (hT _ (by simp)) (hT _ (by simp)) w hw

end speciallySound

end SigmaProtocol

namespace ChallengeVerifyProtocol

variable {m : Type → Type u} {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}

section hvzk

open scoped ENNReal

variable [Monad m]

section transcript

variable [SampleableType Chal] [MonadLiftT ProbComp m]

/-- The honest transcript `(commitment, challenge, response)` on statement `x` and witness `w`,
with the verifier's challenge drawn uniformly and lifted into the participants' monad. The lift
is not required to preserve distributions. Outside `ProbComp` the challenge is uniform only if
the chosen `MonadLiftT ProbComp m` makes it so. -/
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

/-- Honest-verifier zero-knowledge with error `ζ_zk`: for every `(x, w)` with `rel x w`, the
honest transcript `σ.realTranscript x w` is within total variation distance `ζ_zk` of the
simulated transcript `simTranscript x`, which sees only the statement. The distance is
`measureETVDist` with the discrete measurable structure on transcripts. The real transcript
draws its challenge through `MonadLiftT ProbComp m`, and the property is relative to that lift.

The `sim` field of `SigmaProtocol` produces only a commitment, and HVZK needs a full transcript
simulator `Stmt → m (Commit × Chal × Resp)`. The property takes that simulator as an argument,
which also makes it available on a bare `ChallengeVerifyProtocol`. -/
def HVZK (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (simTranscript : Stmt → m (Commit × Chal × Resp)) (ζ_zk : ℝ≥0∞) : Prop :=
  ∀ x w, rel x w = true →
    letI : MeasurableSpace (Commit × Chal × Resp) := ⊤
    measureETVDist (σ.realTranscript x w) (simTranscript x) ≤ ζ_zk

/-- Perfect honest-verifier zero-knowledge: for every `(x, w)` with `rel x w`, the honest
transcript `σ.realTranscript x w` is equal in distribution to `simTranscript x`. As with `HVZK`,
this is relative to the chosen `MonadLiftT ProbComp m`. -/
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
def UniqueResponses
    (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel) : Prop :=
  ∀ x pc ω p₁ p₂,
    σ.verify x pc ω p₁ = true → σ.verify x pc ω p₂ = true → p₁ = p₂

end uniqueResponses

section toIdenSchemeWithAbort

/-- Every `ProbComp`-valued `ChallengeVerifyProtocol` can be viewed as a non-aborting
`IdenSchemeWithAbort` by wrapping the response in `some`. -/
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
