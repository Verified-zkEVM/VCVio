/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.CryptoFoundations.ChallengeVerifyProtocol.Basic

/-!
# Sigma Protocols

`SigmaProtocol` extends the commit–challenge–response interaction `ChallengeVerifyProtocol`
(`VCVio.CryptoFoundations.ChallengeVerifyProtocol.Basic`) with `sim` and `extract` fields,
packaging a Σ-protocol together with the simulator and the witness extractor that special
soundness refers to. Both conventions appear in the literature — Damgård's canonical treatment
leaves the extractor existentially quantified inside the special soundness property, whereas
bundling it as data lets consumers such as the Fischlin transform and the Fiat-Shamir Σ-layer
name and run it. Splitting the two records supports both readings: use `ChallengeVerifyProtocol`
when the extractor is irrelevant, `SigmaProtocol` when it is needed.

Properties that only concern the interaction — `PerfectlyComplete`, `HVZK`, `PerfectHVZK`,
`UniqueResponses`, and the transcript distribution `realTranscript` — are stated on
`ChallengeVerifyProtocol`, and are available on a `SigmaProtocol` through the parent projection.
`SpeciallySound` lives here, on `SigmaProtocol`, since it is the property that consumes
`extract`. It uses the possible outputs given by `[MonadAttach m]`; the conventions for the
participants' monad `m` are those of `VCVio.CryptoFoundations.ChallengeVerifyProtocol.Basic`, and
the Fiat-Shamir and Fischlin developments instantiate `m := ProbComp`.
-/

@[expose] public section

universe u v

open OracleSpec OracleComp

/-- A Σ-protocol: a `ChallengeVerifyProtocol` together with the simulator and the witness
extractor that special soundness refers to (`SigmaProtocol.SpeciallySound`). The simulator and
the extractor compute in the same monad `m` as the prover.

The extractor is bundled as data rather than existentially quantified so that consumers can run
it — the Fischlin transform and the Fiat-Shamir Σ-layer both do. Consumers that need neither it
nor `sim` should take a `ChallengeVerifyProtocol` instead; every `SigmaProtocol` provides one
through its parent projection. -/
structure SigmaProtocol (m : Type → Type u)
    (Stmt Wit Commit PrvState Chal Resp : Type) (rel : Stmt → Wit → Bool)
    extends ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel where
  /-- Simulate public commitment generation while only knowing the statement. -/
  sim (stmt : Stmt) : m Commit
  /-- Extract a witness to the statement from two accepting transcripts. -/
  extract (chal₁ : Chal) (resp₁ : Resp) (chal₂ : Chal) (resp₂ : Resp) : m Wit

namespace SigmaProtocol

variable {m : Type → Type u} [MonadAttach m]
  {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}

section speciallySound

/-- Special soundness at a particular statement: given two accepting transcripts with the same
commitment but different challenges, every witness the extractor can return is valid. -/
def SpeciallySoundAt (σ : SigmaProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (x : Stmt) : Prop :=
  ∀ pc ω₁ ω₂ p₁ p₂, ω₁ ≠ ω₂ →
    σ.verify x pc ω₁ p₁ = true → σ.verify x pc ω₂ p₂ = true →
    ∀ w ∈ support (σ.extract ω₁ p₁ ω₂ p₂), rel x w = true

/-- A Σ-protocol is specially sound if `SpeciallySoundAt` holds for all statements.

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

end speciallySound

end SigmaProtocol
