/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.CryptoFoundations.ChallengeVerifyProtocol.Basic

/-!
# Sigma Protocols

`SigmaProtocol` extends `ChallengeVerifyProtocol`
(`VCVio.CryptoFoundations.ChallengeVerifyProtocol.Basic`) with `sim` and `extract` fields. It
packages a Σ-protocol together with its simulator and the witness extractor of special soundness.
Damgård's canonical treatment leaves the extractor existentially quantified inside the special
soundness property. Bundling it as data instead lets consumers such as the Fischlin transform and
the Fiat-Shamir Σ-layer name and run it. Use `ChallengeVerifyProtocol` when the extractor is
irrelevant, and `SigmaProtocol` when it is needed.

The properties that only concern the interaction, such as `PerfectlyComplete`, `HVZK`,
`PerfectHVZK` and `UniqueResponses`, are stated on `ChallengeVerifyProtocol`. They apply to a
`SigmaProtocol` through the parent projection. `SpeciallySound` consumes `extract`, so it is
stated here. The conventions for the participants' monad `m` are those of
`VCVio.CryptoFoundations.ChallengeVerifyProtocol.Basic`. The Fiat-Shamir and Fischlin developments
instantiate `m := ProbComp`.

`SpeciallySound` quantifies over the possible outputs of the extractor, given by
`[MonadAttach m]`, and needs no probability semantics. In a general monad nothing requires those
possible outputs to agree with the outputs of positive mass under `[EvalDistSemantics m]`. So
`SpeciallySound` and the probability-bearing properties need not describe the same semantics. For
`OracleComp spec` the two agree when every oracle answer has positive mass
(`mem_support_iff_evalDist_singleton_pos_of_fullSupport`), as it does in `ProbComp`.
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
