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
(`VCVio.CryptoFoundations.ChallengeVerifyProtocol.Basic`) with a commitment simulator `sim` and a
witness extractor `extract`. The Fiat-Shamir transform (`FiatShamir`) and the Fischlin transform
(`Fischlin`) turn a Σ-protocol into a signature scheme.

Properties of the interaction alone (`PerfectlyComplete`, `HVZK`, `PerfectHVZK`,
`UniqueResponses` and the transcript distribution `realTranscript`) are stated on
`ChallengeVerifyProtocol` and apply to a `SigmaProtocol` through its parent projection.
`SpeciallySound` is stated here, since it is a property of `extract`.

## Main definitions

* `SigmaProtocol`: a `ChallengeVerifyProtocol` with a commitment simulator `sim` and a witness
  extractor `extract`.
* `SigmaProtocol.SpeciallySound`: from two accepting transcripts with the same commitment and
  distinct challenges, `extract` returns only valid witnesses.
* `SigmaProtocol.TranscriptsSpeciallySoundAt`: `k`-special soundness for an extractor reading a
  list of transcripts; `SigmaProtocol.pairExtract` reads two of them with `extract`.

## Main statements

* `SigmaProtocol.transcriptsSpeciallySoundAt_two_of_speciallySoundAt`: special soundness is
  `2`-special soundness of `pairExtract` on lists of transcripts.

## Implementation notes

**Bundled extractor.** Damgård's treatment leaves the extractor existentially quantified inside
the special soundness property. This file bundles it as data, which lets the Fischlin transform
and the Fiat-Shamir proofs name and run it. Code that needs neither the extractor nor the
simulator should take a `ChallengeVerifyProtocol`.

**The participants' monad.** The conventions for `m` are those of
`VCVio.CryptoFoundations.ChallengeVerifyProtocol.Basic`. The Fiat-Shamir and Fischlin
developments take `m := ProbComp`. `SpeciallySound` is stated with the possible outputs given by
`[MonadAttach m]`. In a general monad nothing requires those possible outputs to agree with the
outputs of positive mass under `[EvalDistSemantics m]`. As a result, `SpeciallySound` and the
probability properties need not describe the same semantics. For `OracleComp spec` the two agree
when every oracle answer has positive mass
(`mem_support_iff_evalDist_singleton_pos_of_fullSupport`), as it does in `ProbComp`.

## References

* Ivan Damgård, *On Σ-protocols*, lecture notes, Aarhus University.
-/

@[expose] public section

universe u v

open OracleSpec OracleComp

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
