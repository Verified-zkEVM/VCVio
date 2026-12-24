/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.SigmaProtocol

/-!
# Restricting the challenge space of a Σ-protocol

Given a map `encode : C → Chal`, the restricted protocol draws its challenge from `C` and runs
the original protocol on the encoded challenge. The commitment algorithm is unchanged.

Perfect completeness and unique responses carry over for every `encode`. Special soundness
carries over when `encode` is injective, since the original extractor needs distinct original
challenges. The file states nothing about HVZK: the restricted protocol draws its challenge
from a different distribution, and a transcript simulator for it needs a separate argument. The
restriction and the preservation theorems hold in any participants' monad `m`.

## Main definitions

* `ChallengeVerifyProtocol.restrictChallenges σ encode`: the protocol with challenges in `C`,
  answered and verified at `encode c`.
* `SigmaProtocol.restrictChallenges σ encode`: the same for a Σ-protocol, with the extractor
  applied to the encoded challenges.

## Main statements

* `ChallengeVerifyProtocol.PerfectlyComplete.restrictChallenges`: restriction preserves perfect
  completeness.
* `ChallengeVerifyProtocol.UniqueResponses.restrictChallenges`: restriction preserves unique
  responses.
* `SigmaProtocol.SpeciallySound.restrictChallenges`: restriction along an injective `encode`
  preserves special soundness.
-/

public section

universe u

open OracleComp OracleSpec

variable {m : Type → Type u} {Stmt Wit Commit PrvState Chal Resp C D : Type}
  {rel : Stmt → Wit → Bool}

namespace ChallengeVerifyProtocol

/-- Restrict the challenge space along `encode : C → Chal`. The new protocol's challenge
ranges over `C`. It keeps the commitment algorithm of `σ`, and it responds to and verifies a
challenge `c` as `σ` does at `encode c`. -/
@[expose]
def restrictChallenges
    (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel) (encode : C → Chal) :
    ChallengeVerifyProtocol m Stmt Wit Commit PrvState C Resp rel where
  commit := σ.commit
  respond x w s c := σ.respond x w s (encode c)
  verify x pc c p := σ.verify x pc (encode c) p

@[simp] theorem restrictChallenges_id
    (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel) :
    σ.restrictChallenges id = σ := rfl

@[simp] theorem restrictChallenges_comp
    (σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (encode : C → Chal) (encode' : D → C) :
    (σ.restrictChallenges encode).restrictChallenges encode' =
      σ.restrictChallenges (encode ∘ encode') := rfl

/-- At `m := ProbComp`, perfect completeness makes every supported honest response valid for
every challenge. -/
theorem PerfectlyComplete.verify
    {σ : ChallengeVerifyProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel}
    (hc : σ.PerfectlyComplete) (x : Stmt) (w : Wit) (hrel : rel x w = true)
    (pc : Commit) (sc : PrvState) (hpc : (pc, sc) ∈ support (σ.commit x w))
    (c : Chal) (p : Resp) (hp : p ∈ support (σ.respond x w sc c)) :
    σ.verify x pc c p = true := by
  apply (evalDist_apply_setOf_eq_one_iff_forall_mem_support _ (· = true)).mp (hc x w hrel c)
  rw [mem_support_bind_iff]
  refine ⟨(pc, sc), hpc, ?_⟩
  rw [mem_support_bind_iff]
  exact ⟨p, hp, by simp⟩

/-- Challenge restriction preserves perfect completeness, including non-surjective maps: the
restricted protocol runs the original one on the encoded challenge. -/
theorem PerfectlyComplete.restrictChallenges [Monad m] [EvalDistSemantics m]
    {σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel}
    (hc : σ.PerfectlyComplete) (encode : C → Chal) :
    (σ.restrictChallenges encode).PerfectlyComplete :=
  fun x w hrel c => hc x w hrel (encode c)

/-- Restricting challenges cannot create two responses to a single original challenge. -/
theorem UniqueResponses.restrictChallenges
    {σ : ChallengeVerifyProtocol m Stmt Wit Commit PrvState Chal Resp rel}
    (hur : σ.UniqueResponses) (encode : C → Chal) :
    (σ.restrictChallenges encode).UniqueResponses :=
  fun x pc c p₁ p₂ => hur x pc (encode c) p₁ p₂

end ChallengeVerifyProtocol

namespace SigmaProtocol

/-- Restrict the challenge space of a Σ-protocol along `encode : C → Chal`. The interaction is
`ChallengeVerifyProtocol.restrictChallenges`, the extractor of `σ` is applied to the encoded
challenges, and the commitment simulator `sim` is unchanged. Keeping `sim` makes no claim about
HVZK of the restricted protocol. -/
@[expose]
def restrictChallenges
    (σ : SigmaProtocol m Stmt Wit Commit PrvState Chal Resp rel) (encode : C → Chal) :
    SigmaProtocol m Stmt Wit Commit PrvState C Resp rel where
  toChallengeVerifyProtocol := σ.toChallengeVerifyProtocol.restrictChallenges encode
  sim := σ.sim
  extract c₁ p₁ c₂ p₂ := σ.extract (encode c₁) p₁ (encode c₂) p₂

@[simp] theorem restrictChallenges_id
    (σ : SigmaProtocol m Stmt Wit Commit PrvState Chal Resp rel) :
    σ.restrictChallenges id = σ := rfl

@[simp] theorem restrictChallenges_comp
    (σ : SigmaProtocol m Stmt Wit Commit PrvState Chal Resp rel)
    (encode : C → Chal) (encode' : D → C) :
    (σ.restrictChallenges encode).restrictChallenges encode' =
      σ.restrictChallenges (encode ∘ encode') := rfl

/-- An injective challenge restriction preserves the original witness extraction guarantee. -/
theorem SpeciallySoundAt.restrictChallenges [MonadAttach m]
    {σ : SigmaProtocol m Stmt Wit Commit PrvState Chal Resp rel} {x : Stmt}
    (hss : σ.SpeciallySoundAt x) (encode : C → Chal) (hinj : Function.Injective encode) :
    (σ.restrictChallenges encode).SpeciallySoundAt x := by
  intro pc c₁ c₂ p₁ p₂ hne hv₁ hv₂ w hw
  exact hss pc (encode c₁) (encode c₂) p₁ p₂ (hinj.ne hne) hv₁ hv₂ w hw

/-- Injective challenge restriction preserves special soundness at every statement. -/
theorem SpeciallySound.restrictChallenges [MonadAttach m]
    {σ : SigmaProtocol m Stmt Wit Commit PrvState Chal Resp rel}
    (hss : σ.SpeciallySound) (encode : C → Chal) (hinj : Function.Injective encode) :
    (σ.restrictChallenges encode).SpeciallySound :=
  fun x => (hss x).restrictChallenges encode hinj

end SigmaProtocol
