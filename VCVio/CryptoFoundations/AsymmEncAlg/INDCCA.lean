/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module

public import VCVio.CryptoFoundations.AsymmEncAlg.Defs
public import VCVio.OracleComp.SimSemantics.QueryImpl.Basic
public import VCVio.OracleComp.Coercions.SubSpec.Basic
public import VCVio.OracleComp.Coercions.SubSpec.Measure
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.CryptoFoundations.SecExp.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# Asymmetric Encryption Schemes: IND-CCA

This file defines the two-phase IND-CCA game (adaptive chosen-ciphertext security) for a
public-key encryption scheme whose algorithms run in `OracleComp spec`. The challenger generates a
key pair `(pk, sk)` and gives `pk` to the adversary. In the first phase the adversary may query a
decryption oracle and outputs two messages `m₀, m₁`. The challenger samples a uniform bit `b` and
encrypts `m₀` when `b = true` and `m₁` when `b = false`, giving the challenge ciphertext `c⋆`. In
the second phase the adversary sees `c⋆`, may query a decryption oracle that answers `none` on
`c⋆`, and outputs a guess `b'`. The game returns `true` when `b' = b`. In both phases the adversary
also keeps access to the oracles of `spec`, which the game forwards unchanged.

The advantage is the Boolean bias `|Pr[b' = b] - Pr[b' ≠ b]|` of the game under a
`ProbCompRuntime`. When the game never fails this is `2 * |Pr[b' = b] - 1/2|`, twice the textbook
advantage.

## Main definitions

* `AsymmEncAlg.decryptionOracle`: the oracle that decrypts each queried ciphertext under `sk`.
* `AsymmEncAlg.IND_CCA_Adversary`: a two-phase adversary, `chooseMessages` and `distinguish`.
* `AsymmEncAlg.IND_CCA_preChallengeImpl`, `AsymmEncAlg.IND_CCA_postChallengeImpl`: the oracles of
  the two phases; the second refuses the challenge ciphertext.
* `AsymmEncAlg.IND_CCA_Game`: the hidden-bit game, returning whether the guess is right.
* `AsymmEncAlg.IND_CCA_Advantage`: the Boolean bias of the game.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

universe u v w

namespace AsymmEncAlg

variable {m : Type → Type v} [Monad m] {M PK SK C : Type}
  (encAlg : AsymmEncAlg m M PK SK C)

/-- The decryption oracle under `sk`: a query `c` is answered with `encAlg.decrypt sk c`. A
ciphertext that decryption rejects is answered with `none`, which the adversary receives as an
ordinary answer before it continues. -/
def decryptionOracle (sk : SK) : QueryImpl (C →ₒ Option M) m where
  toFun c := encAlg.decrypt sk c

@[simp] lemma decryptionOracle_apply (sk : SK) (c : C) :
    encAlg.decryptionOracle sk c = encAlg.decrypt sk c := rfl

section IND_CCA

variable {ι : Type} {spec : OracleSpec ι} [DecidableEq C]

/-- The oracles of an IND-CCA adversary: the scheme's oracles `spec` and a decryption oracle
`C →ₒ Option M`. The challenge ciphertext is not an oracle: the game passes it to the second
phase as an argument. -/
def IND_CCA_oracleSpec (_encAlg : AsymmEncAlg (OracleComp spec) M PK SK C) :=
    spec + (C →ₒ Option M)

/-- Two-phase IND-CCA adversary:
`chooseMessages` runs before the challenge and outputs `(m₀, m₁, st)`;
`distinguish st c⋆` runs after seeing the challenge ciphertext. -/
structure IND_CCA_Adversary (encAlg : AsymmEncAlg (OracleComp spec) M PK SK C) where
  /-- The state the adversary carries from the message-choice phase to the guessing phase. -/
  State : Type
  /-- Given the public key and decryption-oracle access, choose the two challenge messages
  together with the state to pass to `distinguish`. -/
  chooseMessages : PK → OracleComp encAlg.IND_CCA_oracleSpec (M × M × State)
  /-- Given the saved state and the challenge ciphertext, and with access to a decryption oracle
  that refuses the challenge, guess which challenge message was encrypted. -/
  distinguish : State → C → OracleComp encAlg.IND_CCA_oracleSpec Bool

/-- The oracles of the first IND-CCA phase: queries to `spec` are forwarded, and decryption
queries are answered by `decryptionOracle sk`. -/
def IND_CCA_preChallengeImpl (encAlg : AsymmEncAlg (OracleComp spec) M PK SK C)
    (sk : SK) : QueryImpl (IND_CCA_oracleSpec encAlg) (OracleComp spec) :=
  QueryImpl.add spec.passthrough (encAlg.decryptionOracle sk)

/-- The oracles of the second IND-CCA phase, after the challenge `cStar`: queries to `spec` are
forwarded, a decryption query on `cStar` is answered with `none`, and any other ciphertext is
decrypted under `sk`. -/
def IND_CCA_postChallengeImpl (encAlg : AsymmEncAlg (OracleComp spec) M PK SK C)
    (sk : SK) (cStar : C) : QueryImpl (IND_CCA_oracleSpec encAlg) (OracleComp spec) :=
  QueryImpl.add spec.passthrough ⟨fun c =>
    if c = cStar then return none else encAlg.decryptionOracle sk c⟩

/-- After the challenge, the decryption oracle answers the challenge ciphertext with `none`. -/
@[simp] lemma IND_CCA_postChallengeImpl_apply_cStar
    (encAlg : AsymmEncAlg (OracleComp spec) M PK SK C) (sk : SK) (cStar : C) :
    encAlg.IND_CCA_postChallengeImpl sk cStar (.inr cStar) = return none :=
  ite_eq_left rfl

/-- The two-phase IND-CCA game. Generate `(pk, sk)` and run `chooseMessages pk` with the
first-phase oracles to get `(m₀, m₁, st)`. Sample a uniform bit `b` through `runtime` and encrypt
`m₀` if `b = true`, `m₁` otherwise, giving `cStar`. Run `distinguish st cStar` with a decryption
oracle that refuses `cStar`, and return `true` when its guess equals `b`. -/
noncomputable def IND_CCA_Game {encAlg : AsymmEncAlg (OracleComp spec) M PK SK C}
    (runtime : ProbCompRuntime (OracleComp spec))
    (adversary : encAlg.IND_CCA_Adversary) : OracleComp spec Bool := do
  let (pk, sk) ← encAlg.keygen
  let (m₀, m₁, st) ← simulateQ (encAlg.IND_CCA_preChallengeImpl sk)
    (adversary.chooseMessages pk)
  let b ← runtime.liftProbComp ($ᵗ Bool)
  let cStar ← encAlg.encrypt pk (if b then m₀ else m₁)
  let b' ← simulateQ (encAlg.IND_CCA_postChallengeImpl sk cStar)
    (adversary.distinguish st cStar)
  return (b == b')

/-- The IND-CCA advantage: the Boolean bias `|Pr[b' = b] - Pr[b' ≠ b]|` of `IND_CCA_Game` under
`runtime`. When the game never fails this is `2 * |Pr[b' = b] - 1/2|`, twice the textbook
advantage. -/
noncomputable def IND_CCA_Advantage {encAlg : AsymmEncAlg (OracleComp spec) M PK SK C}
    (runtime : ProbCompRuntime (OracleComp spec))
    (adversary : encAlg.IND_CCA_Adversary) : ℝ≥0∞ :=
  (runtime.evalDist (IND_CCA_Game runtime adversary)).boolBias

end IND_CCA

end AsymmEncAlg
