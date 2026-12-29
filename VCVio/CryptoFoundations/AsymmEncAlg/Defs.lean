/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import PolyFun.Control.Monad.Measure.Deterministic
public import VCVio.EvalDist.Defs.Measure.Core
public import VCVio.EvalDist.ProbabilityNotation
public import ToMathlib.Control.Except
public import ToMathlib.Control.Option
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.ProbCompLift
public import PolyFun.Control.Monad.Hom

/-!
# Asymmetric Encryption Schemes

This file defines `AsymmEncAlg m M PK SK C`, a public-key encryption scheme whose key generation,
encryption and decryption are computations in a monad `m`. The structure holds only the
algorithms. Probabilities come from a `ProbCompRuntime m`, which gives `m` an output measure and a
way to run `ProbComp` sampling inside `m`. `AsymmEncAlg.PerfectlyCorrect` and the games for
schemes in a general monad take the runtime as an argument; games stated for schemes in `ProbComp`
use its output distribution directly.

## Main definitions

* `AsymmEncAlg m M PK SK C`: key generation, encryption and decryption, with decryption returning
  `none` on rejection. `PKE_Alg` is another name for it.
* `AsymmEncAlg.ExplicitCoins`: a scheme whose encryption is a function of the encryption coins,
  given as an argument of type `R`.
* `AsymmEncAlg.ExplicitCoins.toAsymmEncAlg`: the scheme that samples the coins uniformly.
* `AsymmEncAlg.map`: the scheme obtained by applying a monad morphism to each algorithm.
* `AsymmEncAlg.correctnessExperiment`: generate keys, encrypt a message, decrypt, and compare.
* `AsymmEncAlg.PerfectlyCorrect`: the correctness experiment returns `true` with probability `1`
  for every message.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

universe u v w

/-- A public-key encryption scheme with messages `M`, public keys `PK`, secret keys `SK` and
ciphertexts `C`, whose algorithms run in the monad `m`. The structure holds only the algorithms.
Experiments over a general monad take a `ProbCompRuntime m` separately, which gives the
probabilities and runs the experiment's own sampling in `m`. -/
@[ext]
structure AsymmEncAlg (m : Type → Type u) [Monad m] (M PK SK C : Type) where
  /-- Sample a public/secret key pair. -/
  keygen : m (PK × SK)
  /-- Encrypt a message under a public key. -/
  encrypt : (pk : PK) → (msg : M) → m C
  /-- Decrypt a ciphertext under a secret key, returning `none` on rejection. -/
  decrypt : (sk : SK) → (c : C) → m (Option M)

/-- An explicit-coins asymmetric encryption scheme in the monad `m`.

Key generation runs in `m`. Encryption is a pure function of the public key, the message and coins
of type `R`, and decryption is a pure function of the secret key and the ciphertext. This form is
for constructions that choose the coins themselves, for example by deriving them from a hash of the
message, as the Fujisaki–Okamoto T transform does. `AsymmEncAlg.ExplicitCoins.toAsymmEncAlg`
recovers an ordinary scheme by sampling the coins uniformly. -/
structure AsymmEncAlg.ExplicitCoins (m : Type → Type u) [Monad m] (M PK SK R C : Type) where
  /-- Sample a public/secret key pair. -/
  keygen : m (PK × SK)
  /-- Deterministically encrypt a message under a public key using the supplied coins. -/
  encrypt : (pk : PK) → (msg : M) → (coins : R) → C
  /-- Deterministically decrypt a ciphertext under a secret key, returning `none` on rejection. -/
  decrypt : (sk : SK) → (c : C) → Option M

/-- `PKE_Alg` is an alternative name for `AsymmEncAlg`, the type of public-key encryption
schemes. -/
abbrev PKE_Alg := AsymmEncAlg

namespace AsymmEncAlg
variable {m : Type → Type v} [Monad m] {M PK SK C : Type}
  (encAlg : AsymmEncAlg m M PK SK C)

section map

variable {n : Type → Type w} [Monad n]

/-- Transport an asymmetric encryption scheme across a monad morphism by mapping each algorithmic
component. -/
def map (F : m →ᵐ n) : AsymmEncAlg n M PK SK C where
  keygen := F encAlg.keygen
  encrypt pk msg := F (encAlg.encrypt pk msg)
  decrypt sk c := F (encAlg.decrypt sk c)

@[simp]
lemma map_keygen {encAlg : AsymmEncAlg m M PK SK C} (F : m →ᵐ n) :
    (encAlg.map F).keygen = F encAlg.keygen := rfl

@[simp]
lemma map_encrypt {encAlg : AsymmEncAlg m M PK SK C} (F : m →ᵐ n) (pk : PK) (msg : M) :
    (encAlg.map F).encrypt pk msg = F (encAlg.encrypt pk msg) := rfl

@[simp]
lemma map_decrypt {encAlg : AsymmEncAlg m M PK SK C} (F : m →ᵐ n) (sk : SK) (c : C) :
    (encAlg.map F).decrypt sk c = F (encAlg.decrypt sk c) := rfl

end map

section Correct

variable [DecidableEq M]

/-- Correctness experiment for the message `msg`: generate a key pair, encrypt `msg`, decrypt the
ciphertext, and return `true` exactly when decryption gives `some msg`. `PerfectlyCorrect` asks
that it return `true` with probability `1`.

The experiment returns a `Bool` instead of failing with `guard`, which keeps it usable in monads
without an `AlternativeMonad` instance. -/
def correctnessExperiment (msg : M) : m Bool := do
  let (pk, sk) ← encAlg.keygen
  let c ← encAlg.encrypt pk msg
  let msg' ← encAlg.decrypt sk c
  return decide (msg' = some msg)

/-- An asymmetric encryption scheme is perfectly correct under the given runtime when decrypting a
fresh encryption of any message succeeds with probability `1`. -/
def PerfectlyCorrect (runtime : ProbCompRuntime m) : Prop :=
  ∀ (msg : M), runtime.evalDist (encAlg.correctnessExperiment msg) {true} = 1

end Correct

namespace ExplicitCoins
variable {m : Type → Type v} [Monad m] {M PK SK R C : Type}
  (encAlg : AsymmEncAlg.ExplicitCoins m M PK SK R C)

/-- The ordinary scheme of an explicit-coins scheme: encryption samples coins uniformly from `R`,
run in `m` through `runtime.liftProbComp`, and decryption returns the pure result. -/
def toAsymmEncAlg [SampleableType R] (runtime : ProbCompRuntime m) : AsymmEncAlg m M PK SK C :=
  { keygen := encAlg.keygen
    encrypt pk msg := do
      let r ← runtime.liftProbComp ($ᵗ R)
      return encAlg.encrypt pk msg r
    decrypt sk c := return encAlg.decrypt sk c }

end ExplicitCoins

end AsymmEncAlg
