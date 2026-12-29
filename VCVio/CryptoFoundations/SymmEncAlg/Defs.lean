/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import Mathlib.Control.Monad.Basic

/-!
# Symmetric encryption schemes

This file defines `SymmEncAlg m M K C`, a symmetric encryption scheme whose key generation,
encryption and decryption are computations in a monad `m`, and the experiments in which its
correctness and perfect secrecy are stated. The file uses no probability. The
predicates that give the experiments a meaning are in `VCVio.CryptoFoundations.SymmEncAlg` and
`VCVio.CryptoFoundations.SymmEncAlg.Measure`.

## Main definitions

* `SymmEncAlg m M K C`: key generation, encryption and decryption, with decryption returning
  `none` on failure.
* `SymmEncAlg.completenessExperiment`: generate a key, encrypt a message and decrypt it.
* `SymmEncAlg.perfectSecrecyExperiment`: sample a message, generate a key, and return the message
  with its ciphertext.
* `SymmEncAlg.perfectSecrecyCipherExperiment`: the ciphertext of `perfectSecrecyExperiment`.
* `SymmEncAlg.perfectSecrecyCipherGivenMsgExperiment`: the ciphertext of a fixed message under a
  fresh key.
-/

@[expose] public section

universe u

/-- A monad-generic symmetric encryption scheme over an ambient monad `m`, with message space `M`,
key space `K`, and ciphertext space `C`. -/
structure SymmEncAlg (m : Type → Type u) [Monad m] (M K C : Type) where
  /-- Sample a key. -/
  keygen : m K
  /-- Encrypt a message under a key. -/
  encrypt : K → M → m C
  /-- Decrypt a ciphertext under a key, returning `none` on failure. -/
  decrypt : K → C → m (Option M)

namespace SymmEncAlg

variable {m : Type → Type u} [Monad m] {M K C : Type}

/-- Round-trip experiment: sample a key, encrypt `msg`, then decrypt. -/
def completenessExperiment (encAlg : SymmEncAlg m M K C) (msg : M) : m (Option M) := do
  let k ← encAlg.keygen
  let σ ← encAlg.encrypt k msg
  encAlg.decrypt k σ

/-! ## Perfect-secrecy experiments -/

/-- Sample a message with `mgen`, generate a key, and return the message with its ciphertext.
Perfect secrecy in the independence form (`SymmEncAlg.perfectSecrecyAt`) asks that this joint
distribution be the product of its marginals. -/
def perfectSecrecyExperiment (encAlg : SymmEncAlg m M K C) (mgen : m M) : m (M × C) := do
  let msg' ← mgen
  let k ← encAlg.keygen
  return (msg', ← encAlg.encrypt k msg')

/-- The ciphertext of `perfectSecrecyExperiment mgen`, its second marginal. -/
def perfectSecrecyCipherExperiment (encAlg : SymmEncAlg m M K C) (mgen : m M) : m C :=
  Prod.snd <$> encAlg.perfectSecrecyExperiment mgen

/-- Generate a key and encrypt the fixed message `msg`. Its distribution is the ciphertext row of
`msg`; perfect secrecy in the channel form (`SymmEncAlg.ciphertextRowsEqualAt`) asks that all rows
be equal. -/
def perfectSecrecyCipherGivenMsgExperiment (encAlg : SymmEncAlg m M K C) (msg : M) : m C := do
  let k ← encAlg.keygen
  encAlg.encrypt k msg

lemma perfectSecrecyExperiment_eq_bind [LawfulMonad m] (encAlg : SymmEncAlg m M K C) (mgen : m M) :
    encAlg.perfectSecrecyExperiment mgen =
      mgen >>= fun msg ↦ (msg, ·) <$> encAlg.perfectSecrecyCipherGivenMsgExperiment msg := by
  simp [perfectSecrecyExperiment, perfectSecrecyCipherGivenMsgExperiment, monad_norm]

lemma perfectSecrecyCipherExperiment_eq_bind [LawfulMonad m]
    (encAlg : SymmEncAlg m M K C) (mgen : m M) :
    encAlg.perfectSecrecyCipherExperiment mgen =
      mgen >>= fun msg ↦ encAlg.perfectSecrecyCipherGivenMsgExperiment msg := by
  simp [perfectSecrecyCipherExperiment, perfectSecrecyExperiment_eq_bind, monad_norm]

end SymmEncAlg
