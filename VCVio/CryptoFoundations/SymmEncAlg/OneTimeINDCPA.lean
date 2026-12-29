/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.CryptoFoundations.SecExp.Measure
public import VCVio.CryptoFoundations.SymmEncAlg.Defs
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.ProbComp.Basic

/-!
# One-time IND-CPA for symmetric encryption

This file defines the left-or-right one-time IND-CPA game for a symmetric encryption scheme whose
algorithms run in `ProbComp`. The challenger generates a key, which the adversary never sees, and
samples a uniform bit `b`. The adversary chooses two messages and receives an encryption of the
first when `b = true` and of the second when `b = false`. It outputs a guess `b'`, and the game
returns `true` when `b' = b`. The advantage is the Boolean bias `|Pr[b' = b] - Pr[b' ≠ b]|` of
the game (`Measure.boolBias`), which equals `2 * |Pr[b' = b] - 1/2|`, twice the textbook
advantage.

## Main definitions

* `SymmEncAlg.IND_CPA_OneTime_Adversary`: a two-phase adversary, `chooseMessages` and
  `distinguish`.
* `SymmEncAlg.IND_CPA_OneTime_Game`: the hidden-bit game.
* `SymmEncAlg.IND_CPA_OneTime_Advantage`: the Boolean bias of the game.
-/

public section

open OracleComp ENNReal

namespace SymmEncAlg

variable {M K C : Type}

/-- Two-phase one-time IND-CPA adversary against a `ProbComp` symmetric encryption scheme. The
key is secret, so the message-selection phase receives no input. -/
structure IND_CPA_OneTime_Adversary (_encAlg : SymmEncAlg ProbComp M K C) where
  /-- State passed from message selection to the guessing phase. -/
  State : Type
  /-- Choose the two challenge messages. -/
  chooseMessages : ProbComp (M × M × State)
  /-- Guess the hidden bit from the challenge ciphertext. -/
  distinguish : State → C → ProbComp Bool

variable {encAlg : SymmEncAlg ProbComp M K C}

/-- One-time left-or-right IND-CPA game: sample a key and a uniform bit `b`, let the adversary
choose two messages, encrypt the first if `b = true` and the second otherwise, and return `true`
when the adversary's guess equals `b`. -/
@[expose]
def IND_CPA_OneTime_Game (adv : IND_CPA_OneTime_Adversary encAlg) : ProbComp Bool := do
  let k ← encAlg.keygen
  let b ← ($ᵗ Bool)
  let msgs ← adv.chooseMessages
  let c ← encAlg.encrypt k (if b then msgs.1 else msgs.2.1)
  let b' ← adv.distinguish msgs.2.2 c
  pure (b == b')

/-- One-time IND-CPA advantage: the Boolean bias `|Pr[true] - Pr[false]|` of
`IND_CPA_OneTime_Game`, equal to `2 * |Pr[b = b'] - 1/2|`. -/
@[expose]
noncomputable def IND_CPA_OneTime_Advantage (adv : IND_CPA_OneTime_Adversary encAlg) : ℝ≥0∞ :=
  𝒟[IND_CPA_OneTime_Game adv].boolBias

end SymmEncAlg
