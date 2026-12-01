/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Game
import all HashSig.SLHDSA.SHAKE128s.Quantum.Game

/-!
# The additive gate for 30-byte SHAKE responses

The game shifts its answer register by bytewise XOR. An explicit XOR group on that same
register identifies the game gate with the standard additive oracle instrument.
Choose this group locally when interpreting the oracle.
-/

public section

open Quantum

namespace SLHDSA.SHAKE128s.QuantumGame

/-- The XOR identity is the all-zero answer. -/
local instance : Zero FIPS205.Answer := ⟨Vector.replicate _ 0⟩
/-- The answer shift adds bytes coordinatewise by XOR. -/
local instance : Add FIPS205.Answer := ⟨xorAnswer⟩
/-- Each answer is its own XOR inverse. -/
local instance : Neg FIPS205.Answer := ⟨id⟩
/-- Subtraction by an answer is the same coordinatewise XOR shift. -/
local instance : Sub FIPS205.Answer := ⟨xorAnswer⟩

/-- Addition on the raw SHAKE response register is coordinatewise byte XOR. -/
@[instance_reducible]
def answerXorGroup : AddCommGroup FIPS205.Answer where
  add_assoc a b c := by
    change xorAnswer (xorAnswer a b) c = xorAnswer a (xorAnswer b c)
    ext i hi
    simp [xorAnswer, UInt8.xor_assoc]
  zero_add a := by
    change xorAnswer (Vector.replicate _ 0) a = a
    ext i hi
    simp [xorAnswer]
  add_zero a := by
    change xorAnswer a (Vector.replicate _ 0) = a
    ext i hi
    simp [xorAnswer]
  add_comm a b := by
    change xorAnswer a b = xorAnswer b a
    ext i hi
    simp [xorAnswer, UInt8.xor_comm]
  neg_add_cancel a := by
    change xorAnswer a a = Vector.replicate _ 0
    ext i hi
    simp [xorAnswer]
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- With the bytewise XOR group the additive permutation agrees on every basis input. -/
theorem oracleEquiv_eq_queryPerm {B : ℕ} (H : Address B → FIPS205.Answer) :
    letI : AddCommGroup FIPS205.Answer := answerXorGroup
    oracleEquiv H = queryPerm H := Equiv.ext fun _ => rfl

/-- The game's coherent gate is the additive oracle gate for the explicit XOR group. -/
theorem queryPerm_relabel_eq_oracleQuery {B : ℕ} (H : Address B → FIPS205.Answer) :
    letI : AddCommGroup FIPS205.Answer := answerXorGroup
    SubInstrument.relabel (queryPerm H) = oracleQuery H := by
  let : AddCommGroup FIPS205.Answer := answerXorGroup
  apply DSubInstrument.ext
  funext u
  rw [SubInstrument.branch_relabel, branch_oracleQuery_apply, oracleUnitary,
    oracleEquiv_eq_queryPerm]

end SLHDSA.SHAKE128s.QuantumGame
