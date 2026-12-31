/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module


public import VCVio.OracleComp.QueryTracking.QueryBound.Scripted

/-!
# Scripted observations of public calls and private draws

Repeated calls consume different rows. A private sampler can hide an expensive branch,
and dropping the meter can hide a charged request.
-/

public section

open OracleComp OracleSpec
namespace ScriptedTests

abbrev coin := Unit →ₒ Bool
abbrev port := coin + coin
def draw : QueryImpl coin ProbComp := ⟨fun _ => pure false⟩
def price : port.Domain → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
def repeatCall : OracleComp port (Bool × Bool) := do
  let a ← port.query (.inr ())
  let _ ← port.query (.inl ())
  let b ← port.query (.inr ())
  return (a, b)

example : repeatCall.scriptedRun draw (fun _ => false) price 3
    [fun _ => true, fun _ => false, fun _ => true] =
    pure (((true, false), 5), [fun _ => true]) := by
  rfl

def hidden : OracleComp port Bool := do
  let b : Bool ← port.query (.inl ())
  if b then port.query (.inr ()) else pure false

example : ¬ hidden.IsChargeBound price 0 := by
  intro h
  exact Nat.not_succ_le_zero 0 (h.2 true).1

example : hidden.IsChargeBoundUnder price
    (fun a => MonadAttach.CanReturn
      (draw.toHandler.scripted (E := coin.toPFunctor) (fun _ => false) a)) 0 := by
  refine isChargeBoundUnder_of_scriptedRun_eq (y := (pure false : OracleComp port Bool))
    (other := draw) (d := price) ?_ (show 0 ≤ (0 : ℕ) from le_rfl)
  intro rows
  rfl

/-- A free program returning the same bit can make one more charged request. -/
def ignoreReply : OracleComp port Bool := do
  let _ ← port.query (.inr ())
  return false

example (rows : List (Unit → Bool)) :
    (Prod.fst ∘ Prod.fst) <$> ignoreReply.scriptedRun draw (fun _ => false) price 0 rows =ᵈ
      (pure false : ProbComp Bool) ∧ ¬ ignoreReply.IsChargeBound price 0 :=
  ⟨by cases rows <;> rfl, fun h => Nat.not_succ_le_zero 0 h.1⟩

/-- Transfer a pair of public budgets to a client with fresh uniform draws. -/
example {ι : Type*} {I : OracleSpec.{_, 0} ι} (other : QueryImpl I ProbComp)
    (a : OracleComp (unifSpec + coin) Bool) (b : OracleComp (I + coin) Bool)
    (c : ℕ ⊕ Unit → ℕ × ℕ) (d : ι ⊕ Unit → ℕ × ℕ) (B : ℕ × ℕ)
    (obs : ∀ rows, a.scriptedRun (QueryImpl.id' unifSpec) (fun _ => false) c 0 rows =ᵈ
      b.scriptedRun other (fun _ => false) d 0 rows)
    (hb : b.IsChargeBound d B) : a.IsChargeBound c B := by
  exact isChargeBound_of_scriptedRun_eq obs (by simp) hb

end ScriptedTests
