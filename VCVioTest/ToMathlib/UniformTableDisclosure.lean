/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import ToMathlib.MeasureTheory.Measure.UniformTable.Disclosure

/-!
# Finite-table disclosure bounds

These examples vary the multiplicity of a guess, the set of opened coordinates, and
the guess and its weight as functions of a Boolean table.
-/

public section

open ProbabilityTheory.UniformTable
open scoped BigOperators

namespace VCVioTest.UniformTableDisclosure

/-- A weight depending on the other bit has half its mean on either fiber of the first bit. -/
theorem expect_first_bit (f : Bool → ℝ) (v : Bool) :
    (𝔼 s : Bool → Bool, if s false = v then f (s true) else 0) =
      (𝔼 s : Bool → Bool, f (s true)) / 2 := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using
    expect_coordinate_match false v (fun s => f (s true))
      (fun _ _ => by simp [Function.update_of_ne])

private def repeatedGuess (s : Unit → Bool) (_ : Unit) : List Bool :=
  if s () then [true, true] else [true]

/-- The table controls the multiplicity of a guess while its membership stays fixed. -/
example :
    Fintype.card Bool *
      (Finset.univ.filter (fun s : Unit → Bool => ∃ i, s i ∈ repeatedGuess s i)).card ≤
        ∑ s, ∑ i, (repeatedGuess s i).length := by
  apply card_mul_card_any_guess_le repeatedGuess
  intro s i t _ v
  cases hs : s () <;> cases ht : t () <;> simp [repeatedGuess, hs, ht]

private def ledger (s : Bool → Bool) : Finset Bool := if s false then ∅ else {false}

private def weight (s : Bool → Bool) : ℝ := if s false = s true then 1 else 2

example : false ∈ ledger (fun _ => false) ∧ false ∉ ledger (!·) := by decide

example : weight (fun _ => false) ≠ weight id := by norm_num [weight]

open Classical in
/-- Guess the first bit using the second. Redrawing the second bit can change the guess.
Redrawing the first bit after a hit can increase the weight and change the ledger. -/
example :
    (𝔼 s : Bool → Bool,
      if UnopenedMatch (ledger s) s (some (false, s true)) then weight s else 0) ≤
        (𝔼 s, weight s) / Fintype.card Bool := by
  apply expect_unopenedClaim_le ledger (fun s => some (false, s true)) weight
  · intro s
    unfold weight
    split <;> norm_num
  · intro s i t hit _ off
    have hi : false = i := congrArg Prod.fst (Option.some.inj hit)
    subst i
    simp [off true (by decide)]
  · intro s i t hit _ _
    obtain ⟨rfl, he⟩ := Prod.mk.inj (Option.some.inj hit)
    rw [weight, ite_eq_left he.symm, weight]
    split <;> norm_num

end VCVioTest.UniformTableDisclosure
