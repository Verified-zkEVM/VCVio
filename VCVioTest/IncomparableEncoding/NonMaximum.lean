/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.IncomparableEncoding.NonMaximum
public import Mathlib.Data.Fin.VecNotation

/-!
# Coordinates below the greatest digit

`IncomparableEncoding.findNonMaximum` on words with a first, a later and no coordinate below the
greatest digit, and on the empty word. An encoding with a single codeword below the maximum
satisfies `NoMaximumOutput` without two codewords, so `findNonMaximum_isSome` applies to it, and
an encoding whose single codeword is the maximum does not satisfy it.
-/

public section

namespace VCVioTest.NonMaximumProbe

open IncomparableEncoding

/-- The first coordinate below the greatest digit is returned when there are several. -/
example : findNonMaximum (radix := 4) ![2, 1] = some 0 := by decide

/-- A leading greatest digit is skipped. -/
example : findNonMaximum (radix := 4) ![3, 2] = some 1 := by decide

/-- A word of greatest digits has no such coordinate. -/
example : findNonMaximum (radix := 4) ![3, 3] = none := by decide

/-- The empty word has no coordinate. -/
example : findNonMaximum (n := 0) (radix := 2) Fin.elim0 = none := by decide

/-- A one-digit word below the greatest binary digit. -/
@[expose] def lowWord : Codeword 1 2 := fun _ => 0

/-- The one-digit word of the greatest binary digit. -/
@[expose] def highWord : Codeword 1 2 := fun _ => 1

/-- The encoding that emits `word` on every input; its code is `{word}`. -/
@[expose] def singletonEncoding (word : Codeword 1 2) :
    IncomparableEncoding Unit Bool Unit (Fin 1) 1 2 where
  code := {word}
  incomparable := by
    intro x hx y hy hne
    exact (hne ((Set.mem_singleton_iff.mp hx).trans
      (Set.mem_singleton_iff.mp hy).symm)).elim
  encode _ _ _ _ := some word
  mem_code_of_encode_eq_some := by
    intro _ _ _ _ x h
    cases Option.some.inj h
    exact Set.mem_singleton _

/-- Emitting only `lowWord` satisfies `NoMaximumOutput`. -/
theorem low_nonMaximum : (singletonEncoding lowWord).NoMaximumOutput := by
  intro pp msg randomizer ep word hw
  change some lowWord = some word at hw
  cases Option.some.inj hw
  exact ⟨0, by decide⟩

/-- Its code has one word, so `noMaximumOutput_of_two_codewords` does not apply. -/
example : ¬ ∃ x y : Codeword 1 2,
    x ∈ (singletonEncoding lowWord).code ∧ y ∈ (singletonEncoding lowWord).code ∧ x ≠ y := by
  rintro ⟨x, y, hx, hy, hne⟩
  change x = lowWord at hx
  change y = lowWord at hy
  exact hne (hx.trans hy.symm)

/-- `findNonMaximum_isSome` finds a coordinate of the emitted word. -/
example : (findNonMaximum lowWord).isSome :=
  findNonMaximum_isSome (singletonEncoding lowWord) low_nonMaximum
    (pp := ()) (msg := false) (randomizer := ()) (ep := 0) rfl

/-- Emitting only `highWord` does not satisfy `NoMaximumOutput`. -/
example : ¬ (singletonEncoding highWord).NoMaximumOutput := by
  intro hnonmax
  obtain ⟨i, hi⟩ := hnonmax () false () 0 highWord rfl
  exact (Nat.lt_irrefl 1) hi

end VCVioTest.NonMaximumProbe
