/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.CryptoFoundations.IncomparableEncoding.NonMaximum
public import VCVioTest.IncomparableEncoding.Retry
public import Mathlib.Data.Fin.VecNotation

/-!
# Coordinates below the greatest digit

`IncomparableEncoding.findNonMaximum` on words with a first, a later and no coordinate below the
greatest digit, and on the empty word; its soundness at a found coordinate; and
`findNonMaximum_isSome` on the singleton encoding of `VCVioTest.IncomparableEncodingRetry`, which
satisfies `NoMaximumOutput` with a single codeword.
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

/-- The returned coordinate is below the greatest digit. -/
example : ((![3, 2] : Codeword 2 4) 1).val < 4 - 1 :=
  findNonMaximum_sound (word := ![3, 2]) (by decide)

/-- On the singleton encoding, the emitted word has a coordinate below the greatest digit. -/
example : (findNonMaximum VCVioTest.IncomparableEncodingRetry.word).isSome :=
  findNonMaximum_isSome VCVioTest.IncomparableEncodingRetry.enc
    VCVioTest.IncomparableEncodingRetry.singleton_nonMaximum
    (pp := ()) (msg := ()) (randomizer := true) (ep := ()) rfl

end VCVioTest.NonMaximumProbe
