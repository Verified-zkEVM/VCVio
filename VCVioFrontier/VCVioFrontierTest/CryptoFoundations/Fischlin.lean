/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVioFrontier.CryptoFoundations.Fischlin.Extraction

/-!
# The search behind Fischlin's online extractor

A Σ-protocol over bits accepts a transcript when its response equals its challenge, and its
extractor returns the first response. With no repetitions or with an empty log, the online
extractor finds nothing. A logged second transcript of the one repetition is found by the flat
search, and a record tagged with another repetition is not. The last example supplies the
hypotheses of `Fischlin.onlineExtract_isPPTOn` for this protocol.
-/

public section

namespace VCVioFrontierTest.FischlinExtraction

open Cslib.Probability Fischlin OracleSpec Turing.MultiTapeTM

/-- A Σ-protocol over bits: a transcript is accepted when its response equals its challenge, and
the extractor returns the first response. -/
@[expose] def bitProtocol :
    SigmaProtocol ProbComp Bool Bool Bool Unit Bool Bool fun _ _ => true where
  commit _ _ := pure (false, ())
  respond _ _ _ chal := pure chal
  verify _ _ chal resp := chal == resp
  sim _ := pure false
  extract _ resp _ _ := pure resp

-- With no repetitions there is nothing to search.
example (b : ℕ) (x : Bool) (π : FischlinProof Bool Bool Bool 0)
    (log : QueryLog (fischlinROSpec Bool Bool Bool Bool 0 b Unit)) :
    onlineExtract bitProtocol 0 b Unit x π log = pure none := rfl

-- With an empty log there is nothing to find.
example (ρ b : ℕ) (x : Bool) (π : FischlinProof Bool Bool Bool ρ) :
    onlineExtract bitProtocol ρ b Unit x π [] = pure none := by
  have h : fischlinFindWitness bitProtocol ρ b Unit x π [] = none :=
    List.findSome?_eq_none_iff.mpr fun _ _ => rfl
  rw [onlineExtract_eq_match, h]

/-- One repetition with commitment `true`, challenge `false` and response `false`. -/
abbrev oneProof : FischlinProof Bool Bool Bool 1 := fun _ => (true, false, false)

/-- A logged query of repetition `0` at challenge `true` with response `true`. -/
abbrev secondTranscript : QueryLog (fischlinROSpec Bool Bool Bool Bool 1 1 Unit) :=
  [⟨⟨true, (), [true], 0, true, true⟩, 0⟩]

-- The second transcript is found, beside the proof's own.
example : flatFindWitness bitProtocol (flatView (1, 1) (true, oneProof, secondTranscript)) =
    some (false, false, true, true) := by decide

example : fischlinFindWitness bitProtocol 1 1 Unit true oneProof secondTranscript =
    some (false, false, true, true) := by decide

-- A record tagged with another repetition does not count.
example : flatFindWitness bitProtocol
    ((true, [(true, false, false)], [((true, (), [true], 1, true, true), 0)]) :
      FlatExtractorInput Bool Bool Bool Bool Unit) = none := by decide

-- The hypotheses of the headline hold together for this protocol.
example : IsPPTOn (encExtractorInput encBool encBool encBool encBool encUnit) (encOption encBool)
    fun z => onlineExtract bitProtocol z.1.1 z.1.2 Unit z.2.1 z.2.2.1 z.2.2.2 :=
  onlineExtract_isPPTOn bitProtocol (ComputableInPolyTime.of_finite _)
    (ComputableInPolyTime.of_finite _).isPPTOn

end VCVioFrontierTest.FischlinExtraction
