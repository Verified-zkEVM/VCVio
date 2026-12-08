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
extractor returns the first response. The flat search evaluates through an ordinary import and
finds a logged second transcript of the one repetition. The last example supplies the hypotheses
of `Fischlin.onlineExtract_isPPTOn` for this protocol. The first example fails if the flat search
misses the logged record, returns other fields or returns the two transcripts in the other order;
the last fails if the headline needs a hypothesis that this protocol does not meet. The scan's own
edge cases, including records tagged with another repetition, are checked against the root
extractor in `VCVioTest/FischlinExtraction.lean`.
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

/-- One repetition with commitment `true`, challenge `false` and response `false`. -/
abbrev oneProof : FischlinProof Bool Bool Bool 1 := fun _ => (true, false, false)

/-- A logged query of repetition `0` at challenge `true` with response `true`. -/
abbrev secondTranscript : QueryLog (fischlinROSpec Bool Bool Bool Bool 1 1 Unit) :=
  [⟨⟨true, (), [true], 0, true, true⟩, 0⟩]

-- The second transcript is found, beside the proof's own.
example : flatFindWitness bitProtocol (flatView (1, 1) (true, oneProof, secondTranscript)) =
    some (false, false, true, true) := by decide

-- The hypotheses of the headline hold together for this protocol.
example : IsPPTOn (encExtractorInput encBool encBool encBool encBool encUnit) (encOption encBool)
    fun z => onlineExtract bitProtocol z.1.1 z.1.2 Unit z.2.1 z.2.2.1 z.2.2.2 :=
  onlineExtract_isPPTOn bitProtocol (ComputableInPolyTime.of_finite _)
    (ComputableInPolyTime.of_finite _).isPPTOn

end VCVioFrontierTest.FischlinExtraction
