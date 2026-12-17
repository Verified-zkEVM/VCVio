/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceDomain
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.RandomizerAlias
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.WireObservation
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.WireObservation

/-!
# Honest operations on the framed signing tape

The public seed check keeps randomizer inputs outside the canonical cache.
The other two stops protect the message digest reads of signing and verification.
The statements compare individual operations for fixed tables and include parsing failures.
-/

public section
open OracleComp OracleSpec
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire

variable (setup : Setup) (tape base : Bytes → HashOutput)
local notation "patch" => framedPatch tape setup.prf setup.publicSeed base

private theorem full_agree (x : Bytes)
    (avoid : ¬ ∃ f, x = Hashing.randomizerInput setup.prf setup.publicSeed f) :
    full setup patch x = full setup base x := by
  rw [full, full, framedPatch_of_not_randomizerInput _ _ _ _ avoid]

/-- On each covered frame the canonical signer obtains the memo randomizer from the
patched raw table, independently of the answers on the other frames. -/
theorem stockMemo_eq_signingTapeMemo {S : Finset Bytes} (t : S → HashOutput)
    (different : some setup.publicSeed ≠ some setup.prf)
    {f : Bytes} (hf : f ∈ S) (zero : f.head? = some 0) (entry : tape f = t ⟨f, hf⟩) :
    stockMemo setup patch f = signingTapeMemo S t f := by
  rw [stockMemo_eq_baseMemo setup _ (fun h => different (congrArg some h.symm)),
    baseMemo, framedPatch_randomizerInput _ _ _ _ zero, entry, signingTapeMemo_eq]
  simp [OracleComp.extendTable, hf]

/-- Outside the seed and request stops the stock signer can use the independent memo
and the original table. Both the digest and the signature bytes agree. -/
theorem signingResult_eq_of_slice_live {S : Finset Bytes} (t : S → HashOutput)
    (m : Message) (entry : ∀ f, m.frame = some f → ∃ hf : f ∈ S, tape f = t ⟨f, hf⟩)
    (different : some setup.publicSeed ≠ some setup.prf)
    (live : m.frame.map (signingTapeMemo S t) ≠ some setup.prf) :
    signingResult (stockMemo setup patch) setup (full setup patch) m =
      signingResult (signingTapeMemo S t) setup (full setup base) m := by
  have same := drawSigningDigest_eq_of_no_prf_alias (full setup patch) (full setup base)
    setup.prf setup.publicSeed setup.pk (signingTapeMemo S t) m (full_agree setup tape base)
    (fun f hf he => live (by rw [hf, Option.map_some, he]))
  unfold signingResult
  rw [← same]
  cases hf : m.frame with
  | none => simp [drawSigningDigest, hf]
  | some f =>
    obtain ⟨mem, eq⟩ := entry f hf
    have e := stockMemo_eq_signingTapeMemo setup tape base t different mem
      (head?_eq_of_frame_eq_some hf) eq
    simp only [drawSigningDigest, hf, Option.map_some, e]

/-- Outside the seed and submission stops, the patch preserves the wire verifier's
decision, even for malformed signatures. -/
theorem wireVerifyResult_eq_of_slice_live (y : Game.Forgery)
    (different : some setup.publicSeed ≠ some setup.prf)
    (live : submittedNonce y ≠ some setup.prf) :
    HiddenVerifier.wireVerifyResult (QueryCache.ofFn fun x => some (full setup patch x))
        setup.pk y.message y.signature =
      HiddenVerifier.wireVerifyResult (QueryCache.ofFn fun x => some (full setup base x))
        setup.pk y.message y.signature := by
  apply HiddenVerifier.wire_verify_eq_of_no_prf_alias _ _ _ _ _ setup.prf setup.publicSeed
    (fun h => different (congrArg some h.symm))
  · intro parsed h he
    exact live (by rw [submittedNonce, h, Option.map_some, he])
  · exact full_agree setup tape base

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
