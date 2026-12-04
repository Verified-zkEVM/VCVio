/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.SigningLog
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.VerifierClassification

/-!
# Fresh digest addresses at termination

The signing log identifies the exact replies and the digests disclosed during signing.
`targetHit_or_freshCoveredDigest_of_terminal_branch` classifies accepted forgeries
on nonzero terminal branches of the open run. The theorem uses public-prefix
separation, strong freshness, and the absence of an unopened verifier hit.
Public-prefix separation means that the public seed and root together cannot
encode a bounded structural address. An unopened hit is a verifier query that matches a value
that the open oracle table has yet to disclose.
-/

public section

open Quantum OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open CanonicalAvailability HiddenVerifier QuantumGame

/-- The forgery names a digest address absent from the signing log, and every
leaf selected by that digest was disclosed by earlier signing responses. -/
@[expose]
def FreshCoveredDigest (setup : Setup) (base : Bytes → HashOutput) (memo : Bytes → Digest)
    (served : List HashOutput) (forge : Game.Forgery) (log : Game.SigningLog) : Prop :=
  ∃ (frame : Bytes) (sig : Signature),
    forge.message.frame = some frame ∧ Signature.fromBytes? forge.signature = some sig ∧
      let input := Hashing.messageInput sig.randomizer setup.pk frame
      let digest := base input
      ¬ LoggedDigestAddress setup.pk memo log input ∧
        ∀ tree : Fin forsTrees, forsIndex (MessageDigest.forsIndices digest) tree ∈
          disclosed served (HonestProbes.forsKeyOf digest)

/-- Assume public-prefix separation and a signing log that tracks the replies and disclosed
digests. Assume the full-table verifier accepts a fresh forgery and avoids inputs that match
unopened values. Then the forgery yields a structural target match or a fresh covered digest. -/
theorem targetHit_or_freshCoveredDigest_of_fullAccept {setup : Setup} {base : Bytes → HashOutput}
    {memo : Bytes → Digest} {served : List HashOutput} {forge : Game.Forgery}
    {log : Game.SigningLog}
    (separate : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (tracks : SigningLogTracks setup base memo log served)
    (accept : wireVerifyResult (QueryCache.ofFn (some ∘ full setup base))
      setup.pk forge.message forge.signature = true)
    (fresh : Game.Fresh log forge) (noHit : ¬ VerifierHit base setup served forge) :
    VerifierTargetHit setup base forge ∨ FreshCoveredDigest setup base memo served forge log := by
  have openAccept :=
    (wire_verify_eq_of_not_verifierHit base setup served forge noHit).symm.trans accept
  rcases cases_of_openVerifierAccept setup base served forge separate openAccept with
      hit | target | ⟨frame, sig, framed, parsed, canonical, covered⟩
  · exact False.elim (noHit hit)
  · exact Or.inl target
  · exact Or.inr ⟨frame, sig, framed, parsed,
      not_loggedDigestAddress_of_canonical tracks fresh framed parsed canonical, covered⟩

/-- Assume public-prefix separation. On a nonzero terminal branch of the open run, the
signing log tracks the replies and disclosed digests. Assume the full-table verifier accepts a
fresh forgery and avoids inputs that match unopened values. Then the forgery yields a
structural target match or a fresh covered digest. -/
theorem targetHit_or_freshCoveredDigest_of_terminal_branch {B : ℕ} {E : QReg}
    {setup : Setup} {base : Bytes → HashOutput} {memo : Bytes → Digest}
    (separate : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (p : Program B E)
    (b : List HashOutput × (Σ u, QuantumComp₂.Leaf (QReg.of (Workspace B E))
      (Game.Forgery × Game.SigningLog) u))
    (nonzero : (referenceTerminal QuantumGame.Address.bytes base memo .instruments setup
      (wireProgram p []) []).branch b ≠ 0)
    (accept : wireVerifyResult (QueryCache.ofFn (some ∘ full setup base))
      setup.pk b.2.2.2.1.message b.2.2.2.1.signature = true)
    (fresh : Game.Fresh b.2.2.2.2 b.2.2.2.1)
    (noHit : ¬ VerifierHit base setup b.1 b.2.2.2.1) :
    VerifierTargetHit setup base b.2.2.2.1 ∨
      FreshCoveredDigest setup base memo b.1 b.2.2.2.1 b.2.2.2.2 := by
  have tracks : SigningLogTracks setup base memo b.2.2.2.2 b.1 := by
    by_contra bad
    exact nonzero (referenceTerminal_wireProgram_branch_eq_zero_of_not_tracks
      separate p [] (signingLogTracks_empty setup base memo) b bad)
  exact targetHit_or_freshCoveredDigest_of_fullAccept separate tracks accept fresh noHit

end SLHDSA.SHAKE128s.CanonicalOverlay
