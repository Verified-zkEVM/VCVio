/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalMemoVerifier
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalSigningLog
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalVerifierClassification
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalMemoSampling
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalMemoVerifier
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOpenExperiment

/-!
# Classifying strong forgeries in the independent-memo reference game

Full-table acceptance without an unopened match implies a structural target hit
or a canonical signature at a covered digest. Strong freshness excludes the
canonical signature at each logged digest address, so the covered case uses a
fresh address. Both event masses use the same reference instrument and sampler.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open ShareGame SplitCharged HiddenVerifier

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
        ∀ tree : Fin forsTrees, GraphStakes.forsIndex (MessageDigest.forsIndices digest) tree ∈
          disclosed served (forsKeyOfDigest digest)

/-- Full-table acceptance and freshness on the open run classify into a target hit
or a fresh covered digest when the verifier made no unopened match. -/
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

open QuantumGame

variable {B : ℕ} {E : QReg}

private noncomputable abbrev openWireMass (a : Adversary B E (PublicKeyCore FIPS205.core))
    (setup : Setup) (base : Bytes → HashOutput) (memo : Bytes → Digest)
    (event : List HashOutput × WireLeaf B E → Prop) : ℝ≥0∞ :=
  let : MeasurableSpace (List HashOutput × WireLeaf B E) := ⊤
  (referenceTerminal QuantumGame.Address.bytes base memo .instruments setup
    (program a setup.pk) []).outcomeMeasure (a.initial.prod (SubState.basis ())) {b | event b}

/-- The open run's forgery causes a structural target match in its full verification. -/
noncomputable def openWireTargetHitMass (a : Adversary B E (PublicKeyCore FIPS205.core))
    (setup : Setup) (base : Bytes → HashOutput) (memo : Bytes → Digest) : ℝ≥0∞ :=
  openWireMass a setup base memo (fun b => VerifierTargetHit setup base (wireOutput B E b.2).1)

/-- The open run's forgery uses a fresh digest address and a covered digest. -/
noncomputable def openWireFreshCoveredDigestMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (setup : Setup)
    (base : Bytes → HashOutput) (memo : Bytes → Digest) : ℝ≥0∞ :=
  openWireMass a setup base memo
    (fun b => FreshCoveredDigest setup base memo b.1 (wireOutput B E b.2).1 (wireOutput B E b.2).2)

/-- At a publicly separated setup, winning mass on the open run with full verification
splits into structural target hits and fresh covered digests. -/
theorem openWireFullVerifierNoHitWinMass_le_targetHit_add_freshCovered
    (a : Adversary B E (PublicKeyCore FIPS205.core))
    (setup : Setup) (base : Bytes → HashOutput) (memo : Bytes → Digest)
    (separate : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root)) :
    openWireFullVerifierNoHitWinMass a setup base memo ≤
      openWireTargetHitMass a setup base memo +
        openWireFreshCoveredDigestMass a setup base memo := by
  let : MeasurableSpace (List HashOutput × WireLeaf B E) := ⊤
  let μ := (referenceTerminal QuantumGame.Address.bytes base memo .instruments setup
    (program a setup.pk) []).outcomeMeasure (a.initial.prod (SubState.basis ()))
  let value := fun (b : List HashOutput × WireLeaf B E) => wireOutput B E b.2
  let win := wireAcceptanceEvent (fun leaf => (wireOutput B E leaf).1) setup
    (wireFresh B E) (fun _ => full setup base) ∩ {b | ¬ VerifierHit base setup b.1 (value b).1}
  let target := {b | VerifierTargetHit setup base (value b).1}
  let coverage := {b | FreshCoveredDigest setup base memo b.1 (value b).1 (value b).2}
  let malformed := {b | ¬ SigningLogTracks setup base memo (value b).2 b.1}
  have hzero : μ malformed = 0 := by
    unfold μ
    rw [DSubInstrument.outcomeMeasure_apply _ _ .of_discrete]
    refine (tsum_congr (g := fun _ => 0) ?_).trans tsum_zero
    intro b
    by_cases bad : b ∈ malformed
    · have hb := referenceTerminal_wireProgram_branch_eq_zero_of_not_tracks separate
        (a.main (Bridge.pkMap setup.pk)) [] (signingLogTracks_empty setup base memo) b bad
      rw [hb, LinearMap.zero_apply, Matrix.trace_zero, Complex.zero_re,
        ENNReal.ofReal_zero, zero_mul]
    · simp [Set.indicator_of_notMem bad]
  have inc : win ⊆ (target ∪ coverage) ∪ malformed := by
    intro b hb
    by_cases bad : b ∈ malformed
    · exact Or.inr bad
    · exact Or.inl (targetHit_or_freshCoveredDigest_of_fullAccept separate
        (not_not.mp bad) hb.1.2 hb.1.1 hb.2)
  change μ win ≤ μ target + μ coverage
  exact (measure_mono inc).trans ((measure_union_le _ _).trans
    (by rw [hzero, add_zero]; exact measure_union_le _ _))

open Classical in
/-- Structural target-hit mass on the independent-memo reference sampler. -/
noncomputable def meanPrefixSeparatedVerifierTargetHitMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) : ℝ≥0∞ :=
  meanIndependentMemoMass D fun setup base memo =>
    if ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root) then
      openWireTargetHitMass a setup base memo
    else 0

open Classical in
/-- Fresh covered digest mass on the independent-memo reference sampler. -/
noncomputable def meanPrefixSeparatedFreshCoveredDigestMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) : ℝ≥0∞ :=
  meanIndependentMemoMass D fun setup base memo =>
    if ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root) then
      openWireFreshCoveredDigestMass a setup base memo
    else 0

/-- The residual stock-game bound is controlled by the two classified event masses
on the same independently sampled memo and canonical reference execution. -/
theorem meanPrefixSeparatedFullVerifierNoHitWinMass_le_targetHit_add_freshCovered
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) :
    meanPrefixSeparatedFullVerifierNoHitWinMass a D ≤
      meanPrefixSeparatedVerifierTargetHitMass a D +
        meanPrefixSeparatedFreshCoveredDigestMass a D := by
  classical
  unfold meanPrefixSeparatedFullVerifierNoHitWinMass meanPrefixSeparatedVerifierTargetHitMass
    meanPrefixSeparatedFreshCoveredDigestMass meanIndependentMemoMass
  dsimp only
  let : MeasurableSpace (Digest × MemoDraw D) := ⊤
  rw [← lintegral_add_right _ .of_discrete]
  apply lintegral_mono
  intro data
  dsimp only
  split_ifs with possible
  · exact zero_le
  · exact openWireFullVerifierNoHitWinMass_le_targetHit_add_freshCovered a _ _ _ possible

end SLHDSA.SHAKE128s.CanonicalOverlay
