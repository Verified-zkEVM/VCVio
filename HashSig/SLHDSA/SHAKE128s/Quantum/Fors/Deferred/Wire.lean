/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Transport
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Sampling
import all HashSig.SLHDSA.SHAKE128s.Quantum.Classification.SigningLog
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Hybrid
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Structural.ForgeryEvents
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.FirstFrameSigning
import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.SigningCore

/-!
# Deferred signing in the stock fresh covered-digest experiment

The terminal observer obtains the nonce of each signed frame from a logged
signature. It requires no access to the unseen suffix tape. The signer can
therefore draw its memo cells at their first requests through the entire run.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame ForsCoverage RandomizerGate
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

open Classical in
/-- Read the nonce of a signed frame from an entry in the wire log, using zero
when no parsed signature is available. -/
noncomputable def loggedNonce (log : Game.SigningLog) (f : Bytes) : Digest :=
  if h : ∃ e ∈ log, e.1.frame = some f then
    ((h.choose.2.bind Signature.fromBytes?).map Signature.randomizer).getD 0
  else 0

private theorem loggedNonce_of_reply (log : Game.SigningLog) (f : Bytes)
    (has : ∃ e ∈ log, e.1.frame = some f) (sig : Signature)
    (reply : has.choose.2 = some sig.toBytes) :
    loggedNonce log f = sig.randomizer := by
  classical
  rw [loggedNonce, dite_eq_left has, reply, Option.bind_some, Signature.fromBytes_toBytes,
    Option.map_some, Option.getD_some]

/-- On a signing log that tracks the memo, the logged nonce of a signed frame is its memo
nonce: the logged reply is the assembled signature, whose randomizer is the memo value. -/
theorem loggedNonce_eq_memo {setup : Setup} {base : Bytes → HashOutput} {memo : Bytes → Digest}
    {log : Game.SigningLog} {served : List HashOutput} (tracks : SigningLogTracks setup base memo
      log served) {f : Bytes} (has : ∃ e ∈ log, e.1.frame = some f) :
    loggedNonce log f = memo f := by
  classical
  let word := base (Hashing.messageInput (memo f) setup.pk f)
  let sig := cellSig setup.warm setup.sk (memo f) word
  have reply : has.choose.2 = some sig.toBytes := by
    have h := tracks.2 _ has.choose_spec.1
    rw [signingResult, drawSigningDigest, has.choose_spec.2, assembleSignature] at h
    exact h
  exact (loggedNonce_of_reply log f has sig reply).trans
    (cellSig_randomizer setup.warm setup.sk (memo f) word)

/-- On a signing log that tracks the memo, reading the signed digest addresses with the logged
nonces gives the same FreshCoveredDigest event as reading them with the memo. -/
theorem freshCoveredDigest_loggedNonce_iff {setup : Setup} {base : Bytes → HashOutput}
    {memo : Bytes → Digest} {log : Game.SigningLog} {served : List HashOutput}
    (tracks : SigningLogTracks setup base memo log served) (forge : Game.Forgery) :
    FreshCoveredDigest setup base (loggedNonce log) served forge log ↔
      FreshCoveredDigest setup base memo served forge log := by
  have eq (i : Bytes) : LoggedDigestAddress setup.pk (loggedNonce log) log i ↔
      LoggedDigestAddress setup.pk memo log i := by
    constructor <;> rintro ⟨e, he, f, hf, hi⟩ <;> refine ⟨e, he, f, hf, ?_⟩ <;>
      simpa only [loggedNonce_eq_memo tracks ⟨e, he, hf⟩] using hi
  simp only [FreshCoveredDigest, eq]

variable {B : ℕ} {E : QReg} (D : Finset Bytes)
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)

/-- The terminal coverage call that reads each signed frame's nonce from the returned log. -/
noncomputable def finishLogged {W : QReg} (U : QReg)
    (y : QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog) U) (h : List HashOutput) :=
  finishCoverage D setup (loggedNonce y.2.2) U y h

/-- At the adversary's own register, `finishLogged` runs the terminal coverage call on the
returned forgery and log, with the nonces read from that log. -/
theorem finishLogged_mk {W : QReg} (forge : Game.Forgery) (log : Game.SigningLog)
    (h : List HashOutput) :
    finishLogged D setup W ⟨rfl, forge, log⟩ h =
      terminalCoverageCall D W setup (loggedNonce log) h forge log := by
  unfold finishLogged finishCoverage
  rfl

private noncomputable def loggedProgram (a : Adversary B E (PublicKeyCore FIPS205.core))
    (memo : Bytes → Digest) :=
  compileCoverage D inside setup memo (finishLogged D setup)
    (wireProgram (a.main (Bridge.pkMap setup.pk)) []) []

private theorem bind_eq_on_live {A : Type*} [Fintype A] {ι β : Type*}
    {U : ι → Type*} [∀ i, Fintype (U i)] {W : Type*} [Fintype W]
    (p : DSubInstrument A ι U) (k l : ∀ i, SubInstrument (U i) W β)
    (eqv : ∀ i, p.branch i ≠ 0 → k i = l i) : p.bind k = p.bind l := by
  apply DSubInstrument.ext
  funext b
  apply LinearMap.ext
  intro M
  rw [DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply]
  apply tsum_congr
  intro i
  by_cases h : p.branch i = 0
  · simp [h]
  · rw [eqv i h]

private theorem loggedProgram_fixed (a : Adversary B E (PublicKeyCore FIPS205.core))
    (memo : Bytes → Digest) (H : D → DigestBits)
    (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root)) :
    (additiveOracleRuntime H).run₂ .instruments (loggedProgram D inside setup a memo) =
      (additiveOracleRuntime H).run₂ .instruments (wireCoverageProgram D inside setup memo a) := by
  let x := wireProgram (a.main (Bridge.pkMap setup.pk)) []
  refine (run₂_compileCoverage D inside setup memo H sep (finishLogged D setup) x []).trans ?_
  refine Eq.trans ?_ (run₂_compileCoverage D inside setup memo H sep
    (finishCoverage D setup memo) x []).symm
  apply bind_eq_on_live
  rintro ⟨h, U, ⟨rfl, forge, log⟩⟩ live
  have tracks : SigningLogTracks setup (rawBase D H) memo log h :=
    signingLogTracks_of_branch_ne_zero sep (a.main (Bridge.pkMap setup.pk))
      (h, ⟨_, ⟨rfl, forge, log⟩⟩) live
  change (additiveOracleRuntime H).run₂ .instruments
      (terminalCoverageCall D _ setup (loggedNonce log) h forge log) =
    (additiveOracleRuntime H).run₂ .instruments (terminalCoverageCall D _ setup memo h forge log)
  rw [run₂_terminalCoverageCall, run₂_terminalCoverageCall,
    propext (freshCoveredDigest_loggedNonce_iff tracks forge)]

private theorem loggedProgram_compressed (a : Adversary B E (PublicKeyCore FIPS205.core))
    (memo : Bytes → Digest) (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root)) :
    (compressedRuntime D DigestBits).evalDist₂ .instruments
        (loggedProgram D inside setup a memo) a.initial =
      (compressedRuntime D DigestBits).evalDist₂ .instruments
        (wireCoverageProgram D inside setup memo a) a.initial := by
  rw [outcomeLaw₂_compressedRuntime, outcomeLaw₂_compressedRuntime,
    qromEvalDist₂_eq_sum, qromEvalDist₂_eq_sum]
  apply congrArg (fun z : Measure Bool => _ • z)
  apply Finset.sum_congr rfl
  intro H _
  exact congrArg (fun inst => inst.outcomeMeasure (a.initial.prod (additiveOracleRuntime H).init))
    (loggedProgram_fixed D inside setup a memo H sep)

/-- Run the wire adversary with an empty nonce cache and an empty compressed
database. The terminal read uses the actual returned log to test freshness. -/
noncomputable def deferredWireMass (S : Finset Bytes)
    (a : Adversary B E (PublicKeyCore FIPS205.core)) : ℝ≥0∞ :=
  let R := compressedRuntime D DigestBits
  deferredMemoRun D inside setup R S
    (fun U y h σ => (R.run₂ .instruments (finishLogged D setup U y h)).outcomeMeasure σ {true})
    (wireProgram (a.main (Bridge.pkMap setup.pk)) []) (fun _ => none) [] (a.initial.prod R.init)

/-- `deferredWireMass` runs the deferred memo run on the wire program with the logged
terminal call. -/
theorem deferredWireMass_eq (S : Finset Bytes)
    (a : Adversary B E (PublicKeyCore FIPS205.core)) :
    deferredWireMass D inside setup S a =
      deferredMemoRun D inside setup (compressedRuntime D DigestBits) S
        (fun U y h σ => ((compressedRuntime D DigestBits).run₂ .instruments
          (finishLogged D setup U y h)).outcomeMeasure σ {true})
        (wireProgram (a.main (Bridge.pkMap setup.pk)) []) (fun _ => none) []
        (a.initial.prod (compressedRuntime D DigestBits).init) := by
  unfold deferredWireMass
  rfl

/-- On a separated setup the deferred execution has exactly the average success
of the presampled compressed program, with its original finite suffix domain. -/
theorem deferredWireMass_eq_tape (S : Finset Bytes)
    (a : Adversary B E (PublicKeyCore FIPS205.core))
    (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root)) :
    deferredWireMass D inside setup S a =
      letI : MeasurableSpace (S → HashOutput) := ⊤
      ∫⁻ t, (compressedRuntime D DigestBits).evalDist₂ .instruments
        (wireCoverageProgram D inside setup (signingTapeMemo S t) a) a.initial {true}
        ∂𝒟[$ᵗ (S → HashOutput)] := by
  classical
  let : MeasurableSpace (S → HashOutput) := ⊤
  let R := compressedRuntime D DigestBits
  let x := wireProgram (a.main (Bridge.pkMap setup.pk)) []
  rw [lintegral_evalDist_eq_tsum]
  have exactRun := deferredMemoRun_eq_completed D inside setup R S {true}
    (measurableSet_singleton _)
    (finishLogged D setup) x (fun _ => none) [] (a.initial.prod R.init)
  simp only [NonceCache.complete_empty] at exactRun
  refine exactRun.trans ?_
  apply tsum_congr
  intro t
  apply congrArg (Pr{let y ← ($ᵗ (S → HashOutput) : ProbComp _)}[y = t] * ·)
  exact congrArg (fun μ : Measure Bool => μ {true})
    (loggedProgram_compressed D inside setup a (signingTapeMemo S t) sep)

open Classical in
/-- Joint winning mass on separated public setups. The only classical draws
outside the adaptive run are the public seed and the graph labels. -/
noncomputable def deferredFreshCoveredDigestMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) : ℝ≥0∞ :=
  let F := forgeryFrameDomain a
  let inside := fun x => subset_closeRandomizerDomain F (Address.mem_forgeryFrameDomain a x)
  letI : MeasurableSpace Digest := ⊤
  letI : MeasurableSpace (Cells × Padding) := ⊤
  ∫⁻ seed, ∫⁻ labels : Cells × Padding,
    let setup : Setup := ⟨seed, seed, labels⟩
    if ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root) then
      deferredWireMass (closeRandomizerDomain F) inside setup (suffixDomain F) a
    else 0
    ∂𝒟[$ᵗ (Cells × Padding)] ∂𝒟[$ᵗ Digest]

/-- The residual in the stock security theorem equals the success mass with
classical nonces drawn at first signing requests and reused on repeats. -/
theorem meanPrefixSeparatedFreshCoveredDigestMass_eq_deferred
    (a : Adversary B E (PublicKeyCore FIPS205.core)) :
    meanPrefixSeparatedFreshCoveredDigestMass a (forgeryFrameDomain a) =
      deferredFreshCoveredDigestMass a := by
  classical
  rw [meanPrefixSeparatedFreshCoveredDigestMass_eq_compressed]
  unfold compressedFreshCoveredDigestMass deferredFreshCoveredDigestMass
  dsimp only
  let F := forgeryFrameDomain a
  let : MeasurableSpace Digest := ⊤
  let : MeasurableSpace (suffixDomain F → HashOutput) := ⊤
  let : MeasurableSpace (Cells × Padding) := ⊤
  refine lintegral_congr fun seed => ?_
  rw [lintegral_lintegral_swap (by exact Measurable.of_discrete.aemeasurable)]
  refine lintegral_congr fun labels => ?_
  let setup : Setup := ⟨seed, seed, labels⟩
  by_cases sep : ¬ HashSeparation.Possible (seed, (⟨seed, seed, labels⟩ : Setup).pk.root)
  · simp only [sep]
    exact (deferredWireMass_eq_tape _ _ setup _ a sep).symm
  · simp only [ite_eq_right sep, lintegral_zero]

end SLHDSA.SHAKE128s.CanonicalOverlay
