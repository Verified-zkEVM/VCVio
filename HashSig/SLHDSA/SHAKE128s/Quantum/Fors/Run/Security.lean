/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.GuardBudget
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.FreshBudget
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunBudget
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.TerminalBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Wire
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Transport
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LoadGuard
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LiveBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.GuardBudget

/-!
# FORS coverage during adaptive signing

`deferredFreshCoveredDigestMass_le_loadGuardEnvelope` bounds the probability
that the output names a fresh digest address and selects only FORS leaves
disclosed during signing. The load guard stops a run when any FORS tree has
disclosed 41 distinct leaves. The proof adds the probability of reaching that
condition to the mass of the event on branches that remain within the guard.

`advantage_le_loadGuardEnvelope` combines this bound with the comparison of
oracle tables and the structural search bound. `loadGuardEnvelope_le_moment`
supplies the FORS estimate for the closed-form security theorem.
-/

public section

open Quantum MeasureTheory OracleComp
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open AdaptiveFors ForsCoverage QuantumGame RandomizerGate
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg}

/-- On branches that remain within the load guard, the stock wire payoff is
bounded by the live continuation envelope. -/
theorem deferredWireLiveMass_le
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (setup : Setup) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    let F := forgeryFrameDomain a
    let D := closeRandomizerDomain F
    let inside := fun x => subset_closeRandomizerDomain F (Address.mem_forgeryFrameDomain a x)
    deferredWireLiveMass D inside setup (suffixDomain F) a ≤
      ENNReal.ofReal (liveEnvelope q s) := by
  intro F D inside
  let scope : SigningScope D setup.pk (suffixDomain F) := wireSigningScope a setup.pk
  let budget : DeferredBudget inside setup scope := {
    value := fun _ r n c h ρ => ((liveBudget scope r n c h ρ).bound liveRate r) ^ (2 : ℝ)
    local_le := liveValue_local_le scope
    direct_le := liveValue_direct_le inside setup scope
    relabel_le := liveValue_relabel_le scope
    fresh_le := liveValue_fresh_le inside setup scope }
  let W := QReg.of (Workspace B E)
  let Z := QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog)
  let P (c : NonceCache) (U : QReg) (y : Z U) :=
    NonceLogTracks c y.2.2 ∧
      ∀ f, y.2.1.message.frame = some f → f ∈ referenceForgeryFrames a
  let R := compressedRuntime D DigestBits
  let finish : CoveragePayoff D Z := fun U y h ρ =>
    (R.run₂ .instruments (finishLogged D setup U y h)).outcomeMeasure ρ {true}
  let initial := a.initial.prod R.init
  have finishBound U r n c h ρ y records (hn : n ≤ 2 ^ 64)
      (live : servedLoadGuard h = false) (track : P c U y)
      (history : RecordedSigningHistory D setup records c h ρ.matrix) :
      finish U y h ρ ≤ budget.value U r n c h ρ := by
    obtain ⟨rfl, forge, log⟩ := y
    change NonceLogTracks c log ∧ _ at track
    obtain ⟨logTrack, frameCover⟩ := track
    change ((compressedRuntime D DigestBits).run₂ .instruments
        (terminalCoverageCall D W setup (loggedNonce log) h forge log)).outcomeMeasure ρ {true}
      ≤ ((liveBudget scope r n c h ρ).bound liveRate r) ^ (2 : ℝ)
    apply terminalCoverageCall_le_liveBudget setup scope r n c h forge log ρ
      history.total hn live logTrack
    intro f sig framed _
    exact subset_closeRandomizerDomain F
      (messageInput_mem_forgeryFrameDomain (a := a) (frameCover f framed) sig.randomizer setup.pk)
  let p := a.main (Bridge.pkMap setup.pk)
  have liveBound := stoppedDeferredMemoRun_le_of_budget inside setup scope budget
    (A := W) (Z := Z) P
    (fun _ _ => 0) finish (fun _ _ => zero_le)
    (fun U y h ρ => outcomeMeasure_le_trace _ ρ {true})
    (fun _ _ _ _ _ _ _ => zero_le) finishBound
    (p := wireProgram p []) (wireSigningScope_cover a setup.pk) (r := q) (s := s) (n := s)
    (wireProgram_queryBound p [] (cap _)) (wireProgram_signingBound p [] (cap _))
    le_rfl hs (c := fun _ => none) (h := [])
    (recordedSigningHistory_init D setup (A := W) a.initial)
    (wireProgram_forsTerminal_valid setup a)
  change stoppedDeferredMemoRun D inside setup R (suffixDomain F) servedLoadGuard
    (fun _ _ => 0) finish (wireProgram p []) (fun _ => none) [] initial ≤ _
  exact liveBound.trans (liveBudget_init_le scope q s hs (A := W) a.initial)

/-- Initial live envelope plus the guard-crossing charge at the direct-query cap. -/
noncomputable def loadGuardEnvelope (q s : ℕ) : ℝ :=
  liveEnvelope q s + (2 / 2 ^ 60 + 5 * (q : ℝ) / 2 ^ 128)

/-- The FORS bound in terms of the mean coverage from an empty signing history.
`loadGuardEnvelope_le_moment` gives a numerical comparison uniform over signing caps up to
`2⁶⁴`. -/
theorem loadGuardEnvelope_eq (q s : ℕ) :
    let reserve : ℝ := 5 * (q : ℝ) / 2 ^ 128
    loadGuardEnvelope q s =
      (Real.sqrt reserve + ((q : ℝ) * Real.sqrt 12 + 1) *
        Real.sqrt (2 * liveMean s [] + 5 * (q : ℝ) / 2 ^ 219)) ^ 2 +
        (2 / 2 ^ 60 + reserve) := by
  dsimp only
  rw [loadGuardEnvelope, liveEnvelope, guardRate, liveScale,
    show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [show 5 / (2 : ℝ) ^ 128 * (q : ℝ) = 5 * (q : ℝ) / 2 ^ 128 by ring,
    show 5 / (2 : ℝ) ^ 128 * (1 / 2 ^ 91) * (q : ℝ) = 5 * (q : ℝ) / 2 ^ 219 by ring]

private theorem ofReal_guardEnvelope (q : ℕ) :
    ENNReal.ofReal (2 / 2 ^ 60 + 5 * (q : ℝ) / 2 ^ 128) =
      (2 : ℝ≥0∞) / 2 ^ 60 + 5 * q / 2 ^ 128 := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]

/-- The measured fresh covered-digest event is bounded by the live envelope
and the actual crossing charge on every public setup. -/
theorem deferredWireMass_le_loadGuardEnvelope
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (setup : Setup) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    let F := forgeryFrameDomain a
    let D := closeRandomizerDomain F
    let inside := fun x => subset_closeRandomizerDomain F (Address.mem_forgeryFrameDomain a x)
    deferredWireMass D inside setup (suffixDomain F) a ≤
      ENNReal.ofReal (loadGuardEnvelope q s) := by
  intro F D inside
  refine (deferredWireMass_le_guard_add_live D inside setup (suffixDomain F) a).trans ?_
  refine (add_le_add (deferredWireGuardMass_le a setup cap hs)
    (deferredWireLiveMass_le a setup cap hs)).trans_eq ?_
  rw [loadGuardEnvelope, ENNReal.ofReal_add (by unfold liveEnvelope; positivity) (by positivity),
    ofReal_guardEnvelope, add_comm]

/-- The averaged stock deferred fresh covered-digest mass obeys the load-guard
envelope for any finite direct-query window and a bounded signing horizon. -/
theorem deferredFreshCoveredDigestMass_le_loadGuardEnvelope
    (a : Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    deferredFreshCoveredDigestMass a ≤ ENNReal.ofReal (loadGuardEnvelope q s) := by
  classical
  let : MeasurableSpace Digest := ⊤
  let : MeasurableSpace (Cells × Padding) := ⊤
  unfold deferredFreshCoveredDigestMass
  dsimp only
  let bound := ENNReal.ofReal (loadGuardEnvelope q s)
  calc
    _ ≤ ∫⁻ _ : Digest, ∫⁻ _ : Cells × Padding, bound
          ∂𝒟[$ᵗ (Cells × Padding)] ∂𝒟[$ᵗ Digest] := by
      refine lintegral_mono fun seed => lintegral_mono fun labels => ?_
      split
      · exact deferredWireMass_le_loadGuardEnvelope a ⟨seed, seed, labels⟩ cap hs
      · exact zero_le
    _ = _ := by simp only [lintegral_const, evalDist_apply_univ_eq_one, mul_one, bound]

/-- The stopped FORS envelope is bounded by a closed expression using the
independent-disclosure moment at signing caps up to `2⁶⁴`. -/
theorem loadGuardEnvelope_le_moment (q : ℕ) {s : ℕ} (hs : s ≤ 2 ^ 64) :
    let reserve : ℝ := 5 * (q : ℝ) / 2 ^ 128
    loadGuardEnvelope q s ≤
      (Real.sqrt reserve + ((q : ℝ) * Real.sqrt 12 + 1) *
        Real.sqrt (2 * (20732504062 / 2 ^ 168) + 5 * (q : ℝ) / 2 ^ 219)) ^ 2 +
        (2 / 2 ^ 60 + reserve) := by
  dsimp only
  have mean : liveMean s [] ≤ 20732504062 / 2 ^ 168 := by
    rw [liveMean, servedDisclosures_empty,
      show liveParse = (fun y => MessageDigest.parse (bitsEquiv.symm y)) from rfl]
    exact meanCandidatePotential_empty_le_moment bitsEquiv.symm s hs
  rw [loadGuardEnvelope_eq]
  gcongr

/-- At the benchmark caps, the stopped FORS envelope is below `2⁻³³`. -/
theorem loadGuardEnvelope_lt_at_benchmark {q s : ℕ} (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64) :
    loadGuardEnvelope q s < 1 / 2 ^ 33 := by
  have query : (q : ℝ) ≤ 2 ^ 48 := by exact_mod_cast hq
  have reserve : 5 * (q : ℝ) / 2 ^ 128 ≤ 5 / 2 ^ 80 := by linarith only [query]
  have aux : 2 * (20732504062 / 2 ^ 168) + 5 * (q : ℝ) / 2 ^ 219 ≤ (25 / 2 ^ 71) ^ 2 := by
    linarith only [query]
  have rootReserve : Real.sqrt (5 * (q : ℝ) / 2 ^ 128) ≤ 3 / 2 ^ 40 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · linarith only [reserve]
  have rootAux : Real.sqrt (2 * (20732504062 / 2 ^ 168) + 5 * (q : ℝ) / 2 ^ 219) ≤ 25 / 2 ^ 71 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, aux⟩
  have rootRate : Real.sqrt 12 ≤ 7 / 2 := Real.sqrt_le_iff.mpr (by norm_num)
  refine (loadGuardEnvelope_le_moment q hs).trans_lt ?_
  calc
    _ ≤ ((3 : ℝ) / 2 ^ 40 + ((2 : ℝ) ^ 48 * (7 / 2) + 1) * (25 / 2 ^ 71)) ^ 2 +
          (2 / 2 ^ 60 + 5 / 2 ^ 80) := by gcongr
    _ < _ := by norm_num

/-- Stock strong-forgery advantage in the quantum random-oracle model, with
the fresh covered-digest contribution discharged by the stopped FORS run. -/
theorem advantage_le_loadGuardEnvelope
    (a : Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    QuantumGame.advantage a ≤
      ((ENNReal.ofReal (loadGuardEnvelope q s) +
          (((3929 : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
            2 * (q : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) +
          3929 / 2 ^ 128 + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
        2 * (q : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  refine (advantage_le_forgeryFrameFreshDigestMass a q s cap).trans ?_
  rw [meanPrefixSeparatedFreshCoveredDigestMass_eq_deferred]
  have mass := deferredFreshCoveredDigestMass_le_loadGuardEnvelope a cap hs
  gcongr

end SLHDSA.SHAKE128s.CanonicalOverlay
