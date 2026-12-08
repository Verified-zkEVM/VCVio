/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LiveBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LiveBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.SigningPort
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.SigningState
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LoadGuard
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.History
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.QueryState

/-!
# Live continuation after a fresh signing request

The nonce and reply together index the children of the signing step.
Both expected potentials contract after the first signing of a frame.
The continuation combines the root bounds with the actual nonce weights.
-/

public section

open Quantum Matrix OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay
open AdaptiveFors QuantumGame ForsCoverage

variable {B : ℕ} {D : Finset Bytes} {S : Finset Bytes}

private theorem weight_with_reserve {A : QReg} (mask : Finset D) (r : ℕ)
    (score : Database D DigestBits → ℝ) (nonneg : ∀ db, 0 ≤ score db)
    (coeff : ℝ) (hcoeff : 0 ≤ coeff) (ρ : SubState (A × Database D DigestBits)) :
    ENNReal.ofReal (databaseWeight score ρ.matrix) + ENNReal.ofReal coeff * reserve mask r ρ =
      ENNReal.ofReal (databaseWeight (fun db => score db + coeff * occupiedCount mask db)
        ρ.matrix) + ENNReal.ofReal coeff * r * traceMass ρ := by
  have split : databaseWeight (fun db => score db + coeff * occupiedCount mask db) ρ.matrix =
      databaseWeight score ρ.matrix + coeff * databaseWeight (occupiedCount mask) ρ.matrix := by
    simp only [databaseWeight, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [split, ENNReal.ofReal_add (databaseWeight_nonneg _ nonneg ρ.posSemidef)
    (mul_nonneg hcoeff (databaseWeight_nonneg _
      (occupiedCount_nonneg mask) ρ.posSemidef)), ENNReal.ofReal_mul hcoeff,
    ofReal_databaseWeight_eq_potential _ (occupiedCount_nonneg mask)]
  unfold reserve occupancyFactor
  rw [mul_add, ← mul_assoc, add_assoc]

private theorem livePrimary_eq {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) {A : QReg} {pk : PublicKey}
    (scope : SigningScope D pk S) (r n : ℕ) (c : NonceCache) (h : List HashOutput)
    (ρ : SubState (A × Database D DigestBits)) :
    (kappaLiveBudget κ scope r n c h ρ).primary =
      ENNReal.ofReal (databaseWeight (fun db =>
        kappaDatabaseScore κ liveParse 2 n (servedDisclosures h) (cacheEligible D pk c) db +
          kappaGuardRate κ * occupiedCount (scope.unsigned c) db) ρ.matrix) +
        ENNReal.ofReal (kappaGuardRate κ) * r * traceMass ρ := by
  unfold kappaLiveBudget kappaLiveFactor kappaDatabaseScoreFactor
  rw [← ofReal_databaseWeight_eq_potential _
    (kappaLiveScore_nonneg hκ (cacheEligible D pk c) n h)]
  exact weight_with_reserve _ _ _ (kappaLiveScore_nonneg hκ (cacheEligible D pk c) n h) _
    (kappaGuardRate_nonneg hκ.1) ρ

private theorem liveAuxiliary_eq {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) {A : QReg} {pk : PublicKey}
    (scope : SigningScope D pk S) (r n : ℕ) (c : NonceCache) (h : List HashOutput)
    (ρ : SubState (A × Database D DigestBits))
    (nonneg : 0 ≤ scaledKappaScore κ liveScale (liveMean n h)) :
    (kappaLiveBudget κ scope r n c h ρ).auxiliary =
      ENNReal.ofReal (databaseWeight (fun db =>
        scaledKappaScore κ liveScale (liveMean n h) +
          kappaGuardRate κ * liveScale * occupiedCount (scope.unsigned c) db) ρ.matrix) +
        ENNReal.ofReal (kappaGuardRate κ * liveScale) * r * traceMass ρ := by
  unfold kappaLiveBudget traceMass
  rw [← ENNReal.ofReal_mul nonneg, ← databaseWeight_const]
  exact weight_with_reserve _ _ _ (fun _ => nonneg) _
    (mul_nonneg (kappaGuardRate_nonneg hκ.1) (by norm_num [liveScale])) ρ

private theorem liveScore_nonneg_of_mean {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (n : ℕ)
    (h : List HashOutput) (cap : liveMean n h ≤ liveScale) :
    0 ≤ scaledKappaScore κ liveScale (liveMean n h) := by
  have hn : 0 ≤ liveMean n h := meanCandidatePotential_nonneg _ _ _
  exact hn.trans
    ((scaledKappaScore_bounds hκ.1.le _ _ (by norm_num [liveScale]) ⟨hn, cap⟩).1)

variable (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (scope : SigningScope D setup.pk S) {A : QReg}
    (m : Message) (W : QReg) (e : A ≃ Unit × W)
    (r n : ℕ) (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × Database D DigestBits))
    (f : scope.frames)

private theorem withSigningNonce_fresh_aggregate_le
    (absent : c f.val = none) (coeff : ℝ) (prior : Database D DigestBits → ℝ)
    (score : Digest → SigningResult → Database D DigestBits → ℝ)
    (value : NonceCache → SigningResult → ℝ≥0∞)
    (pointwise : ∀ (nonce : Digest) (z : SigningResult),
      let c' : NonceCache := Function.update c f.val (some nonce)
      let post := deferredPortPost inside setup (.inr m) W e c' h ρ z
      value c' z =
        ENNReal.ofReal (databaseWeight (score (c'.installed f.val) z) post.matrix) +
          ENNReal.ofReal coeff * r * traceMass post)
    (contract : deferredSigningWeight inside setup m W e c h S f.val score ρ ≤
      ENNReal.ofReal (databaseWeight prior ρ.matrix)) :
    (withSigningNonce S c (some f.val) fun c' => ∑' z : SigningResult, value c' z) ≤
      ENNReal.ofReal (databaseWeight prior ρ.matrix) + ENNReal.ofReal coeff * r * traceMass ρ := by
  let post c' z := deferredPortPost inside setup (.inr m) W e c' h ρ z
  let step (c' : NonceCache) := (compressedRuntime D DigestBits).run₂ .instruments
    (coveragePort D inside setup c'.installed (.inr m) W e h)
  have exactSum :
      (withSigningNonce S c (some f.val) fun c' => ∑' z : SigningResult, value c' z) =
      withSigningNonce S c (some f.val) (fun c' => ∑' z : SigningResult,
        (ENNReal.ofReal (databaseWeight (score (c'.installed f.val) z) (post c' z).matrix) +
          ENNReal.ofReal coeff * r * traceMass (post c' z))) := by
    rw [withSigningNonce_fresh (scope.tape f.property) absent,
      withSigningNonce_fresh (scope.tape f.property) absent]
    exact tsum_congr fun nonce => congrArg (_ * ·) (tsum_congr (pointwise nonce))
  rw [exactSum]
  simp_rw [tsum_add, ENNReal.tsum_mul_left]
  rw [withSigningNonce_add]
  refine add_le_add contract ((withSigningNonce_mono _ _ _ (fun c' =>
    mul_le_mul_of_nonneg_left (tsum_ofReal_trace_post_le (step c') ρ) zero_le)).trans ?_)
  exact le_of_eq (withSigningNonce_const _ _ _ _)

private theorem kappaLiveBudget_fresh_aggregates {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1)
    (valid : m.frame = some f.val) (absent : c f.val = none)
    (cap : n + 1 ≤ 2 ^ 64) (live : servedLoadGuard h = false) :
    let value := fun (c' : NonceCache) (z : SigningResult) =>
      kappaLiveBudget κ scope r n c' (referenceLedger (QuantumGame.Address B) (.inr m) z h)
        (deferredPortPost inside setup (.inr m) W e c' h ρ z)
    (withSigningNonce S c (some f.val) fun c' => ∑' z : SigningResult, (value c' z).primary) ≤
        (kappaLiveBudget κ scope r (n + 1) c h ρ).primary ∧
      (withSigningNonce S c (some f.val) fun c' => ∑' z : SigningResult, (value c' z).auxiliary) ≤
        (kappaLiveBudget κ scope r (n + 1) c h ρ).auxiliary := by
  classical
  intro value
  let addr := signingFamily setup.pk f.val (scope.raw f.val f.property)
  let mask := scope.unsigned c
  let retired := mask \ Finset.univ.map addr
  let eligible := cacheEligible D setup.pk c
  let d := servedDisclosures h
  let primary (nonce : Digest) (y : DigestBits) (db : Database D DigestBits) :=
    kappaDatabaseScore κ liveParse 2 n (disclose d (liveParse y)) (eligible.erase (addr nonce))
      db + kappaGuardRate κ * occupiedCount retired db
  let auxiliary (_ : Digest) (y : DigestBits) (db : Database D DigestBits) :=
    scaledKappaScore κ liveScale
      (meanCandidatePotential liveParse n (disclose d (liveParse y))) +
      (kappaGuardRate κ * liveScale) * occupiedCount retired db
  have auxNonneg : 0 ≤ scaledKappaScore κ liveScale (liveMean (n + 1) h) :=
    liveScore_nonneg_of_mean hκ _ _ (liveMean_mem_Icc (n + 1) h cap live).2
  have postAuxNonneg (z : SigningResult) :
      0 ≤ scaledKappaScore κ liveScale
        (liveMean n (referenceLedger (QuantumGame.Address B) (.inr m) z h)) :=
    liveScore_nonneg_of_mean hκ _ _
      (meanCandidatePotential_referenceLedger_le_of_live bitsEquiv.symm n (by omega) h live
        (.inr m : (referenceSpec (QuantumGame.Address B)).Port) z)
  have signing := signingPortWeight_fresh_kappa_bounds inside setup m W e c h valid
    (scope.raw f.val f.property) hκ eligible mask (scope.signingFamily_mem_unsigned c f absent)
    S (scope.tape f.property) absent n (by omega) live 2 ρ
  have rate : kappaReserve κ * liveScale / (Fintype.card Digest : ℝ) =
      kappaGuardRate κ * liveScale := by
    unfold kappaGuardRate
    ring
  have reply (nonce : Digest) (z : SigningResult)
      (nonzero : (deferredPortPost inside setup (.inr m) W e
        (Function.update c f.val (some nonce)) h ρ z).matrix ≠ 0) :
      ∃ word : HashOutput,
        z = (some (nonce, word), assembleSignature setup (some (nonce, word))) := by
    obtain ⟨word, eq⟩ := coverageSign_reply_of_ne_zero setup
      (NonceCache.installed (Function.update c f.val (some nonce))) m valid
      (scope.raw f.val f.property _) z (by
        unfold deferredPortPost at nonzero
        erw [DSubInstrument.matrix_post, run₂_coveragePort_sign_branch] at nonzero
        exact nonzero)
    exact ⟨word, by simpa [signingReply, NonceCache.installed] using eq⟩
  have shape (nonce : Digest) (word : HashOutput) :
      servedDisclosures (referenceLedger (QuantumGame.Address B) (.inr m)
        (some (nonce, word), assembleSignature setup (some (nonce, word))) h) =
        disclose d (liveParse (bitsEquiv word)) := by
    rw [liveParse, Equiv.symm_apply_apply]
    exact servedDisclosures_append h word
  constructor
  · rw [livePrimary_eq hκ]
    refine withSigningNonce_fresh_aggregate_le inside setup scope m W e r c h ρ f absent
      (kappaGuardRate κ)
      _ (signingDigestScore primary) _ ?_ ?_
    · intro nonce z
      dsimp only
      rw [show (value _ _).primary = _ from livePrimary_eq hκ _ _ _ _ _ _]
      rw [scope.unsigned_update c f nonce, cacheEligible_update _ _ _ _ absent
        (scope.raw f.val f.property nonce)]
      by_cases zero : (deferredPortPost inside setup (.inr m) W e
        (Function.update c f.val (some nonce)) h ρ z).matrix = 0
      · simp only [zero, databaseWeight, Matrix.zero_apply, Complex.zero_re, mul_zero,
          Finset.sum_const_zero]
      · obtain ⟨word, rfl⟩ := reply nonce z zero
        rw [shape]
        have installed : NonceCache.installed (Function.update c f.val (some nonce)) f.val =
            nonce := by simp [NonceCache.installed]
        rw [installed]
        rfl
    · exact signing.1
  · rw [liveAuxiliary_eq hκ _ _ _ _ _ _ auxNonneg]
    refine withSigningNonce_fresh_aggregate_le inside setup scope m W e r c h ρ
      f absent (kappaGuardRate κ * liveScale) _ (signingDigestScore auxiliary) _ ?_ ?_
    · intro nonce z
      dsimp only
      rw [show (value _ _).auxiliary = _ from
        liveAuxiliary_eq hκ _ _ _ _ _ _ (postAuxNonneg z)]
      rw [scope.unsigned_update c f nonce]
      by_cases zero : (deferredPortPost inside setup (.inr m) W e
        (Function.update c f.val (some nonce)) h ρ z).matrix = 0
      · simp only [zero, databaseWeight, Matrix.zero_apply, Complex.zero_re, mul_zero,
          Finset.sum_const_zero]
      · obtain ⟨word, rfl⟩ := reply nonce z zero
        unfold liveMean
        rw [shape]
        rfl
    · have bound := signing.2
      dsimp only at bound
      have eq : kappaReserve κ * (1 / 2 ^ 91 : ℝ) / (Fintype.card Digest : ℝ) =
          kappaGuardRate κ * liveScale := rate
      rw [eq] at bound
      exact bound

/-- A fresh signing request preserves the live `κ`-continuation bound after
averaging over its nonce and the actual instrument replies. -/
theorem kappaLiveValue_fresh_le {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1)
    (valid : m.frame = some f.val) (absent : c f.val = none)
    (cap : n + 1 ≤ 2 ^ 64) (live : servedLoadGuard h = false) :
    (withSigningNonce S c (some f.val) fun c' => ∑' z : SigningResult,
      ((kappaLiveBudget κ scope r n c' (referenceLedger (QuantumGame.Address B) (.inr m) z h)
        (deferredPortPost inside setup (.inr m) W e c' h ρ z)).bound (kappaLiveRate κ) r) ^
          (2 : ℝ)) ≤
      ((kappaLiveBudget κ scope r (n + 1) c h ρ).bound (kappaLiveRate κ) r) ^ (2 : ℝ) := by
  classical
  let value := fun (nonce : Digest) (z : SigningResult) =>
    let c' := Function.update c f.val (some nonce)
    kappaLiveBudget κ scope r n c' (referenceLedger (QuantumGame.Address B) (.inr m) z h)
      (deferredPortPost inside setup (.inr m) W e c' h ρ z)
  let p (nonce : Digest) := Pr{let y ← ($ᵗ Digest : ProbComp _)}[y = nonce]
  let next : Digest × SigningResult → ContinuationBudget := fun x =>
    { primary := p x.1 * (value x.1 x.2).primary
      auxiliary := p x.1 * (value x.1 x.2).auxiliary }
  obtain ⟨hp, ha⟩ := kappaLiveBudget_fresh_aggregates inside setup scope m W e r n c h ρ f
    hκ valid absent cap live
  have pairStep :
      (kappaLiveBudget κ scope r (n + 1) c h ρ).Step next (kappaLiveRate κ) 0 := by
    apply ContinuationBudget.step_zero
    · rw [withSigningNonce_fresh (scope.tape f.property) absent] at hp
      simpa only [next, tsum_prod', ENNReal.tsum_mul_left] using hp
    · rw [withSigningNonce_fresh (scope.tape f.property) absent] at ha
      simpa only [next, tsum_prod', ENNReal.tsum_mul_left] using ha
  rw [withSigningNonce_fresh (scope.tape f.property) absent]
  have bound := tsum_square_le pairStep (Nat.zero_le r)
  simp only [next, Nat.sub_zero, scaled_bound] at bound
  rw [tsum_prod'] at bound
  simpa only [ENNReal.tsum_mul_left, p, value] using bound

/-- A fresh signing request preserves the live continuation bound after
averaging over its nonce and the actual instrument replies. -/
theorem liveValue_fresh_le
    (valid : m.frame = some f.val) (absent : c f.val = none)
    (cap : n + 1 ≤ 2 ^ 64) (live : servedLoadGuard h = false) :
    (withSigningNonce S c (some f.val) fun c' => ∑' z : SigningResult,
      ((liveBudget scope r n c' (referenceLedger (QuantumGame.Address B) (.inr m) z h)
        (deferredPortPost inside setup (.inr m) W e c' h ρ z)).bound liveRate r) ^ (2 : ℝ)) ≤
      ((liveBudget scope r (n + 1) c h ρ).bound liveRate r) ^ (2 : ℝ) := by
  simpa only [kappaLiveBudget_one, kappaLiveRate_one] using
    kappaLiveValue_fresh_le inside setup scope m W e r n c h ρ f ⟨one_pos, le_rfl⟩ valid absent
      cap live

end SLHDSA.SHAKE128s.CanonicalOverlay
