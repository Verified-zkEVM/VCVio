/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.TerminalState
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.NonceLog
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LiveBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LiveBudget

/-!
# The terminal charge in the live FORS budget

The stock terminal read checks the wire signing log. Nonce provenance makes its
fresh digest addresses eligible for the same database score used during the
run. The auxiliary budget pays the terminal backward mean.
-/

public section

open Quantum
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open AdaptiveFors ForsCoverage

variable {D S : Finset Bytes} {W : QReg}

/-- On a live terminal branch, the `κ`-continuation budget pays the actual stock
fresh covered-digest test using the signature's frame and nonce. -/
theorem terminalCoverageCall_le_kappaLiveBudget {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (setup : Setup)
    (scope : SigningScope D setup.pk S) (r n : ℕ) (c : NonceCache)
    (served : List HashOutput) (forge : Game.Forgery) (log : Game.SigningLog)
    (ρ : SubState (W × Database D DigestBits)) (total : CompressedTotalTable ρ.matrix)
    (cap : n ≤ 2 ^ 64) (live : servedLoadGuard served = false) (track : NonceLogTracks c log)
    (inside : ∀ f sig, forge.message.frame = some f → Signature.fromBytes? forge.signature =
      some sig → Hashing.messageInput sig.randomizer setup.pk f ∈ D) :
    ((compressedRuntime D DigestBits).run₂ .instruments
      (terminalCoverageCall D W setup (loggedNonce log) served forge log)).outcomeMeasure
        ρ {true} ≤
      ((kappaLiveBudget κ scope r n c served ρ).bound (kappaLiveRate κ) r) ^ (2 : ℝ) := by
  have fresh f sig (hf : forge.message.frame = some f)
      (hs : Signature.fromBytes? forge.signature = some sig)
      (notLogged : ¬ LoggedDigestAddress setup.pk (loggedNonce log) log
        (Hashing.messageInput sig.randomizer setup.pk f)) :
      (⟨_, inside f sig hf hs⟩ : D) ∈ cacheEligible D setup.pk c := by
    rw [mem_cacheEligible]
    rintro ⟨oldFrame, oldNonce, known, eq⟩
    change Hashing.messageInput sig.randomizer setup.pk f =
      Hashing.messageInput oldNonce setup.pk oldFrame at eq
    rw [eq] at notLogged
    exact notLogged (track.loggedDigestAddress_of_cache setup.pk known)
  have terminal := rpow_inv_two_kappaTerminalCoverageCall_le ⟨hκ.1.le, hκ.2⟩ setup
    (loggedNonce log) served forge log (cacheEligible D setup.pk c) 2 n ρ total inside fresh
  have primary := kappaLiveScore_le_primary hκ scope r n c served ρ
  have auxiliary := kappaLiveMean_trace_le_auxiliary hκ scope r n c served ρ cap live
  have half : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  have hroot := terminal.trans (add_le_add
    (ENNReal.rpow_le_rpow primary half) (ENNReal.rpow_le_rpow auxiliary half))
  have coefficient : (1 : ℝ≥0∞) ≤ r * (kappaLiveRate κ) + 1 := le_add_of_nonneg_left bot_le
  have rootBound := hroot.trans (show
      (kappaLiveBudget κ scope r n c served ρ).primary ^ (2⁻¹ : ℝ) +
        (kappaLiveBudget κ scope r n c served ρ).auxiliary ^ (2⁻¹ : ℝ) ≤
      (kappaLiveBudget κ scope r n c served ρ).bound (kappaLiveRate κ) r by
    rw [ContinuationBudget.bound]
    apply add_le_add le_rfl
    simpa only [one_mul] using mul_le_mul_left coefficient
      ((kappaLiveBudget κ scope r n c served ρ).auxiliary ^ (2⁻¹ : ℝ)))
  have square := ENNReal.rpow_le_rpow rootBound (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at square

/-- On a live terminal branch, the continuation budget pays the actual stock
fresh covered-digest test using the signature's frame and nonce. -/
theorem terminalCoverageCall_le_liveBudget (setup : Setup)
    (scope : SigningScope D setup.pk S) (r n : ℕ) (c : NonceCache)
    (served : List HashOutput) (forge : Game.Forgery) (log : Game.SigningLog)
    (ρ : SubState (W × Database D DigestBits)) (total : CompressedTotalTable ρ.matrix)
    (cap : n ≤ 2 ^ 64) (live : servedLoadGuard served = false) (track : NonceLogTracks c log)
    (inside : ∀ f sig, forge.message.frame = some f → Signature.fromBytes? forge.signature =
      some sig → Hashing.messageInput sig.randomizer setup.pk f ∈ D) :
    ((compressedRuntime D DigestBits).run₂ .instruments
      (terminalCoverageCall D W setup (loggedNonce log) served forge log)).outcomeMeasure
        ρ {true} ≤
      ((liveBudget scope r n c served ρ).bound liveRate r) ^ (2 : ℝ) := by
  simpa only [kappaLiveBudget_one, kappaLiveRate_one] using
    terminalCoverageCall_le_kappaLiveBudget ⟨one_pos, le_rfl⟩ setup scope r n c served forge log
      ρ total cap live track inside

end SLHDSA.SHAKE128s.CanonicalOverlay
