/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.Security

/-!
# Quantum strong unforgeability of SLH-DSA-SHAKE-128s

The deterministic pure-mode FIPS 205 byte game samples independent uniform key
seeds and uses one shared random oracle with 30-byte answers. The adversary has
coherent hash access and classical signing access. Each request carries its own
context. Strong freshness compares the full request and exact signature bytes.

The parameter `B` bounds the byte length of each direct hash input. The
adversary's workspace consists of the hash query registers and a finite private
register `E`. The bound is uniform in both parameters.

The cap `q` counts classical and coherent direct hash calls. The cap `s`
counts classical signing attempts, including rejected requests.
`QuantumGame.Program.Within` checks both caps over all continuations for
every public key. The bound separately accounts for up to 3824 calls by
the final verifier.

## Game definitions

* `QuantumGame.Adversary` supplies an initial state and a program for each public key.
* `QuantumGame.Program.block` runs classical code with hash and signing access.
  Each block carries a `QuantumGame.Fits` proof that every direct hash input fits
  the byte window for every possible reply.
  `QuantumGame.Program.hash` applies the coherent XOR query.
  `QuantumGame.Program.act` applies a local instrument with a classical outcome.
  `QuantumGame.Program.finish` submits the forgery.
* `QuantumGame.advantage` is the winning probability. The equation
  `QuantumGame.advantage_eq_experiment` relates it to `QuantumGame.experiment`.
  The game generates the key, runs the adversary, and verifies its forgery
  against the shared oracle.
* `Game.Wins` requires verification and `Game.Fresh`. Freshness means the signing
  log has no entry with the same request and signature bytes. The winning event
  ignores the query counters.
* `forsCoverageBound` bounds the probability of FORS coverage at a fresh
  digest address. `forsCoverageBound_eq` gives its formula in terms of the
  signing-dependent mean.

The main bound, `slhDsa_qrom_sufCma_le`, retains the signing-dependent estimate.
Use `slhDsa_qrom_sufCma_le_closed` to evaluate the bound using a uniform moment
estimate for the FORS mean. `slhDsa_qrom_sufCma_le_closed_kappa` evaluates the same
bound with the FORS term scored by a `κ`-concave score, with leading coefficient
`6 (1 + κ)²` (`24` at `κ = 1`). The theorem `slhDsa_qrom_sufCma_27` gives the benchmark.
-/

public section

open Quantum
open scoped ENNReal

namespace SLHDSA.SHAKE128s

private theorem root_le_of_le_sq {a b : ℝ≥0∞} (h : a ≤ b ^ (2 : ℕ)) :
    a ^ (2⁻¹ : ℝ) ≤ b := by
  have root := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rwa [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
    show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.rpow_one] at root

/-- The fresh covered-digest probability bound for the FORS part of the SHAKE-128s
quantum forgery proof. It uses the direct hash cap `q` and the signing-attempt cap `s`.
The signing-dependent mean and the charge for exceeding the FORS load guard both
enter this bound. -/
noncomputable abbrev forsCoverageBound (q s : ℕ) : ℝ :=
  CanonicalOverlay.loadGuardEnvelope q s

/-- `forsCoverageBound` in terms of the mean FORS coverage from an empty signing history. -/
theorem forsCoverageBound_eq (q s : ℕ) :
    let reserve : ℝ := 5 * (q : ℝ) / 2 ^ 128
    forsCoverageBound q s =
      (Real.sqrt reserve + ((q : ℝ) * Real.sqrt 12 + 1) *
        Real.sqrt (2 * CanonicalOverlay.liveMean s [] + 5 * (q : ℝ) / 2 ^ 219)) ^ 2 +
        (2 / 2 ^ 60 + reserve) :=
  CanonicalOverlay.loadGuardEnvelope_eq q s

/-- Parameterized strong-forgery bound for single-key, deterministic pure-mode SHAKE-128s
in the quantum random-oracle model. One ideal SHAKE256 table returns 30 bytes per input.
Shorter outputs are prefixes of that answer.
The syntactic cap `q` counts classical and coherent direct hash calls within the finite window.
The cap `s ≤ 2⁶⁴` counts classical signing attempts, including rejected requests.
The bound uses `forsCoverageBound` for coverage at a fresh FORS digest address.
The right-hand side can exceed one at large direct-query caps.
See `slhDsa_qrom_sufCma_le_closed` for its numerical form. -/
theorem slhDsa_qrom_sufCma_le {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    QuantumGame.advantage a ≤
      ((ENNReal.ofReal (forsCoverageBound q s) +
          (((3824 : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
            2 * (q : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) +
          3824 / 2 ^ 128 + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
        2 * (q : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  refine (CanonicalOverlay.advantage_le_forgeryFrameFreshDigestMass a q s cap).trans ?_
  rw [CanonicalOverlay.meanPrefixSeparatedFreshCoveredDigestMass_eq_deferred, Bridge.verifierCap_eq]
  push_cast
  have mass := CanonicalOverlay.deferredFreshCoveredDigestMass_le_loadGuardEnvelope a cap hs
  gcongr

/-- Closed-form strong-forgery bound for single-key, deterministic pure-mode SHAKE-128s
in the quantum random-oracle model. One ideal SHAKE256 table returns 30 bytes per input.
Shorter outputs are prefixes of that answer.
The syntactic cap `q` counts classical and coherent direct hash calls within the finite window.
The cap `s ≤ 2⁶⁴` counts classical signing attempts, including rejected requests.
The formula uses the FORS mean bound `20732504062 / 2 ^ 168`. The load-guard charge
keeps it at or above `2⁻⁵⁹`. The formula can exceed one at large direct-query caps. -/
theorem slhDsa_qrom_sufCma_le_closed {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    let reserve : ℝ := 5 * (q : ℝ) / 2 ^ 128
    let fors := (Real.sqrt reserve + ((q : ℝ) * Real.sqrt 12 + 1) *
      Real.sqrt (2 * (20732504062 / 2 ^ 168) + 5 * (q : ℝ) / 2 ^ 219)) ^ 2 +
        (2 / 2 ^ 60 + reserve)
    let queryRoot := 2 * (q : ℝ≥0∞) / 2 ^ 64
    let verify := (3824 : ℝ≥0∞) / 2 ^ 128
    QuantumGame.advantage a ≤
      ((ENNReal.ofReal fors + (verify ^ (2⁻¹ : ℝ) + queryRoot) ^ (2 : ℕ) +
          verify + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) + queryRoot) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  dsimp only
  refine (slhDsa_qrom_sufCma_le a cap hs).trans ?_
  have fors := CanonicalOverlay.loadGuardEnvelope_le_moment q hs
  gcongr

/-- Closed-form strong-forgery bound for single-key, deterministic pure-mode SHAKE-128s
in the quantum random-oracle model, with the FORS term scored by the `κ`-concave score
`AdaptiveFors.kappaScore κ` for any `κ ∈ (0, 1]`. One ideal SHAKE256 table returns 30 bytes
per input. Shorter outputs are prefixes of that answer.
The syntactic cap `q` counts classical and coherent direct hash calls within the finite window.
The cap `s ≤ 2⁶⁴` counts classical signing attempts, including rejected requests.
The leading FORS coefficient is `6 (1 + κ)²` times the mean bound `20732504062 / 2 ^ 168`,
and the occupied-mass reserve coefficient of the live term is
`AdaptiveFors.kappaReserve κ = 1 + (1 + κ)² / κ`. A smaller `κ` lowers the leading coefficient
and raises the reserve, which grows like `1 / κ`. The load-guard summand
`2 / 2 ^ 60 + 5 * q / 2 ^ 128` keeps the factor `5` for every `κ`, and keeps the FORS term
at or above `2⁻⁵⁹`. At `κ = 1` the formula is that of `slhDsa_qrom_sufCma_le_closed`
(`CanonicalOverlay.kappaLoadGuardEnvelope_one`). The formula can exceed one at large
direct-query caps. -/
theorem slhDsa_qrom_sufCma_le_closed_kappa {B : ℕ} {E : QReg} {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1)
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    let reserve : ℝ := AdaptiveFors.kappaReserve κ * (q : ℝ) / 2 ^ 128
    let fors := (Real.sqrt reserve + ((q : ℝ) * Real.sqrt (6 * (1 + κ)) + 1) *
      Real.sqrt ((1 + κ) * (20732504062 / 2 ^ 168) +
        AdaptiveFors.kappaReserve κ * (q : ℝ) / 2 ^ 219)) ^ 2 +
        (2 / 2 ^ 60 + 5 * (q : ℝ) / 2 ^ 128)
    let queryRoot := 2 * (q : ℝ≥0∞) / 2 ^ 64
    let verify := (3929 : ℝ≥0∞) / 2 ^ 128
    QuantumGame.advantage a ≤
      ((ENNReal.ofReal fors + (verify ^ (2⁻¹ : ℝ) + queryRoot) ^ (2 : ℕ) +
          verify + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) + queryRoot) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  dsimp only
  refine (CanonicalOverlay.advantage_le_forgeryFrameFreshDigestMass a q s cap).trans ?_
  rw [CanonicalOverlay.meanPrefixSeparatedFreshCoveredDigestMass_eq_deferred]
  have mass := CanonicalOverlay.deferredFreshCoveredDigestMass_le_kappaLoadGuardEnvelope hκ a cap hs
  have fors := mass.trans
    (ENNReal.ofReal_le_ofReal (CanonicalOverlay.kappaLoadGuardEnvelope_le_moment hκ q hs))
  gcongr

/-- The single-key strong-forgery probability is below `2⁻²⁷` for deterministic pure-mode
SHAKE-128s in the quantum random-oracle model. The ideal SHAKE256 table returns 30 bytes
per input.
Shorter outputs are prefixes of that answer.
The syntactic cap `2⁴⁸` counts classical and coherent direct hash calls within any finite
window. The cap `2⁶⁴` counts classical signing attempts, including rejected requests.
Each classical block of the adversary proves `QuantumGame.Fits B`: every direct hash input
has at most `B` bytes at every possible oracle and signing reply, including replies the
honest signer never returns. A block that hashes an entire successful signing reply
without checking its length fails `Fits B` for every `B`. Only the hash input needs
to fit the window. `QuantumGame.boundedEmbedding` checks the signing reply length and
embeds any classical adversary while preserving its winning probability and both caps.
See `slhDsa_qrom_sufCma_le_closed` for a formula at other budgets. -/
theorem slhDsa_qrom_sufCma_27 {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64) :
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 := by
  have coverage : ENNReal.ofReal (forsCoverageBound q s) ≤ 1 / 2 ^ 33 := by
    have cast : ENNReal.ofReal (1 / (2 : ℝ) ^ 33) = 1 / 2 ^ 33 := by
      rw [ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← cast]
    exact ENNReal.ofReal_le_ofReal (CanonicalOverlay.loadGuardEnvelope_lt_at_benchmark hq hs).le
  have direct : 2 * (q : ℝ≥0∞) / 2 ^ 64 ≤ 1 / 2 ^ 15 := by
    calc
      _ ≤ 2 * ((2 ^ 48 : ℕ) : ℝ≥0∞) / 2 ^ 64 := by gcongr
      _ = _ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        norm_num
  have verifier : ((3824 : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) ≤ 63 / 2 ^ 64 := by
    apply root_le_of_le_sq
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  have aliases : ((s : ℝ≥0∞) + 1) / 2 ^ 128 ≤ (((2 ^ 64 : ℕ) : ℝ≥0∞) + 1) / 2 ^ 128 := by
    gcongr
  have residual :
      (1 / 2 ^ 33 + (63 / 2 ^ 64 + 1 / 2 ^ 15) ^ (2 : ℕ) + 3824 / 2 ^ 128 +
        (((2 ^ 64 : ℕ) : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) ≤ 3 / 2 / 2 ^ 15 := by
    apply root_le_of_le_sq
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    repeat first
    | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    | rw [ENNReal.toReal_pow]
    norm_num
  refine (slhDsa_qrom_sufCma_le a cap hs).trans_lt ?_
  calc
    _ ≤ ((3 / 2 / 2 ^ 15 + 1 / 2 ^ 15 : ℝ≥0∞) ^ (2 : ℕ)) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
      refine add_le_add (pow_le_pow_left' (add_le_add ?_ direct) 2) le_rfl
      refine (ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans residual
      exact add_le_add (add_le_add (add_le_add coverage
        (pow_le_pow_left' (add_le_add verifier direct) 2)) le_rfl) aliases
    _ < _ := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      repeat first
      | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      | rw [ENNReal.toReal_pow]
      norm_num

end SLHDSA.SHAKE128s
