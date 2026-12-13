/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Assembly
public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Domination

/-!
# Serial quantum strong unforgeability of SLH-DSA-SHAKE-128s

The game, the adversary type and the caps are those of
`HashSig.SLHDSA.SHAKE128s.Statement.Theorems.QuantumStrongUnforgeability`: `q` counts classical and
coherent direct hash calls within the finite direct-input window, and `s` counts classical
signing attempts.

Both that file's bound `slhDsa_qrom_sufCma_le` and the serial bound grow as `q²/2¹²⁸` in the
direct-query cap. "Serial" names the proof, which charges every direct hash call through a single
comparison over the whole run; it does not restrict the adversary. The per-call charges split over
the message cells and the other rows, which carry at most `q` together, and Cauchy–Schwarz over
the two row masses gives one square. Its coefficient on `q²/2¹²⁸`, from `chargeTerm`, is about
`6.13` at `κ = 2⁻¹⁰`. The closed forms of `slhDsa_qrom_sufCma_le` add the charge `2 q / 2⁶⁴`
inside and outside a square root. Their coefficient is at least about `16.2`.

The bounds hold for every adversary. At every seed, padding and suffix tape,
`CanonicalOverlay.Serial.stockTerminalDomination` bounds the stock terminal effect on each
projected leaf state by the verifier-hit, stop-key, fresh-covered and target-read charges of that
leaf.

* `slhDsa_qrom_sufCma_serial_le` bounds the advantage by
  `(√(additiveTerm κ q s) + √(chargeTerm κ q))² + 2⁻¹²⁸ + 2⁻¹⁶⁵` for every `κ ∈ (0, 1]`.
* `slhDsa_qrom_sufCma_serial_lt_half` evaluates it at `q ≤ serialHalfSuccessQueryCap`,
  `s ≤ 2⁶⁴` and `κ = 2⁻¹⁰`: the advantage is below `1/2`.
* `slhDsa_qrom_sufCma_serial_lt_half_of_gate_budget` restates that cap as a gate budget: at least
  `1245966` gates per direct hash call and at most `6458115787070335784871420` gates in total.
-/

public section

open Quantum
open scoped ENNReal

namespace SLHDSA.SHAKE128s

open CanonicalOverlay.Serial

/-- The direct query cap `⌊6458115787070335784871420 / 1245966⌋`, about `2 ^ 62.17`, at which the
serial bound stays below one half for at most `2 ^ 64` signing attempts. See
`slhDsa_qrom_sufCma_serial_lt_half`. -/
abbrev serialHalfSuccessQueryCap : ℕ := 5183219916972321704

/-- **Serial strong-forgery bound** for single-key, deterministic pure-mode SHAKE-128s in the
quantum random-oracle model. The syntactic cap `q` counts classical and coherent direct hash calls
within the finite window, and `s ≤ 2⁶⁴` counts classical signing attempts, including rejected
requests. For every `κ ∈ (0, 1]` the advantage is at most
`(√(additiveTerm κ q s) + √(chargeTerm κ q))²` plus the bad-setup charge `2⁻¹²⁸ + 2⁻¹⁶⁵`.

The charge term is `chargeTerm κ q = (a q + 6 (1 + κ) γ 2¹²⁸ (q + 1)) q / 2¹²⁸ · (1 + 4 / (2⁸ a))`
with `a = averagedChargeCoefficient = 4 + (√2 + 2 · 2⁻⁶⁴)² / (1 - 2⁻¹²⁸)` and
`γ = 20732504062 / 2¹⁶⁸`. The additive term `additiveTerm κ q s` (`Quantum/Serial/Constants.lean`)
collects the linear verifier-hit and target-read charges `2 · 3824 / 2¹²⁸`, the signing-alias
allowance `(s + 1) / 2¹²⁸`, the final potential `Ψ = potentialTerm q` and its target-read
cross-term bound `2 √Ψ`. Each of the `q + 1` ranks contributes the ledger deviation, the harmonic
guard reserve and the live terminal `2⁻⁹¹`, plus the load-guard mass `2 / 2⁶⁰ + 5 q / 2¹²⁸`.

"Serial" names the proof's single comparison over the run, not a restriction on the adversary,
whose type is that of `slhDsa_qrom_sufCma_le`.

Each classical block of the adversary proves `QuantumGame.Fits B`: every direct hash input
has at most `B` bytes at every possible oracle and signing reply, including replies the
honest signer never returns. A program that hashes a signing reply, or data derived from
one, without first bounding its length is therefore outside the theorem. Checking the
reply length before hashing restores a finite window. -/
theorem slhDsa_qrom_sufCma_serial_le {B : ℕ} {E : QReg} {κ : ℝ}
    (hκ : κ ∈ Set.Ioc 0 1) (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core))
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    QuantumGame.advantage a ≤
      ENNReal.ofReal ((√(additiveTerm κ q s) + √(chargeTerm κ q)) ^ 2) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) :=
  advantage_le_of_domination a hκ cap hs fun seed pad t => stockTerminalDomination a t seed pad

/-- The SHAKE-128s strong-forgery advantage is below `1/2` under syntactic caps of
`serialHalfSuccessQueryCap = 5183219916972321704` classical or coherent direct hash calls within
the finite window and `2⁶⁴` classical signing attempts. It evaluates
`slhDsa_qrom_sufCma_serial_le` at `κ = 2⁻¹⁰`, and the finite-window condition of that theorem
applies: each classical block of the adversary proves `QuantumGame.Fits B`.
`slhDsa_qrom_sufCma_serial_lt_half_of_gate_budget` states the same cap as a gate budget. -/
theorem slhDsa_qrom_sufCma_serial_lt_half {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ serialHalfSuccessQueryCap)
    (hs : s ≤ 2 ^ 64) :
    QuantumGame.advantage a < 1 / 2 :=
  advantage_lt_half_of_domination a cap hq hs fun seed pad t => stockTerminalDomination a t seed pad

/-- The SHAKE-128s strong-forgery advantage is below `1/2` at a budget of
`6458115787070335784871420` gates if each direct hash call is charged at least `1245966` gates.
The adversary has syntactic caps of `q` direct hash calls within the finite window and `2⁶⁴`
classical signing attempts. The gate charge is a hypothesis of the model.

The budget, about `2^82.42` gates, is the unique-key Grover work for success probability one half
against AES-128 at every maximum depth from `2⁷⁵` to `2⁹⁶`: in that range a single unpartitioned
search fits within the depth, and partitioning only adds work. It uses the cheaper of the two
AES-128 oracles for two plaintext–ciphertext pairs (in-place MixColumns), with `891510` gates
counting measurements and depth `2815` (Jaques, Naehrig, Roetteler and Virdia,
arXiv:1910.01700, Table 8). The charge `1245966` is half of a clean Grover phase step estimated
from the Keccak-f[1600] circuit of Song et al. (Applied Sciences 13(6), 3558, 2023), since a
phase step makes two calls to the XOR oracle. The budget buys at most
`serialHalfSuccessQueryCap = ⌊6458115787070335784871420 / 1245966⌋` calls at that charge. -/
theorem slhDsa_qrom_sufCma_serial_lt_half_of_gate_budget {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s g G : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) (hg : 1245966 ≤ g)
    (charged : g * q ≤ G) (gates : G ≤ 6458115787070335784871420) :
    QuantumGame.advantage a < 1 / 2 := by
  refine slhDsa_qrom_sufCma_serial_lt_half a cap ?_ hs
  by_contra! h
  have exceeds : 6458115787070335784871420 < 1245966 * (serialHalfSuccessQueryCap + 1) := by
    norm_num [serialHalfSuccessQueryCap]
  exact (exceeds.trans_le ((Nat.mul_le_mul hg h).trans (charged.trans gates))).false

end SLHDSA.SHAKE128s
