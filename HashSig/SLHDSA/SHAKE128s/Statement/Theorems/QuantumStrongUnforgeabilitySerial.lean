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
coherent direct hash calls and `s` counts classical signing attempts.

Both that file's bound `slhDsa_qrom_sufCma_le` and the serial bound grow as `q²/2¹²⁸` in the
direct-query cap. The serial bound charges every direct hash call through a single comparison
over the whole run. The per-call charges split over the message cells and the other rows, which
carry at most `q` together, and Cauchy–Schwarz over the two row masses gives one square. Its
coefficient on `q²/2¹²⁸`, from `chargeTerm`, is about `6.13` at `κ = 2⁻¹⁰`. The closed forms of
`slhDsa_qrom_sufCma_le` add the charge `2 q / 2⁶⁴` inside and outside a square root. Their
coefficient is at least about `16.2`.

The bounds hold for every adversary. At every seed, padding and suffix tape,
`CanonicalOverlay.Serial.stockTerminalDomination` bounds the stock terminal effect on each
projected leaf state by the verifier-hit, stop-key, fresh-covered and target-read charges of that
leaf.

* `slhDsa_qrom_sufCma_le_serial` bounds the advantage by
  `(√(additiveTerm κ q s) + √(chargeTerm κ q))² + 2⁻¹²⁸ + 2⁻¹⁶⁵` for every `κ ∈ (0, 1]`.
* `slhDsa_qrom_sufCma_serial_half` evaluates it at `q ≤ 5183219916972321704`, `s ≤ 2⁶⁴` and
  `κ = 2⁻¹⁰`: the advantage is below `1/2`.
* `slhDsa_qrom_sufCma_serial_lt_half_of_gate_budget` restates that cap as a gate budget: at least
  `1245966` gates per direct hash call and at most `6458115787070335784871420` gates in total.
-/

public section

open Quantum
open scoped ENNReal

namespace SLHDSA.SHAKE128s

open CanonicalOverlay.Serial

/-- **Serial strong-forgery bound** for single-key, deterministic pure-mode SHAKE-128s in the
quantum random-oracle model. For an adversary with at most `q` direct hash calls and `s ≤ 2⁶⁴`
signing attempts and any `κ ∈ (0, 1]`, the advantage is at most
`(√(additiveTerm κ q s) + √(chargeTerm κ q))²` plus the bad-setup charge `2⁻¹²⁸ + 2⁻¹⁶⁵`. -/
theorem slhDsa_qrom_sufCma_le_serial {B : ℕ} {E : QReg} {κ : ℝ}
    (hκ : κ ∈ Set.Ioc 0 1) (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core))
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    QuantumGame.advantage a ≤
      ENNReal.ofReal ((√(additiveTerm κ q s) + √(chargeTerm κ q)) ^ 2) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) :=
  advantage_le_of_domination a hκ cap hs fun seed pad t => stockTerminalDomination a t seed pad

/-- The SHAKE-128s strong-forgery advantage is below `1/2` under syntactic caps of
`5183219916972321704` direct hash calls and `2⁶⁴` classical signing attempts.

The direct-call cap is `⌊6458115787070335784871420 / 1245966⌋`. The numerator is about
`2^82.42` gates. It is the unique-key Grover work for success probability one half against
AES-128 at every maximum depth from `2⁷⁵` to `2⁹⁶`: in that range a single unpartitioned search
fits within the depth, and partitioning only adds work. It uses the cheaper of
the two AES-128 oracles for two plaintext–ciphertext pairs (in-place MixColumns), with `891510`
gates counting measurements and depth `2815` (Jaques, Naehrig, Roetteler and Virdia,
arXiv:1910.01700, Table 8). The denominator is the price of one direct hash call. It is half of a
clean Grover phase step estimated from the Keccak-f[1600] circuit of Song et al. (Applied Sciences
13(6), 3558, 2023), since a phase step makes two calls to the XOR oracle.
`slhDsa_qrom_sufCma_serial_lt_half_of_gate_budget` states the same cap as a gate budget. -/
theorem slhDsa_qrom_sufCma_serial_half {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 5183219916972321704) (hs : s ≤ 2 ^ 64) :
    QuantumGame.advantage a < 1 / 2 :=
  advantage_lt_half_of_domination a cap hq hs fun seed pad t => stockTerminalDomination a t seed pad

/-- The SHAKE-128s strong-forgery advantage is below `1/2` at a budget of
`6458115787070335784871420` gates if each direct hash call is charged at least `1245966` gates.
The budget is the half-success AES-128 Grover work at every maximum depth from `2⁷⁵` to `2⁹⁶`,
and the charge is the per-call Keccak price described at `slhDsa_qrom_sufCma_serial_half`. The
adversary has syntactic caps of `q` direct hash calls and `2⁶⁴` classical signing attempts. The
gate charge is a hypothesis of the model. -/
theorem slhDsa_qrom_sufCma_serial_lt_half_of_gate_budget {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s g G : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) (hg : 1245966 ≤ g)
    (charged : g * q ≤ G) (gates : G ≤ 6458115787070335784871420) :
    QuantumGame.advantage a < 1 / 2 := by
  refine slhDsa_qrom_sufCma_serial_half a cap ?_ hs
  by_contra! h
  have exceeds : 6458115787070335784871420 < 1245966 * (5183219916972321704 + 1) := by norm_num
  exact (exceeds.trans_le ((Nat.mul_le_mul hg h).trans (charged.trans gates))).false

end SLHDSA.SHAKE128s
