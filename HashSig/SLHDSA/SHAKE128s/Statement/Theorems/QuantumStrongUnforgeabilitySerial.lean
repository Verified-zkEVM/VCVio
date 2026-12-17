/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Assembly
public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Certificate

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

The following numerical statements allow up to `2⁶⁴` signing attempts. The affine
comparison uses both terminal outcomes and covers trace-decreasing local operations.

* `slhDsa_qrom_sufCma_serial_lt_two_pow_neg_27` gives advantage below `2⁻²⁷`
  through `639366002172023` calls.
* `slhDsa_qrom_sufCma_serial_touchard_lt_half` gives advantage below one half
  through `5710422276499121504` calls. The corresponding gate budget is
  `7114992002160504425098829` if each direct call costs at least `1245966` gates.
* `slhDsa_qrom_sufCma_serial_lt_32`, `slhDsa_qrom_sufCma_serial_lt_40` and
  `slhDsa_qrom_sufCma_serial_lt_48` give bounds of `6.02 · 10⁻¹⁸`, `2.846 · 10⁻¹⁴`
  and `1.453 · 10⁻⁹` at `2³²`, `2⁴⁰` and `2⁴⁸` direct calls respectively.
* `slhDsa_qrom_sufCma_serial_affine_lt` gives advantage below `0.499995` through
  `5709800000000000000` direct calls.
* `slhDsa_qrom_sufCma_serial_affine_lt_at_cap` gives advantage below `0.499735` through
  `5708000000000000000` direct calls.
* `slhDsa_qrom_sufCma_serial_affine_lt_of_gate_budget` gives the `0.499995` bound
  for at most `7114216666800000001245965` gates if each direct call is charged at least
  `1245966` gates.
* `slhDsa_qrom_sufCma_serial_min_le` takes the smaller of the affine and serial estimates
  for the same adversary and budgets.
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
collects the verifier-hit and target-read charges `2 · Bridge.verifierCap / 2¹²⁸`,
the signing-alias allowance `(s + 1) / 2¹²⁸`, the final potential `Ψ = potentialTerm q` and
`2 · (63 / 2⁶⁴) √Ψ`, and, for each of the `q + 1` ranks, the ledger deviation,
the harmonic guard reserve and the live terminal `2⁻⁹¹`, plus the load-guard mass
`2 / 2⁶⁰ + 5 q / 2¹²⁸`.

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

/-- For every public key, cap direct calls at q and signing attempts at s ≤ 2^64.
For 0 < κ ≤ 1, the advantage is at most the smaller of the squared sum of the roots of
`additiveTerm κ q s` and `chargeTerm κ q` and the affine bound `affineRate q s`,
plus the common setup charge 2⁻¹²⁸ + 2⁻¹⁶⁵. -/
theorem slhDsa_qrom_sufCma_serial_min_le {B : ℕ} {E : QReg} {κ : ℝ}
    (hκ : κ ∈ Set.Ioc 0 1) (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core))
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    QuantumGame.advantage a ≤
      min (ENNReal.ofReal ((√(additiveTerm κ q s) + √(chargeTerm κ q)) ^ 2))
        (ENNReal.ofReal (affineRate q s)) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  rw [min_def]
  split
  · exact slhDsa_qrom_sufCma_serial_le hκ a cap hs
  · exact advantage_le_affineRate a cap hs

/-- For every public key, allow at most `5708000000000000000` direct calls and `2^64` signing
attempts. The affine estimate gives strong-forgery probability below `0.499735`. -/
theorem slhDsa_qrom_sufCma_serial_affine_lt_at_cap {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 5708000000000000000)
    (hs : s ≤ 2 ^ 64) :
    QuantumGame.advantage a < 499735 / 1000000 :=
  advantage_lt_affine_at_cap a cap hq hs

/-- At most `5709800000000000000` direct classical or coherent calls and `2^64` signing attempts
give strong-forgery probability below `0.499995`. -/
theorem slhDsa_qrom_sufCma_serial_affine_lt {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 5709800000000000000)
    (hs : s ≤ 2 ^ 64) :
    QuantumGame.advantage a < 499995 / 1000000 :=
  advantage_lt_affine_bound a cap hq hs

/-- For every public key, allow at most 2^64 signing attempts. If each direct call costs at
least 1245966 gates and the direct call budget costs at most 7114216666800000001245965 gates,
the affine bound gives advantage below 0.499995. -/
theorem slhDsa_qrom_sufCma_serial_affine_lt_of_gate_budget {B : ℕ} {E : QReg}
    (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s g G : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) (hg : 1245966 ≤ g)
    (charged : g * q ≤ G) (gates : G ≤ 7114216666800000001245965) :
    QuantumGame.advantage a < 499995 / 1000000 := by
  refine slhDsa_qrom_sufCma_serial_affine_lt a cap ?_ hs
  have : 1245966 * q ≤ 7114216666800000001245965 :=
    (Nat.mul_le_mul_right q hg).trans (charged.trans gates)
  omega

/-! ## Finite budgets -/

variable {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core))
  {q s : ℕ}

/-- The twenty-eighth Touchard moment gives advantage below `1/2` for at most
`5710422276499121504` direct calls and `2^64` signing attempts. -/
theorem slhDsa_qrom_sufCma_serial_touchard_lt_half
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 5710422276499121504)
    (hs : s ≤ 2 ^ 64) : QuantumGame.advantage a < 1 / 2 :=
  advantage_lt_touchard_half a cap hq hs

/-- For every public key, allow at most 2^64 signing attempts. If each direct call costs at
least 1245966 gates and the direct call budget costs at most 7114992002160504425098829 gates,
the Touchard bound gives advantage below 1/2. -/
theorem slhDsa_qrom_sufCma_serial_touchard_lt_half_of_gate_budget {g G : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) (hg : 1245966 ≤ g)
    (charged : g * q ≤ G) (gates : G ≤ 7114992002160504425098829) :
    QuantumGame.advantage a < 1 / 2 := by
  refine slhDsa_qrom_sufCma_serial_touchard_lt_half a cap ?_ hs
  have : 1245966 * q ≤ 7114992002160504425098829 :=
    (Nat.mul_le_mul_right q hg).trans (charged.trans gates)
  omega

/-- For every public key, allow q ≤ n ≤ 2^64 direct calls and s ≤ 2^64 signing attempts.
At κ = 2⁻¹⁰, let A = `additiveBudget n` and C = `chargeBudget n` bound the additive and
charge terms. For a finite threshold p, set r = p − 2⁻¹²⁸ − 2⁻¹⁶⁵ − A − C.
If r > 0 and 4AC < r², the advantage is below p. -/
theorem slhDsa_qrom_sufCma_serial_lt_of_budget {n : ℕ} {p : ℝ≥0∞}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ n) (hs : s ≤ 2 ^ 64)
    (hn : n ≤ 2 ^ 64) (hp : p ≠ ⊤)
    (test : let r := p.toReal - (1 / 2 ^ 128 + 1 / 2 ^ 165) - additiveBudget n - chargeBudget n
            0 < r ∧ 4 * additiveBudget n * chargeBudget n < r ^ 2) :
    QuantumGame.advantage a < p := by
  have hk : (2 : ℝ)⁻¹ ^ 10 ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  refine (slhDsa_qrom_sufCma_serial_le hk a (fun pk => (cap pk).mono hq hs) le_rfl).trans_lt ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) hp).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  have ha := additiveTerm_le_budget hn (s := 2 ^ 64) le_rfl
  have hb := chargeTerm_le_budget n
  have ha₀ := (additiveTerm_nonneg hk n (2 ^ 64)).trans ha
  have hb₀ : 0 ≤ chargeBudget n := by unfold chargeBudget; positivity
  refine lt_of_le_of_lt (add_le_add (pow_le_pow_left₀ (by positivity)
    (add_le_add (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)) 2) le_rfl) ?_
  norm_num
  dsimp only at test
  have cross := test.2
  rw [show 4 * additiveBudget n * chargeBudget n =
      (2 * √(additiveBudget n) * √(chargeBudget n)) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt ha₀, Real.sq_sqrt hb₀]; ring] at cross
  have h := lt_of_pow_lt_pow_left₀ 2 test.1.le cross
  rw [add_sq, Real.sq_sqrt ha₀, Real.sq_sqrt hb₀]
  linarith

/-- At most `2^32` direct calls and `2^64` signing attempts give advantage below `602 / 10^20`. -/
theorem slhDsa_qrom_sufCma_serial_lt_32
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 32)
    (hs : s ≤ 2 ^ 64) : QuantumGame.advantage a < 602 / 10 ^ 20 := by
  apply slhDsa_qrom_sufCma_serial_lt_of_budget a cap hq hs (by norm_num) (by finiteness)
  norm_num [additiveBudget, chargeBudget]

/-- At most `2^40` direct calls and `2^64` signing attempts give advantage below `2846 / 10^17`. -/
theorem slhDsa_qrom_sufCma_serial_lt_40
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 40)
    (hs : s ≤ 2 ^ 64) : QuantumGame.advantage a < 2846 / 10 ^ 17 := by
  apply slhDsa_qrom_sufCma_serial_lt_of_budget a cap hq hs (by norm_num) (by finiteness)
  norm_num [additiveBudget, chargeBudget]

/-- At most `2^48` direct calls and `2^64` signing attempts give advantage below `1453 / 10^12`. -/
theorem slhDsa_qrom_sufCma_serial_lt_48
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 2 ^ 48)
    (hs : s ≤ 2 ^ 64) : QuantumGame.advantage a < 1453 / 10 ^ 12 := by
  apply slhDsa_qrom_sufCma_serial_lt_of_budget a cap hq hs (by norm_num) (by finiteness)
  norm_num [additiveBudget, chargeBudget]

/-- The advantage is below `2⁻²⁷` for at most `639366002172023` direct calls and `2^64` signing
attempts. -/
theorem slhDsa_qrom_sufCma_serial_lt_two_pow_neg_27
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 639366002172023)
    (hs : s ≤ 2 ^ 64) : QuantumGame.advantage a < 1 / 2 ^ 27 := by
  apply slhDsa_qrom_sufCma_serial_lt_of_budget a cap hq hs (by norm_num) (by finiteness)
  norm_num [additiveBudget, chargeBudget]

end SLHDSA.SHAKE128s
