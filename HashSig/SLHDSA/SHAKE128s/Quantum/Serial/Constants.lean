/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LedgerVariance
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedAverage
public import Mathlib.NumberTheory.Harmonic.Bounds
import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential

/-!
# The serial bound: constants of the closed form

The serial strong-forgery bound for SHAKE-128s has the closed form
`(√(additiveTerm κ q s) + √(chargeTerm κ q))² + 2⁻¹²⁸ + 2⁻¹⁶⁵` for `q` direct hash calls and `s`
signing requests. The charge term collects the per-call charges, split over the direct-call rows:
the J coefficient `jCoefficient = 6 + η` on the rows outside the message cells, `4 · 2⁻⁸` on the
message cells, and the FORS coefficient `6 (1 + κ) γ` of the moment `γ = forsMoment` on the message
cells. The additive term collects every other charge:

* `referenceTerm q s`: the verifier hit and the target reads (`2 · 3929` cells at density
  `ε = 2⁻¹²⁸`, plus one cell of slack), the signing-alias allowance `(s + 1) ε`, and
  `Ψ + 2 √Ψ` for the final potential `Ψ = potentialTerm q`;
* `forsTerm κ q s`: per rank, the ledger deviation `6 (1 + κ) q · deviationRate s q`, the harmonic
  guard reserve `kappaGuardRate κ · H_q` and the live terminal `2⁻⁹¹`, plus the load-guard mass
  `2 / 2⁶⁰ + 5 q ε`.

The file also proves the scalar steps of the assembly (`le_ofReal_sq_of_root` splits the final
root by Cauchy–Schwarz over the shared rows) and evaluates the closed form at the Song-price cap
`q = 5183219916972321704`, `s = 2⁶⁴` and `κ = 2⁻¹⁰` (`closedForm_song_lt`).
-/

public section

open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay.Serial

open AdaptiveFors

/-! ## The constants -/

/-- The target density `ε = 2⁻¹²⁸`. -/
@[expose] noncomputable def density : ℝ := (2 : ℝ)⁻¹ ^ 128

/-- The J coefficient `4 + (√2 + 2 √ε)² / (1 - ε) = 6 + η` of the averaged Kraus charge. -/
@[expose] noncomputable def jCoefficient : ℝ :=
  4 + (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 / (1 - (2 : ℝ)⁻¹ ^ 128)

/-- The FORS moment `γ`, an upper bound for the initial live ledger mean. -/
@[expose] noncomputable def forsMoment : ℝ := 20732504062 / 2 ^ 168

/-- The final-potential bound `(transitionConstant + releaseConstant) q`. -/
@[expose] noncomputable def potentialTerm (q : ℕ) : ℝ :=
  (transitionConstant + releaseConstant) * q

/-- The reference-side additive term: `2 · 3929` target-density charges for the verifier hit and
the target reads plus one of slack, the signing-alias and key-naming allowance `(s + 1) / 2¹²⁸`,
and `Ψ + 2 √Ψ` for the final potential `Ψ`. -/
@[expose] noncomputable def referenceTerm (q s : ℕ) : ℝ :=
  (2 * 3929 + 1) / 2 ^ 128 + ((s : ℝ) + 1) / 2 ^ 128 + potentialTerm q + 2 * √(potentialTerm q)

/-- The per-rank ledger deviation `2 √Var + kappaReserve 1 · 2⁻⁹¹ · q / 2¹²⁸`, where `Var` is the
ideal ledger variance. -/
@[expose] noncomputable def deviationRate (s q : ℕ) : ℝ :=
  2 * √(ledgerVariance s) + kappaReserve 1 * (1 / 2 ^ 91) * q / 2 ^ 128

/-- The FORS additive term: per rank, the ledger deviation, the harmonic guard reserve and the
live terminal `liveScale = 2⁻⁹¹`, plus the load-guard mass `2 / 2⁶⁰ + 5 q / 2¹²⁸`. -/
@[expose] noncomputable def forsTerm (κ : ℝ) (q s : ℕ) : ℝ :=
  ((q : ℝ) + 1) * (6 * (1 + κ) * q * deviationRate s q + kappaGuardRate κ * harmonic q +
    liveScale) + (2 / 2 ^ 60 + 5 * (q : ℝ) / 2 ^ 128)

/-- All additive terms of the serial bound. -/
@[expose] noncomputable def additiveTerm (κ : ℝ) (q s : ℕ) : ℝ := referenceTerm q s + forsTerm κ q s

/-- The charge term `(a q + c_F (q + 1)) q ε (1 + 4 · 2⁻⁸ / a)` with `a = jCoefficient` and
`c_F = 6 (1 + κ) γ 2¹²⁸`. -/
@[expose] noncomputable def chargeTerm (κ : ℝ) (q : ℕ) : ℝ :=
  (jCoefficient * q + 6 * (1 + κ) * forsMoment * 2 ^ 128 * ((q : ℝ) + 1)) * q / 2 ^ 128 *
    (1 + 4 / (2 ^ 8 * jCoefficient))

/-! ## Signs -/

theorem density_nonneg : 0 ≤ density := by unfold density; positivity

theorem forsMoment_nonneg : 0 ≤ forsMoment := by unfold forsMoment; positivity

theorem six_le_jCoefficient : 6 ≤ jCoefficient := by
  unfold jCoefficient
  have h2 : 2 ≤ (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2,
      Real.sqrt_nonneg ((2 : ℝ)⁻¹ ^ 128)]
  have : (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 ≤
      (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 / (1 - (2 : ℝ)⁻¹ ^ 128) :=
    le_div_self (by positivity) (by norm_num) (by norm_num)
  linarith

theorem jCoefficient_pos : 0 < jCoefficient := lt_of_lt_of_le (by norm_num) six_le_jCoefficient

theorem potentialTerm_nonneg (q : ℕ) : 0 ≤ potentialTerm q :=
  mul_nonneg (add_nonneg transitionConstant_nonneg releaseConstant_nonneg) (Nat.cast_nonneg q)

theorem referenceTerm_nonneg (q s : ℕ) : 0 ≤ referenceTerm q s := by
  have := potentialTerm_nonneg q
  unfold referenceTerm
  positivity

theorem deviationRate_nonneg (s q : ℕ) : 0 ≤ deviationRate s q := by
  have := kappaReserve_nonneg (κ := 1) one_pos
  unfold deviationRate
  positivity

theorem kappaGuardRate_nonneg {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) : 0 ≤ kappaGuardRate κ := by
  rw [kappaGuardRate_eq]
  exact div_nonneg (kappaReserve_nonneg hκ.1) (Nat.cast_nonneg _)

theorem forsTerm_nonneg {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (q s : ℕ) : 0 ≤ forsTerm κ q s := by
  have := deviationRate_nonneg s q
  have := kappaGuardRate_nonneg hκ
  have hH : (0 : ℝ) ≤ harmonic q := Rat.cast_nonneg.mpr (by unfold harmonic; positivity)
  have hL : (0 : ℝ) ≤ liveScale := by rw [liveScale_eq]; positivity
  have hκ0 : 0 ≤ 1 + κ := by linarith [hκ.1]
  unfold forsTerm
  positivity

theorem additiveTerm_nonneg {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (q s : ℕ) :
    0 ≤ additiveTerm κ q s :=
  add_nonneg (referenceTerm_nonneg q s) (forsTerm_nonneg hκ q s)

/-! ## Scalar steps of the assembly -/

/-- The square root of `ENNReal.ofReal x` is `ENNReal.ofReal √x`. -/
theorem ofReal_rpow_inv_two {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.ofReal x) ^ (2⁻¹ : ℝ) = ENNReal.ofReal (√x) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow, one_div]

/-- Cauchy–Schwarz for two terms: `√(x u) + √(y v) ≤ √((x + y)(u + v))`. -/
theorem sqrt_mul_add_sqrt_mul_le {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hv : 0 ≤ v) : √(x * u) + √(y * v) ≤ √((x + y) * (u + v)) := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have h1 := Real.sq_sqrt (mul_nonneg hx hu)
  have h2 := Real.sq_sqrt (mul_nonneg hy hv)
  have hp : √(x * u) * √(y * v) = √((x * v) * (y * u)) := by
    rw [← Real.sqrt_mul (mul_nonneg hx hu)]
    ring_nf
  have h3 := Real.sq_sqrt (mul_nonneg (mul_nonneg hx hv) (mul_nonneg hy hu))
  have h4 := Real.sqrt_nonneg ((x * v) * (y * u))
  have amgm : 2 * √((x * v) * (y * u)) ≤ x * v + y * u := by
    nlinarith [sq_nonneg (√((x * v) * (y * u)) * 2 - (x * v + y * u)),
      sq_nonneg (x * v - y * u), mul_nonneg hx hv, mul_nonneg hy hu]
  nlinarith

/-- The Cauchy–Schwarz split of the final root over two families of rows of total weight at most
`Q`: the first carries the coefficient `k₁` and the additive `k₀`, the second the coefficient `k₂`
and the additive `k₂ Q r`. -/
theorem sqrt_split_le {t n k₀ k₁ k₂ Q r : ℝ} (ht : 0 ≤ t) (hn : 0 ≤ n) (h₀ : 0 ≤ k₀)
    (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) (hQ : 0 ≤ Q) (hr : 0 ≤ r) (htn : t + n ≤ Q) :
    √(k₁ * t + k₀) + √(k₂ * n + k₂ * Q * r) ≤ √k₀ + √((k₁ + k₂) * Q * (1 + r)) := by
  have a₁ : √(k₁ * t + k₀) ≤ √k₀ + √(k₁ * t) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt h₀, Real.sq_sqrt (mul_nonneg h₁ ht),
      mul_nonneg (Real.sqrt_nonneg k₀) (Real.sqrt_nonneg (k₁ * t))]
  have a₂ := sqrt_mul_add_sqrt_mul_le h₁ h₂ ht (add_nonneg hn (mul_nonneg hQ hr))
  have a₃ : √((k₁ + k₂) * (t + (n + Q * r))) ≤ √((k₁ + k₂) * Q * (1 + r)) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (add_nonneg h₁ h₂) (sub_nonneg.2 htn)])
  rw [show k₂ * n + k₂ * Q * r = k₂ * (n + Q * r) by ring]
  linarith

/-- **The final square.** If `√G` is at most `√(k₁ T + k₀) + √(k₂ N + k₂ Q r)` for row weights
with `T + N ≤ Q`, then `G ≤ (√k₀ + √((k₁ + k₂) Q (1 + r)))²`. -/
theorem le_ofReal_sq_of_root {G T N : ℝ≥0∞} {k₀ k₁ k₂ Q r : ℝ} (h₀ : 0 ≤ k₀) (h₁ : 0 ≤ k₁)
    (h₂ : 0 ≤ k₂) (hQ : 0 ≤ Q) (hr : 0 ≤ r) (hTN : T + N ≤ ENNReal.ofReal Q)
    (hG : G ^ (2⁻¹ : ℝ) ≤ (ENNReal.ofReal k₁ * T + ENNReal.ofReal k₀) ^ (2⁻¹ : ℝ) +
      (ENNReal.ofReal k₂ * N + ENNReal.ofReal (k₂ * Q * r)) ^ (2⁻¹ : ℝ)) :
    G ≤ ENNReal.ofReal ((√k₀ + √((k₁ + k₂) * Q * (1 + r))) ^ 2) := by
  have hT : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hTN)
  have hN : N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hTN)
  have htn : T.toReal + N.toReal ≤ Q := by
    rw [← ENNReal.toReal_add hT hN]
    exact ENNReal.toReal_le_of_le_ofReal hQ hTN
  rw [← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_mul h₁,
    ← ENNReal.ofReal_mul h₂, ← ENNReal.ofReal_add (by positivity) h₀,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ofReal_rpow_inv_two (by positivity),
    ofReal_rpow_inv_two (by positivity), ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)] at hG
  have hroot := hG.trans (ENNReal.ofReal_le_ofReal
    (sqrt_split_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg h₀ h₁ h₂ hQ hr htn))
  calc
    G = (G ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    _ ≤ (ENNReal.ofReal (√k₀ + √((k₁ + k₂) * Q * (1 + r)))) ^ (2 : ℕ) :=
      pow_le_pow_left' hroot 2
    _ = _ := by rw [ENNReal.ofReal_pow (by positivity)]

/-- An affine bound `(q + 1) (x (y M + z) + K) + G` in real coefficients. -/
theorem affine_ofReal (q : ℕ) {x y z K G : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hK : 0 ≤ K)
    (hG : 0 ≤ G) (M : ℝ≥0∞) :
    ((q : ℝ≥0∞) + 1) * (ENNReal.ofReal x * (ENNReal.ofReal y * M + ENNReal.ofReal z) +
      ENNReal.ofReal K) + ENNReal.ofReal G =
      ENNReal.ofReal (((q : ℝ) + 1) * x * y) * M +
        ENNReal.ofReal (((q : ℝ) + 1) * (x * z + K) + G) := by
  have hq : ((q : ℝ≥0∞) + 1) = ENNReal.ofReal ((q : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  rw [hq, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((q : ℝ) + 1) * x),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1),
    ENNReal.ofReal_add (by positivity) hG,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1),
    ENNReal.ofReal_add (by positivity) hK, ENNReal.ofReal_mul hx]
  ring

/-! ## The closed form at the Song-price cap -/

theorem sqrt_two_le : √2 ≤ 14143 / 10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

theorem sqrt_density_eq : √((2 : ℝ)⁻¹ ^ 128) = (2 : ℝ)⁻¹ ^ 64 := by
  rw [show (2 : ℝ)⁻¹ ^ 128 = ((2 : ℝ)⁻¹ ^ 64) ^ 2 by rw [← pow_mul]]
  exact Real.sqrt_sq (by positivity)

theorem potentialTerm_song_le : potentialTerm 5183219916972321704 ≤ 5 / 10 ^ 20 := by
  have h2 := sqrt_two_le
  have h0 := Real.sqrt_nonneg 2
  have hsq : (√2 + 2 * (2 : ℝ)⁻¹ ^ 64) ^ 2 ≤ (14143 / 10000 + 2 * (2 : ℝ)⁻¹ ^ 64) ^ 2 := by
    gcongr
  unfold potentialTerm transitionConstant releaseConstant
  rw [sqrt_density_eq]
  calc
    _ ≤ ((14143 / 10000 + 2 * (2 : ℝ)⁻¹ ^ 64) ^ 2 * (2 : ℝ)⁻¹ ^ 128 / (1 - (2 : ℝ)⁻¹ ^ 128) +
        (2 : ℝ)⁻¹ ^ 128 / (1 - (2 : ℝ)⁻¹ ^ 128)) * (5183219916972321704 : ℕ) := by
      gcongr
    _ ≤ _ := by norm_num

theorem harmonic_song_le : (harmonic 5183219916972321704 : ℝ) ≤ 65 := by
  refine (harmonic_le_one_add_log _).trans ?_
  have hlog : Real.log ((5183219916972321704 : ℕ) : ℝ) ≤ 64 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc
      ((5183219916972321704 : ℕ) : ℝ) ≤ 2 ^ 64 := by norm_num
      _ ≤ Real.exp 1 ^ 64 := by
        gcongr
        linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp 64 := by rw [← Real.exp_nat_mul]; norm_num
  linarith

theorem additiveTerm_song_le :
    additiveTerm ((2 : ℝ)⁻¹ ^ 10) 5183219916972321704 (2 ^ 64) ≤ 196 / 10 ^ 8 := by
  have hvar := sqrt_ledgerVariance_le (s := 2 ^ 64) le_rfl
  have hvar0 := Real.sqrt_nonneg (ledgerVariance (2 ^ 64))
  have hH := harmonic_song_le
  have hH0 : (0 : ℝ) ≤ harmonic 5183219916972321704 :=
    Rat.cast_nonneg.mpr (by unfold harmonic; positivity)
  have hψ := potentialTerm_song_le
  have hψ0 := potentialTerm_nonneg 5183219916972321704
  have hsψ : √(potentialTerm 5183219916972321704) ≤ 23 / 10 ^ 11 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hψ.trans (by norm_num)⟩
  have hcard : (Fintype.card Digest : ℝ) = 2 ^ 128 := by
    rw [show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _]
    norm_num
  unfold additiveTerm referenceTerm forsTerm deviationRate
  rw [kappaGuardRate_eq, hcard, liveScale_eq, kappaReserve_one, kappaReserve_eq]
  push_cast
  nlinarith

theorem chargeTerm_song_le :
    chargeTerm ((2 : ℝ)⁻¹ ^ 10) 5183219916972321704 ≤ (69565 / 10 ^ 5) ^ 2 := by
  have hle := averagedChargeCoefficient_le
  have hge := six_le_jCoefficient
  unfold chargeTerm forsMoment
  calc
    _ ≤ (((6 + (2 : ℝ)⁻¹ ^ 60) * (5183219916972321704 : ℕ) + 6 * (1 + (2 : ℝ)⁻¹ ^ 10) *
        (20732504062 / 2 ^ 168) * 2 ^ 128 * (((5183219916972321704 : ℕ) : ℝ) + 1)) *
        (5183219916972321704 : ℕ) / 2 ^ 128 * (1 + 4 / (2 ^ 8 * 6))) := by
      gcongr
      exact hle
    _ ≤ _ := by norm_num

/-- **The closed form at the Song-price cap.** At `q = 5183219916972321704`, `s = 2⁶⁴` and
`κ = 2⁻¹⁰` the serial closed form is below `1/2`. -/
theorem closedForm_song_lt :
    ENNReal.ofReal ((√(additiveTerm ((2 : ℝ)⁻¹ ^ 10) 5183219916972321704 (2 ^ 64)) +
        √(chargeTerm ((2 : ℝ)⁻¹ ^ 10) 5183219916972321704)) ^ 2) +
      (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) < 1 / 2 := by
  have hr₁ : √(additiveTerm ((2 : ℝ)⁻¹ ^ 10) 5183219916972321704 (2 ^ 64)) ≤ 14 / 10 ^ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, additiveTerm_song_le.trans (by norm_num)⟩
  have hr₂ : √(chargeTerm ((2 : ℝ)⁻¹ ^ 10) 5183219916972321704) ≤ 69565 / 10 ^ 5 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, chargeTerm_song_le⟩
  have hsum : (√(additiveTerm ((2 : ℝ)⁻¹ ^ 10) 5183219916972321704 (2 ^ 64)) +
      √(chargeTerm ((2 : ℝ)⁻¹ ^ 10) 5183219916972321704)) ^ 2 ≤
        (14 / 10 ^ 4 + 69565 / 10 ^ 5) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add hr₁ hr₂) 2
  calc
    _ ≤ ENNReal.ofReal ((14 / 10 ^ 4 + 69565 / 10 ^ 5) ^ 2) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
      gcongr
    _ < _ := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      repeat first
      | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      | rw [ENNReal.toReal_ofReal (by positivity)]
      norm_num

end SLHDSA.SHAKE128s.CanonicalOverlay.Serial
