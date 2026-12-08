/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Hybrid
import VCVio.Quantum.Foundations.Hybrid

/-!
# Averaged canonical-table hybrid

Uniform graph cells are sampled before the adversary runs. The terminal event is
restricted to good setups without conditioning the sampled graph or the query charges.
The final verifier comparison uses the same forgery, freshness test and terminal ledger.
-/

public section

open Quantum MeasureTheory
open scoped BigOperators ENNReal ComplexOrder

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open SLHDSA.SHAKE128s.CanonicalGraph

open Classical in
/-- Uniform graph-cell average with zero contribution on bad setups. -/
noncomputable def goodCellAverage (prf seed : Digest) (padding : Padding)
    (weight : Setup → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ s : Cells, if (⟨prf, seed, (s, padding)⟩ : Setup).Good then
    (Fintype.card Cells : ℝ≥0∞)⁻¹ * weight ⟨prf, seed, (s, padding)⟩ else 0

/-- The real expectation of a nonnegative function, as an extended nonnegative real, is the
uniformly weighted sum of its values. -/
theorem ofReal_expect_eq_sum_mul
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (v : Ω → ℝ) (nonneg : ∀ ω, 0 ≤ v ω) :
    ENNReal.ofReal (𝔼 ω, v ω) =
      ∑ ω, (Fintype.card Ω : ℝ≥0∞)⁻¹ * ENNReal.ofReal (v ω) := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ← Finset.mul_sum,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun ω _ => nonneg ω)]

/-- A pointwise comparison on good setups can charge an error averaged over all graphs. -/
theorem goodCellAverage_le_add_expect
    (prf seed : Digest) (padding : Padding) (p r : Setup → ℝ≥0∞) (t : Setup → ℝ)
    (nonneg : ∀ s, 0 ≤ t s)
    (localBound : ∀ s, s.Good → p s ≤ r s + ENNReal.ofReal (t s)) :
    goodCellAverage prf seed padding p ≤ goodCellAverage prf seed padding r +
      ENNReal.ofReal (𝔼 cells : Cells, t ⟨prf, seed, (cells, padding)⟩) := by
  classical
  unfold goodCellAverage
  rw [ofReal_expect_eq_sum_mul _ (fun _ => nonneg _), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun cells _ => ?_
  let s : Setup := ⟨prf, seed, (cells, padding)⟩
  by_cases good : s.Good
  · simp only [show (⟨prf, seed, (cells, padding)⟩ : Setup).Good from good,
      ite_true, ← mul_add]
    exact mul_le_mul le_rfl (localBound s good) bot_le bot_le
  · simp only [show ¬(⟨prf, seed, (cells, padding)⟩ : Setup).Good from good,
      ite_false, zero_add]
    exact zero_le

variable {X : Type} [Fintype X] [DecidableEq X]
  (address : X → Bytes) (base : Bytes → HashOutput) (memo : Bytes → Digest)
  {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
  (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
  (served : List HashOutput) (initial : SubState (A × Unit))

/-- On the joint uniform setup and terminal outcome, a common terminal event incurs
root error at most twice the square root of the direct cap times the mean total
unopened-match mass. Both event masses restrict to good graph setups. -/
theorem rpow_inv_two_goodCellAverage_fullTerminal_le
    (prf seed : Digest) (padding : Padding) (q : ℕ)
    (bound : ∀ pk, (x pk).IsQueryBoundAt (.inl ()) q)
    (accept : Setup → Set (List HashOutput × (Σ u, Z u))) :
    letI : MeasurableSpace (List HashOutput × (Σ u, Z u)) := ⊤
    let F := fun s => (fullTerminal address base memo s I (x s.pk) served
      ).outcomeMeasure initial (accept s)
    let R := fun s => (referenceTerminal address base memo I s (x s.pk) served
      ).outcomeMeasure initial (accept s)
    let D := 𝔼 cells : Cells, ∑' rank : ℕ, directMatchMass address base memo I x served initial
      ⟨prf, seed, (cells, padding)⟩ rank
    (goodCellAverage prf seed padding F) ^ (2⁻¹ : ℝ) ≤
      (goodCellAverage prf seed padding R) ^ (2⁻¹ : ℝ) +
      2 * ((q : ℝ≥0∞) * ENNReal.ofReal D) ^ (2⁻¹ : ℝ) := by
  classical
  dsimp only
  let : MeasurableSpace (List HashOutput × (Σ u, Z u)) := ⊤
  let setup := fun s : Cells => (⟨prf, seed, (s, padding)⟩ : Setup)
  let c := (Fintype.card Cells : ℝ≥0∞)⁻¹
  let w (s : Cells) := if (setup s).Good then c else 0
  let F := fun s : Setup => (fullTerminal address base memo s I (x s.pk) served
    ).outcomeMeasure initial (accept s)
  let R := fun s : Setup => (referenceTerminal address base memo I s (x s.pk) served
    ).outcomeMeasure initial (accept s)
  let d (s : Cells) := fun j => directMatchMass address base memo I x served initial (setup s) j
  let m (j : ℕ) (s : Cells) := w s * (4 * ENNReal.ofReal (d s j))
  have hcut (s : Cells) (j : ℕ) (past : q ≤ j) : d s j = 0 :=
    directMatchMass_eq_zero_of_queryBound address base memo I x served initial (setup s)
      (bound _) past
  have hnonneg (s : Cells) (j : ℕ) : 0 ≤ d s j :=
    directMatchMass_nonneg address base memo I x served initial _ _
  have htotal (s : Cells) :
      ∑' j, ENNReal.ofReal (d s j) = ENNReal.ofReal (∑' j, d s j) := by
    have hz (j : ℕ) (hj : j ∉ Finset.range q) := hcut s j (by simpa using hj)
    rw [tsum_eq_sum (fun j hj => by rw [hz j hj, ENNReal.ofReal_zero]), tsum_eq_sum hz]
    exact (ENNReal.ofReal_sum_of_nonneg (fun j _ => hnonneg s j)).symm
  have mcut : ∀ j, q ≤ j → ∀ s, m j s = 0 := by
    intro j past s
    simp [m, hcut s j past]
  have hh (s : Cells) :
      (w s * F (setup s)) ^ (2⁻¹ : ℝ) ≤ (w s * R (setup s)) ^ (2⁻¹ : ℝ) +
        ∑' j, m j s ^ (2⁻¹ : ℝ) := by
    by_cases good : (setup s).Good
    · have h := rpow_inv_two_fullTerminal_event_le address base memo (setup s) I
        (x (setup s).pk) served good initial (· ∈ accept (setup s))
      have traceEvent (p : DSubInstrument (A × Unit) (List HashOutput × (Σ u, Z u))
          (fun b => b.2.1 × Unit)) :
          p.outcomeMeasure initial (accept (setup s)) =
            ∑' b, if b ∈ accept (setup s) then ENNReal.ofReal
              ((p.branch b initial.matrix).trace.re) else 0 := by
        rw [DSubInstrument.outcomeMeasure_apply _ _ (by trivial)]
        exact tsum_congr fun b => by
          by_cases hb : b ∈ accept (setup s) <;>
            simp [Set.indicator, hb]
      have hop : F (setup s) ^ (2⁻¹ : ℝ) ≤ R (setup s) ^ (2⁻¹ : ℝ) +
          ∑' j, (4 * ENNReal.ofReal (d s j)) ^ (2⁻¹ : ℝ) := by
        unfold F R
        rw [traceEvent, traceEvent]
        simpa only [d, directMatchMass_eq_tsum_arrivalMatchWeight] using h
      simp only [m, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ENNReal.tsum_mul_left, ← mul_add]
      simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ENNReal.tsum_mul_left] using mul_le_mul
          (show w s ^ (2⁻¹ : ℝ) ≤ w s ^ (2⁻¹ : ℝ) from le_rfl) hop bot_le bot_le
    · simp [w, m, good, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  have weight_le (s : Cells) : w s ≤ c := by
    dsimp only [w]
    split <;> simp
  have hm : ∑' j, ∑' s, m j s ≤
      4 * ENNReal.ofReal (𝔼 s : Cells, ∑' j, d s j) := by
    rw [tsum_comm, ofReal_expect_eq_sum_mul _ (fun s => tsum_nonneg (hnonneg s)),
      Finset.mul_sum, tsum_fintype]
    refine Finset.sum_le_sum fun s _ => ?_
    calc
      _ ≤ ∑' j, 4 * (c * ENNReal.ofReal (d s j)) := by
        refine tsum_le_tsum fun j => ?_
        dsimp only [m]
        calc
          _ ≤ c * (4 * ENNReal.ofReal (d s j)) := mul_le_mul (weight_le s) le_rfl bot_le bot_le
          _ = _ := by ac_rfl
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, htotal]
  have hroot := rpow_inv_two_tsum_le_of_le_add_tsum_of_cutoff
    (fun s => w s * F (setup s)) (fun s => w s * R (setup s)) m q mcut hh
  have herr :
      ((q : ℝ≥0∞) * (4 * ENNReal.ofReal (𝔼 s : Cells, ∑' j, d s j))) ^ (2⁻¹ : ℝ) =
        2 * ((q : ℝ≥0∞) * ENNReal.ofReal (𝔼 s : Cells, ∑' j, d s j)) ^ (2⁻¹ : ℝ) := by
    rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have hfour : (4 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 := by
      rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℕ) by norm_num,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hfour]
  have average (h : Setup → ℝ≥0∞) :
      (∑' s : Cells, w s * h (setup s)) = goodCellAverage prf seed padding h := by
    rw [tsum_fintype, goodCellAverage]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases good : (setup s).Good <;> simp [w, setup, c, good]
  rw [average, average] at hroot
  exact hroot.trans (add_le_add le_rfl
    ((ENNReal.rpow_le_rpow (mul_le_mul le_rfl hm bot_le bot_le) (by norm_num)).trans_eq herr))

/-- The expected direct mass keeps the same trace-scaled bound in extended nonnegative
reals. The conversion applies after summing all adaptive direct ranks. -/
theorem ofReal_expect_total_directMatchMass_le
    (prf seed : Digest) (padding : Padding) (q : ℕ)
    (bound : ∀ pk, (x pk).IsQueryBoundAt (.inl ()) q) :
    ENNReal.ofReal (𝔼 cells : Cells, ∑' rank : ℕ,
      directMatchMass address base memo I x served initial ⟨prf, seed, (cells, padding)⟩ rank) ≤
      (q : ℝ≥0∞) * ENNReal.ofReal (initial.matrix.trace.re / 2 ^ 128) := by
  rw [← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_mul (Nat.cast_nonneg q)]
  exact ENNReal.ofReal_le_ofReal
    (expect_total_directMatchMass_le address base memo I x served initial prf seed padding q bound)

variable (forge : (Σ u, Z u) → Game.Forgery)

/-- The root acceptance weight on good setups for the complete canonical table is
bounded by that for the open table plus the direct-query and terminal-verifier
charges on the same open run. Freshness is a common test on the terminal outcome. -/
theorem rpow_inv_two_goodCellAverage_fullAccept_le
    (prf seed : Digest) (padding : Padding) (q : ℕ)
    (bound : ∀ pk, (x pk).IsQueryBoundAt (.inl ()) q)
    (fresh : Setup → (Σ u, Z u) → Prop) :
    letI : MeasurableSpace (List HashOutput × (Σ u, Z u)) := ⊤
    let accepts (table : Setup → List HashOutput → Bytes → HashOutput) (s : Setup) :=
      wireAcceptanceEvent forge s (fresh s) (table s)
    let F := fun s => (fullTerminal address base memo s I (x s.pk) served
      ).outcomeMeasure initial (accepts (fun s _ => full s base) s)
    let R := fun s => (referenceTerminal address base memo I s (x s.pk) served
      ).outcomeMeasure initial (accepts (fun s ledger => reference s ledger base) s)
    let D := 𝔼 cells : Cells, ∑' rank : ℕ, directMatchMass address base memo I x served initial
      ⟨prf, seed, (cells, padding)⟩ rank
    let T := 𝔼 cells : Cells, verifierHitMass address base memo I x served initial forge
      ⟨prf, seed, (cells, padding)⟩
    (goodCellAverage prf seed padding F) ^ (2⁻¹ : ℝ) ≤
      (goodCellAverage prf seed padding R) ^ (2⁻¹ : ℝ) +
      (2 * ((q : ℝ≥0∞) * ENNReal.ofReal D) ^ (2⁻¹ : ℝ) + (ENNReal.ofReal T) ^ (2⁻¹ : ℝ)) := by
  dsimp only
  let : MeasurableSpace (List HashOutput × (Σ u, Z u)) := ⊤
  let accepts (table : Setup → List HashOutput → Bytes → HashOutput) (s : Setup) :=
    wireAcceptanceEvent forge s (fresh s) (table s)
  let observe (event : Setup → Set (List HashOutput × (Σ u, Z u))) (s : Setup) :=
    (referenceTerminal address base memo I s (x s.pk) served).outcomeMeasure initial (event s)
  let F := observe (accepts (fun s _ => full s base))
  let R := observe (accepts (fun s ledger => reference s ledger base))
  let t := verifierHitMass address base memo I x served initial forge
  have hd := rpow_inv_two_goodCellAverage_fullTerminal_le address base memo I x served initial
    prf seed padding q bound (accepts (fun s _ => full s base))
  have hv := goodCellAverage_le_add_expect prf seed padding F R t
    (verifierHitMass_nonneg address base memo I x served initial forge)
    (fun s _ =>
      referenceTerminal_fullAccept_le address base memo I x served initial forge s (fresh s))
  have hvroot := (ENNReal.rpow_le_rpow hv (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans
    (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))
  refine (hd.trans (add_le_add hvroot le_rfl)).trans_eq ?_
  change _ = (goodCellAverage prf seed padding R) ^ (2⁻¹ : ℝ) + _
  ac_rfl

end SLHDSA.SHAKE128s.CanonicalOverlay
