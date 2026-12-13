/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.AverageHybrid
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.WireObservation
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.AverageHybrid
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.WireObservation
import VCVio.Quantum.Foundations.Hybrid
import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.SetupCharge

/-!
# Winning mass in the open canonical SLH-DSA game

The wire advantage is bounded by the open game, a root comparison charge and the mass
of excluded setups. The signing memo may depend on the seeds and the raw base table.
Cell sampling keeps the memo fixed.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

attribute [local irreducible] FIPS205.scheme

variable {B : ℕ} {E : QReg}

private abbrev WireValue := Game.Forgery × Game.SigningLog
private abbrev WireLeaf (B : ℕ) (E : QReg) :=
  Σ u, QuantumComp₂.Leaf (QReg.of (Workspace B E)) WireValue u

private abbrev wireOutput (B : ℕ) (E : QReg) : WireLeaf B E ≃ WireValue :=
  (QuantumComp₂.leafEquiv (QReg.of (Workspace B E)) WireValue).symm

private abbrev wireFresh (B : ℕ) (E : QReg) (leaf : WireLeaf B E) : Prop :=
  Game.Fresh (wireOutput B E leaf).2 (wireOutput B E leaf).1

private noncomputable abbrev program (a : Adversary B E (PublicKeyCore FIPS205.core))
    (pk : PublicKey) :=
  wireProgram (a.main (Bridge.pkMap pk)) []

/-- The open canonical terminal instrument's winning mass at a fixed table and signing memo. -/
noncomputable def openWireWinMass (a : Adversary B E (PublicKeyCore FIPS205.core))
    (setup : Setup) (base : Bytes → HashOutput) (memo : Bytes → Digest) : ℝ≥0∞ :=
  let : MeasurableSpace (List HashOutput × WireLeaf B E) := ⊤
  (referenceTerminal QuantumGame.Address.bytes base memo .instruments setup
    (program a setup.pk) []).outcomeMeasure (a.initial.prod (SubState.basis ()))
      (wireAcceptanceEvent (fun leaf => (wireOutput B E leaf).1) setup
        (wireFresh B E) (fun ledger => reference setup ledger base))

/-- The root comparison averaged over graph cells applies when the stock signing memo agrees
with a single fixed memo on good setups. -/
theorem rpow_inv_two_goodCellAverage_fullWireWinMass_le
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (base : Bytes → HashOutput)
    (memo : Bytes → Digest) (prf seed : Digest) (padding : Padding) (q s : ℕ)
    (cap : ∀ pk, (a.main pk).Within q s)
    (hMemo : ∀ cells : Cells, (⟨prf, seed, (cells, padding)⟩ : Setup).Good →
      stockMemo ⟨prf, seed, (cells, padding)⟩ base = memo) :
    (goodCellAverage prf seed padding (fun setup => fullWireWinMass a setup base)) ^ (2⁻¹ : ℝ) ≤
    (goodCellAverage prf seed padding
      (fun setup => openWireWinMass a setup base memo)) ^ (2⁻¹ : ℝ) +
      (2 * ((q : ℝ≥0∞) * (q / 2 ^ 128)) ^ (2⁻¹ : ℝ) +
        (Bridge.verifierCap / 2 ^ 128 : ℝ≥0∞) ^ (2⁻¹ : ℝ)) := by
  let : MeasurableSpace (List HashOutput × WireLeaf B E) := ⊤
  let initial := a.initial.prod (SubState.basis ())
  let forge := fun leaf => (wireOutput B E leaf).1
  let F (setup : Setup) :=
    (fullTerminal QuantumGame.Address.bytes base memo setup .instruments
      (program a setup.pk) []).outcomeMeasure initial
      (wireAcceptanceEvent forge setup (wireFresh B E) (fun _ => full setup base))
  have heq : goodCellAverage prf seed padding (fun setup => fullWireWinMass a setup base) =
      goodCellAverage prf seed padding F := by
    classical
    unfold goodCellAverage
    apply Finset.sum_congr rfl
    intro cells _
    split_ifs with good
    · simp only [fullWireWinMass, hMemo cells good, F]
      rfl
    · rfl
  have hcap : ∀ pk, (program a pk).IsQueryBoundAt (.inl ()) q :=
    fun pk => wireProgram_queryBound _ [] (cap (Bridge.pkMap pk))
  have hd :
      ENNReal.ofReal (𝔼 cells : Cells, ∑' rank : ℕ, directMatchMass QuantumGame.Address.bytes
        base memo .instruments (program a) [] initial ⟨prf, seed, (cells, padding)⟩ rank) ≤
      q / 2 ^ 128 := by
    refine (ofReal_expect_total_directMatchMass_le QuantumGame.Address.bytes base memo .instruments
      (program a) [] initial prf seed padding q hcap).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
    have htrace : ENNReal.ofReal initial.matrix.trace.re ≤ 1 := by
      exact (ENNReal.ofReal_le_ofReal initial.trace_re_le_one).trans_eq ENNReal.ofReal_one
    calc
      _ ≤ (q : ℝ≥0∞) * (1 / 2 ^ 128) := by gcongr
      _ = _ := by rw [one_div, div_eq_mul_inv]
  have ht :
      ENNReal.ofReal (𝔼 cells : Cells, verifierHitMass QuantumGame.Address.bytes
        base memo .instruments (program a) [] initial forge ⟨prf, seed, (cells, padding)⟩) ≤
      (Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128 := by
    have h := expect_verifierHitMass_le QuantumGame.Address.bytes base memo .instruments
      (program a) [] initial forge prf seed padding
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    have htrace : ENNReal.ofReal initial.matrix.trace.re ≤ 1 := by
      exact (ENNReal.ofReal_le_ofReal initial.trace_re_le_one).trans_eq ENNReal.ofReal_one
    calc
      _ ≤ (Bridge.verifierCap : ℝ≥0∞) * (1 / 2 ^ 128) := by gcongr
      _ = _ := by rw [one_div, div_eq_mul_inv]
  rw [heq]
  refine (rpow_inv_two_goodCellAverage_fullAccept_le QuantumGame.Address.bytes base memo
    .instruments (program a) [] initial forge prf seed padding q hcap
      (fun _ => wireFresh B E)).trans ?_
  change _ + _ ≤ (goodCellAverage prf seed padding _ ) ^ (2⁻¹ : ℝ) + _
  simp only [openWireWinMass, forge, initial]
  gcongr

private theorem rpow_inv_two_lintegral_evalDist_le_add {Ω : Type} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (draw : ProbComp Ω) (p a : Ω → ℝ≥0∞) (ε : ℝ≥0∞)
    (h : ∀ ω, p ω ^ (2⁻¹ : ℝ) ≤ a ω ^ (2⁻¹ : ℝ) + ε) :
    (∫⁻ ω, p ω ∂𝒟[draw]) ^ (2⁻¹ : ℝ) ≤
      (∫⁻ ω, a ω ∂𝒟[draw]) ^ (2⁻¹ : ℝ) + ε := by
  have root : (ε ^ (2 : ℕ)) ^ (2⁻¹ : ℝ) = ε := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [lintegral_evalDist_eq_tsum, lintegral_evalDist_eq_tsum]
  have bound := rpow_inv_two_tsum_mul_le_of_le_add
    (fun ω => Pr{let w ← draw}[w = ω]) p a (fun _ => ε ^ (2 : ℕ))
    (fun ω => by rw [root]; exact h ω)
  rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul, root] at bound
  exact bound

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-- Expectation under the canonical game sampler, including setups outside the good event. -/
noncomputable def meanCanonicalMass (D : Finset Bytes)
    (mass : Setup → (Bytes → HashOutput) → ℝ≥0∞) : ℝ≥0∞ :=
  let : MeasurableSpace (Digest × Digest) := ⊤
  let : MeasurableSpace ((D → HashOutput) × (Cells × Padding)) := ⊤
  ∫⁻ seeds, ∫⁻ p,
    mass ⟨seeds.1, seeds.2, p.2⟩ (extendHashTable D p.1)
      ∂𝒟[$ᵗ ((D → HashOutput) × (Cells × Padding))]
        ∂𝒟[$ᵗ (Digest × Digest)]

/-- The canonical expectation averages over the seed pair, then the table, cells and padding. -/
theorem meanCanonicalMass_eq (D : Finset Bytes) (mass : Setup → (Bytes → HashOutput) → ℝ≥0∞) :
    meanCanonicalMass D mass =
      let : MeasurableSpace (Digest × Digest) := ⊤
      let : MeasurableSpace ((D → HashOutput) × (Cells × Padding)) := ⊤
      ∫⁻ seeds, ∫⁻ p,
        mass ⟨seeds.1, seeds.2, p.2⟩ (extendHashTable D p.1)
          ∂𝒟[$ᵗ ((D → HashOutput) × (Cells × Padding))]
            ∂𝒟[$ᵗ (Digest × Digest)] := by
  unfold meanCanonicalMass
  rfl

open Classical in
private theorem meanCanonicalMass_eq_cellAverage (D : Finset Bytes)
    (mass : Setup → (Bytes → HashOutput) → ℝ≥0∞) :
    let : MeasurableSpace (Digest × Digest) := ⊤
    let : MeasurableSpace (D → HashOutput) := ⊤
    let : MeasurableSpace Padding := ⊤
    let : MeasurableSpace Cells := ⊤
    meanCanonicalMass D (fun setup base => if setup.Good then mass setup base else 0) =
      ∫⁻ seeds, ∫⁻ table, ∫⁻ padding,
        goodCellAverage seeds.1 seeds.2 padding (fun setup => mass setup (extendHashTable D table))
          ∂𝒟[$ᵗ Padding] ∂𝒟[$ᵗ (D → HashOutput)] ∂𝒟[$ᵗ (Digest × Digest)] := by
  classical
  let : MeasurableSpace (Digest × Digest) := ⊤
  let : MeasurableSpace (D → HashOutput) := ⊤
  let : MeasurableSpace Padding := ⊤
  let : MeasurableSpace Cells := ⊤
  let : MeasurableSpace ((D → HashOutput) × (Cells × Padding)) := ⊤
  let : MeasurableSpace (Cells × Padding) := ⊤
  unfold meanCanonicalMass
  let Data := (D → HashOutput) × (Cells × Padding)
  let draw : ProbComp Data := do
    let table ← $ᵗ (D → HashOutput)
    let padding ← $ᵗ Padding
    let cells ← $ᵗ Cells
    pure (table, cells, padding)
  have order : ($ᵗ Data : ProbComp Data) =ᵈ draw := by
    change ($ᵗ ((D → HashOutput) × (Cells × Padding)) : ProbComp _) =ᵈ _
    rw [SampleableType.uniformSample_prod_eq_bind (D → HashOutput) (Cells × Padding)]
    refine EvalDistEq.bind_right ($ᵗ (D → HashOutput) : ProbComp _) (fun table => ?_)
    simp only [SampleableType.uniformSample_prod_eq_bind Cells Padding,
      bind_assoc, pure_bind]
    exact EvalDistEq.bind_bind_swap ($ᵗ Cells : ProbComp _) ($ᵗ Padding : ProbComp _)
      (fun cells padding => pure (table, cells, padding))
  refine lintegral_congr fun seeds => ?_
  rw [order.evalDist_eq]
  unfold draw
  rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  refine lintegral_congr fun table => ?_
  rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  refine lintegral_congr fun padding => ?_
  rw [lintegral_evalDist_eq_tsum, tsum_prEvent_bind_mul]
  simp only [tsum_prEvent_pure_mul, SampleableType.prEvent_uniformSample_eq_singleton]
  rw [goodCellAverage, tsum_fintype]
  apply Finset.sum_congr rfl
  intro cells _
  split_ifs <;> simp only [mul_zero]

open Classical in
private theorem rpow_inv_two_meanCanonical_good_le (D : Finset Bytes)
    (p a : Setup → (Bytes → HashOutput) → ℝ≥0∞) (ε : ℝ≥0∞)
    (h : ∀ prf seed padding (base : D → HashOutput),
      (goodCellAverage prf seed padding (fun s => p s (extendHashTable D base))) ^ (2⁻¹ : ℝ) ≤
      (goodCellAverage prf seed padding (fun s => a s (extendHashTable D base))) ^ (2⁻¹ : ℝ) +
        ε) :
    (meanCanonicalMass D (fun s b => if s.Good then p s b else 0)) ^ (2⁻¹ : ℝ) ≤
      (meanCanonicalMass D (fun s b => if s.Good then a s b else 0)) ^ (2⁻¹ : ℝ) + ε := by
  classical
  let : MeasurableSpace (Digest × Digest) := ⊤
  let : MeasurableSpace (D → HashOutput) := ⊤
  let : MeasurableSpace Padding := ⊤
  let : MeasurableSpace Cells := ⊤
  rw [meanCanonicalMass_eq_cellAverage, meanCanonicalMass_eq_cellAverage]
  apply rpow_inv_two_lintegral_evalDist_le_add
  intro seeds
  apply rpow_inv_two_lintegral_evalDist_le_add
  intro table
  apply rpow_inv_two_lintegral_evalDist_le_add
  intro padding
  exact h seeds.1 seeds.2 padding table

open Classical in
/-- The uniform open-game winning mass restricted to good setups. -/
noncomputable def meanOpenWireWinMass (a : Adversary B E (PublicKeyCore FIPS205.core))
    (D : Finset Bytes)
    (memo : Digest → Digest → (Bytes → HashOutput) → Bytes → Digest) : ℝ≥0∞ :=
  meanCanonicalMass D (fun setup base =>
    if setup.Good then openWireWinMass a setup base (memo setup.prf setup.publicSeed base) else 0)

/-- Root charge from the direct query cap and the stock verification cap. -/
noncomputable def wireHiddenRootCharge (q : ℕ) : ℝ≥0∞ :=
  2 * ((q : ℝ≥0∞) * (q / 2 ^ 128)) ^ (2⁻¹ : ℝ) +
    (Bridge.verifierCap / 2 ^ 128 : ℝ≥0∞) ^ (2⁻¹ : ℝ)

/-- For a direct cap of at most `2 ^ 48`, the squared hidden-value charge is below `2⁻²⁹`. -/
theorem wireHiddenRootCharge_sq_lt_at_benchmark {q : ℕ} (hq : q ≤ 2 ^ 48) :
    wireHiddenRootCharge q ^ 2 < (1 : ℝ≥0∞) / 2 ^ 29 := by
  have hd : (q : ℝ≥0∞) * (q / 2 ^ 128) ≤ ((1 : ℝ≥0∞) / 2 ^ 16) ^ 2 := by
    calc
      _ ≤ ((2 ^ 48 : ℕ) : ℝ≥0∞) * (((2 ^ 48 : ℕ) : ℝ≥0∞) / 2 ^ 128) := by
        gcongr
      _ = _ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        norm_num
  have ht : (Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128 ≤ (63 / 2 ^ 64 : ℝ≥0∞) ^ 2 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [Bridge.verifierCap_eq]
  have hdroot := ENNReal.rpow_le_rpow hd (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have htroot := ENNReal.rpow_le_rpow ht (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have root_square (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ (2⁻¹ : ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [root_square] at hdroot htroot
  unfold wireHiddenRootCharge
  calc
    _ ≤ (2 * (1 / 2 ^ 16) + 63 / 2 ^ 64 : ℝ≥0∞) ^ 2 := by gcongr
    _ < _ := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_pow, ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num

/-- The wire advantage is bounded by the open-game winning mass, the hidden-value charge
and the excluded setup probability. The memo may depend on the seeds and base table.
It agrees with the stock memo on good setups. -/
theorem advantage_le_meanOpenWireWinMass_of_memo_eq
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (hc : canonicalDomain ⊆ D) (ha : analysisDomain FIPS205.scheme a ⊆ D)
    (memo : Digest → Digest → (Bytes → HashOutput) → Bytes → Digest)
    (q s : ℕ) (cap : ∀ pk, (a.main pk).Within q s)
    (hMemo : ∀ setup base, setup.Good →
      stockMemo setup base = memo setup.prf setup.publicSeed base) :
    advantage a ≤
      ((meanOpenWireWinMass a D memo) ^ (2⁻¹ : ℝ) + wireHiddenRootCharge q) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : Nat) : ℝ≥0∞) + 1 / ((2 ^ 165 : Nat) : ℝ≥0∞)) := by
  classical
  let fullMass := fun setup base => fullWireWinMass a setup base
  let openMass := fun setup base => openWireWinMass a setup base
    (memo setup.prf setup.publicSeed base)
  let pFull := meanCanonicalMass D (fun setup base => if setup.Good then fullMass setup base else 0)
  have adv : advantage a = meanCanonicalMass D fullMass :=
    advantage_eq_mean_fullWireWinMass_of_subset a D hc ha
  have split : advantage a ≤ pFull +
      (1 / ((2 ^ 128 : Nat) : ℝ≥0∞) + 1 / ((2 ^ 165 : Nat) : ℝ≥0∞)) := by
    rw [adv]
    exact lintegral_le_good_add_charge D
      (fun setup table => fullWireWinMass a setup (extendHashTable D table))
      (fun setup table => fullWireWinMass_le_one a setup (extendHashTable D table))
  have cellComparison (prf seed : Digest) (padding : Padding) (table : D → HashOutput) :
      (goodCellAverage prf seed padding (fun s => fullMass s (extendHashTable D table))) ^
          (2⁻¹ : ℝ) ≤
        (goodCellAverage prf seed padding (fun s => openMass s (extendHashTable D table))) ^
          (2⁻¹ : ℝ) + wireHiddenRootCharge q := by
    let base := extendHashTable D table
    have hm (cells : Cells) (hs : (⟨prf, seed, (cells, padding)⟩ : Setup).Good) :
        stockMemo ⟨prf, seed, (cells, padding)⟩ base = memo prf seed base :=
      hMemo ⟨prf, seed, (cells, padding)⟩ base hs
    have sameMemo : goodCellAverage prf seed padding (fun s => openMass s base) =
        goodCellAverage prf seed padding
          (fun s => openWireWinMass a s base (memo prf seed base)) := by
      unfold goodCellAverage
      rfl
    change (goodCellAverage prf seed padding (fun s => fullWireWinMass a s base)) ^ (2⁻¹ : ℝ) ≤
      (goodCellAverage prf seed padding (fun s => openMass s base)) ^ (2⁻¹ : ℝ) +
        wireHiddenRootCharge q
    rw [sameMemo, wireHiddenRootCharge]
    exact rpow_inv_two_goodCellAverage_fullWireWinMass_le a base (memo prf seed base)
      prf seed padding q s cap hm
  have root : pFull ^ (2⁻¹ : ℝ) ≤
      (meanOpenWireWinMass a D memo) ^ (2⁻¹ : ℝ) + wireHiddenRootCharge q :=
    rpow_inv_two_meanCanonical_good_le D fullMass openMass (wireHiddenRootCharge q) cellComparison
  refine split.trans (add_le_add ?_ le_rfl)
  calc
    pFull = (pFull ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) := by
      rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, rpow_inv_two_rpow_two]
    _ ≤ _ := pow_le_pow_left' root 2

/-- The stock wire advantage reduces to the corresponding open game with the base-table memo,
on every finite domain covering the canonical inputs and the analysis domain. -/
theorem advantage_le_meanOpenWireWinMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (hc : canonicalDomain ⊆ D) (ha : analysisDomain FIPS205.scheme a ⊆ D)
    (q s : ℕ) (cap : ∀ pk, (a.main pk).Within q s) :
    advantage a ≤
      ((meanOpenWireWinMass a D baseMemo) ^ (2⁻¹ : ℝ) + wireHiddenRootCharge q) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : Nat) : ℝ≥0∞) + 1 / ((2 ^ 165 : Nat) : ℝ≥0∞)) :=
  advantage_le_meanOpenWireWinMass_of_memo_eq a D hc ha baseMemo q s cap
    (fun setup base good => stockMemo_eq_baseMemo setup base good.1)

end SLHDSA.SHAKE128s.CanonicalOverlay
