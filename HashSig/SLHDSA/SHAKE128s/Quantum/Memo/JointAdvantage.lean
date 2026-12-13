/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointDisagreement
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointStock
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.Verifier
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointStock
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.Verifier
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.OpenExperiment
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.WireObservation
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Hybrid
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Terminal
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.RandomizerAlias
import VCVio.Quantum.Comp.HistoryEventHybrid

/-!
# The joint stock-game comparison

Classical signing and terminal aliases are tested on the same open execution as the
direct-query disagreement. Public-prefix separation is retained in the residual mass.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame QuantumComp RandomizerGate
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg}

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-- Strong acceptance with the full baseline verifier on the open execution. -/
private noncomputable def fullVerifierMass (a : Adversary B E (PublicKeyCore FIPS205.core))
    (setup : Setup) (base : Bytes → HashOutput) (memo : Bytes → Digest) : ℝ≥0∞ :=
  let : MeasurableSpace (WireOutcome B E) := ⊤
  (referenceTerminal QuantumGame.Address.bytes base memo .instruments setup (program a setup.pk)
    []).outcomeMeasure (a.initial.prod (SubState.basis ()))
      (wireAcceptanceEvent (fun leaf => (wireOutput B E leaf).1) setup (wireFresh B E)
        (fun _ => full setup base))

open Classical in
private theorem jointStock_fixed (a : Adversary B E (PublicKeyCore FIPS205.core))
    (D : Finset Bytes) (seed : Digest) (padding : Padding)
    (tape : suffixDomain D → HashOutput) (table : closeRandomizerDomain D → HashOutput)
    (q s : ℕ) (cap : ∀ pk, (a.main pk).Within q s) :
    let base := extendHashTable (closeRandomizerDomain D) table
    let patch := fun key => extendHashTable (closeRandomizerDomain D)
      (replaceTableSlice (suffixEmbedding D key seed) tape table)
    let memo := Hashing.truncate ∘ extendHashTable (suffixDomain D) tape
    let S (ck : Cells × Digest) : Setup := ⟨ck.2, seed, (ck.1, padding)⟩
    let pub (c : Cells) : Setup := ⟨seed, seed, (c, padding)⟩
    let wc := (Fintype.card Cells : ℝ≥0∞)⁻¹
    let wk := (Fintype.card Digest : ℝ≥0∞)⁻¹
    (∑' ck, wc * wk * (if (S ck).Good then fullWireWinMass a (S ck) (patch ck.2) else 0))
      ^ (2⁻¹ : ℝ) ≤
      ((∑' c, wc * (if ¬ HashSeparation.Possible (seed, (pub c).pk.root) then
          fullVerifierMass a (pub c) base memo else 0)) + ((s : ℝ≥0∞) + 1) / 2 ^ 128)
          ^ (2⁻¹ : ℝ) + 2 * (q : ℝ≥0∞) / 2 ^ 64 := by
  classical
  intro base patch memo S pub wc wk
  let initial := a.initial.prod (SubState.basis ())
  let loc := fun i (_ : WireHist) => signingNonce (B := B) memo i
  let stop := fun key i h => decide (loc i h = some key)
  let forge := fun leaf => (wireOutput B E leaf).1
  let fresh := wireFresh B E
  let event (c : Cells) :=
    wireAcceptanceEvent forge (pub c) fresh (fun _ => full (pub c) base)
  let accept (ck : Cells × Digest) (b : WireOutcome B E) :=
    decide (b ∈ event ck.1) || decide (forgeryNonce b.2 = some ck.2)
  let openTable := fun (ck : Cells × Digest) h => reference (pub ck.1) h base
  let fullTable := fun (ck : Cells × Digest) (_ : WireHist) => full (pub ck.1) (patch ck.2)
  let cut := fun (ck : Cells × Digest) => (program a (pub ck.1).pk).stopBeforeQuery
    (fun _ _ h => h) (referenceLedger (QuantumGame.Address B)) (stop ck.2) []
  let mass := fun (f : Cells × Digest → WireHist → Bytes → HashOutput) (ck : Cells × Digest) =>
    historyEventMass (fun _ _ h => h) (referenceLedger (QuantumGame.Address B)) (QReg.of Unit)
      (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
      (fun i E e h => (tableRuntime QuantumGame.Address.bytes (f ck h)
        (signingResult memo (pub ck.1) (openTable ck h))).queryStep i E e)
      (acceptStopped (accept ck)) (cut ck) [] initial.matrix
  let weight := fun ck => if (S ck).Good then wc * wk else 0
  have root := rpow_inv_two_meanStoppedJointEvent_le QuantumGame.Address.bytes base patch memo
    seed padding
    (fun k _ out => extendTable_replaceSuffixSlice_of_not_format D k seed tape table out)
    .instruments (program a) stop (fun ck => acceptStopped (accept ck)) [] initial q
    (fun pk => wireProgram_queryBound _ [] (cap _)) (fun c k => (S (c, k)).Good)
    (fun _ _ h => h.1)
  change (∑' ck, weight ck * mass fullTable ck) ^ (2⁻¹ : ℝ) ≤
    (∑' ck, weight ck * mass openTable ck) ^ (2⁻¹ : ℝ) + _ at root
  have stock (ck : Cells × Digest) (good : (S ck).Good) :
      fullWireWinMass a (S ck) (patch ck.2) ≤ mass fullTable ck := by
    let x := program a (pub ck.1).pk
    let stockMemo' := stockMemo (S ck) (patch ck.2)
    let R := tableRuntime (QuantumGame.Address.bytes (B := B)) (full (S ck) (patch ck.2))
      (signingResult stockMemo' (S ck) (full (S ck) (patch ck.2)))
    let win := wireAcceptanceEvent forge (S ck) fresh (fun _ => full (S ck) (patch ck.2))
    have point (b : WireOutcome B E) (hb : b ∈ win) : accept ck b = true := by
      by_cases hAlias : forgeryNonce b.2 = some ck.2
      · simp [accept, hAlias]
      · have safe (sig : Signature)
            (parse : Signature.fromBytes? (forge b.2).signature = some sig) :
            sig.randomizer ≠ (S ck).prf := by
          intro he
          apply hAlias
          simp [forgeryNonce, forge, parse, he, S]
        have same := mem_fullAcceptanceEvent_iff_of_no_prf_alias D (S ck) good.1 tape table
          forge fresh b safe
        have hw : b ∈ event ck.1 := same.mp hb
        simp [accept, hw]
    let : MeasurableSpace (WireOutcome B E) := ⊤
    have obs := historyEventMass_eq_outcomeMeasure (fun _ _ h => h)
      (referenceLedger (QuantumGame.Address B)) (QReg.of Unit)
      (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
      (fun i E e _ => R.queryStep i E e) win (by trivial) x [] initial
    have mono := historyEventMass_mono (fun _ _ h => h)
      (referenceLedger (QuantumGame.Address B)) (QReg.of Unit)
      (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
      (fun i E e _ => R.queryStep i E e) (accept := fun b => decide (b ∈ win))
      (accept' := accept ck) (fun b hb => point b (of_decide_eq_true hb)) x [] initial.matrix
    have stopped := historyEventMass_le_stopBeforeQuery (fun _ _ h => h)
      (referenceLedger (QuantumGame.Address B)) (stop ck.2) (QReg.of Unit)
      (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
      (fun i E e _ => R.queryStep i E e) (accept ck) x [] initial.posSemidef
    unfold fullWireWinMass
    dsimp only
    simp only [fullTerminal]
    erw [QuantumRuntime.runWithRuntimeHistory_eq]
    refine obs.symm.le.trans (mono.trans (stopped.trans_eq ?_))
    have stopEq : stop ck.2 = fun i _ => signingAlias memo ck.2 i := by
      funext i h
      cases i <;> simp [stop, loc, signingNonce, signingAlias]
    unfold mass cut
    simp only [historyEventMass_eq_branchWeight]
    rw [stopEq]
    have same := fullTerminal_stopBeforeSigningAlias_eq
      .instruments QuantumGame.Address.bytes D (S ck) good tape table x []
    dsimp only at same
    simp only [fullTerminal] at same
    erw [QuantumRuntime.runWithRuntimeHistory_eq] at same
    exact congrArg (fun inst => DSubInstrument.branchWeight inst _ initial.matrix) same
  have left := tsum_le_tsum fun ck : Cells × Digest =>
    show wc * wk * (if (S ck).Good then fullWireWinMass a (S ck) (patch ck.2) else 0) ≤
        weight ck * mass fullTable ck from by
      by_cases h : (S ck).Good
      · simpa only [weight, ite_eq_left h] using mul_le_mul_right (stock ck h) (wc * wk)
      · simp [weight, h]
  refine (ENNReal.rpow_le_rpow left (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans (root.trans ?_)
  apply add_le_add _ le_rfl
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  let allowance := ((s : ℝ≥0∞) + 1) / 2 ^ 128
  have hkey (c : Cells) :
      (∑' k : Digest, (if (S (c, k)).Good then wk else 0) * mass openTable (c, k)) ≤
      (if ¬ HashSeparation.Possible (seed, (pub c).pk.root) then
        fullVerifierMass a (pub c) base memo else 0) + allowance := by
    by_cases hp : ¬ HashSeparation.Possible (seed, (pub c).pk.root)
    · rw [ite_eq_left hp]
      refine (tsum_le_tsum fun k => mul_le_mul_left
        (show (if (S (c, k)).Good then wk else 0) ≤ wk by split <;> simp)
        (mass openTable (c, k))).trans ?_
      have card : (Fintype.card Digest : ℝ≥0∞) = 2 ^ 128 := by
        rw [show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _,
          Nat.cast_pow, Nat.cast_ofNat]
      dsimp only [wk]
      rw [card]
      exact keyAverage_stoppedWireMass_le a (pub c) base memo q s cap (event c)
    · have bad (k : Digest) : ¬ (S (c, k)).Good := fun h => hp h.2
      simp [bad, hp]
  rw [tsum_prod']
  have split (c : Cells) (k : Digest) :
      weight (c, k) * mass openTable (c, k) =
        wc * ((if (S (c, k)).Good then wk else 0) * mass openTable (c, k)) := by
    by_cases h : (S (c, k)).Good <;> simp [weight, h, mul_assoc]
  simp_rw [split]
  conv_lhs => enter [1, c]; rw [ENNReal.tsum_mul_left]
  refine (tsum_le_tsum fun c => mul_le_mul_right (hkey c) wc).trans_eq ?_
  rw [show ((s : ℝ≥0∞) + 1) / 2 ^ 128 = allowance from rfl]
  simp only [mul_add, tsum_add]
  congr 1
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _), one_mul]

/-- Minkowski's inequality for a pointwise square-root comparison under a sampling
distribution, with a sample-dependent charge `c` and a constant allowance `aliasCost`. If
`√p ≤ √(r + aliasCost) + √c` at every sample, the root of the mean of `p` is at most the root
of the mean of `r` plus `aliasCost`, plus the root of the mean of `c`. The allowance stays
outside the integral, so the bound applies to nested averages one sampling stage at a time. -/
theorem rpow_inv_two_lintegral_evalDist_le_add_rpow {Ω : Type} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (draw : ProbComp Ω) (p r c : Ω → ℝ≥0∞) (aliasCost : ℝ≥0∞)
    (h : ∀ ω, p ω ^ (2⁻¹ : ℝ) ≤ (r ω + aliasCost) ^ (2⁻¹ : ℝ) + c ω ^ (2⁻¹ : ℝ)) :
    (∫⁻ ω, p ω ∂𝒟[draw]) ^ (2⁻¹ : ℝ) ≤
      ((∫⁻ ω, r ω ∂𝒟[draw]) + aliasCost) ^ (2⁻¹ : ℝ) +
        (∫⁻ ω, c ω ∂𝒟[draw]) ^ (2⁻¹ : ℝ) := by
  have bound := rpow_inv_two_tsum_mul_le_of_le_add
    (fun ω => Pr{let w ← draw}[w = ω]) p (fun ω => r ω + aliasCost) c h
  have total : ∑' ω, Pr{let w ← draw}[w = ω] * (r ω + aliasCost) =
      (∑' ω, Pr{let w ← draw}[w = ω] * r ω) + aliasCost := by
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
  rwa [total, ← lintegral_evalDist_eq_tsum, ← lintegral_evalDist_eq_tsum,
    ← lintegral_evalDist_eq_tsum] at bound

private theorem root_integral_with_allowance {Ω : Type} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (draw : ProbComp Ω) (p r : Ω → ℝ≥0∞) (aliasCost charge : ℝ≥0∞)
    (h : ∀ ω, p ω ^ (2⁻¹ : ℝ) ≤ (r ω + aliasCost) ^ (2⁻¹ : ℝ) + charge) :
    (∫⁻ ω, p ω ∂𝒟[draw]) ^ (2⁻¹ : ℝ) ≤
      ((∫⁻ ω, r ω ∂𝒟[draw]) + aliasCost) ^ (2⁻¹ : ℝ) + charge := by
  have root : (charge ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) = charge := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have bound := rpow_inv_two_lintegral_evalDist_le_add_rpow draw p r
    (fun _ => charge ^ (2 : ℝ)) aliasCost (fun ω => by rw [root]; exact h ω)
  rwa [lintegral_const, evalDist_apply_univ_eq_one, mul_one, root] at bound

/-- **The canonical mean as a joint average.** The canonical expectation over the closed
randomizer domain is the average over the public seed, a suffix tape, a table, the padding and the
cells and key, of the payoff at the table whose `PRF_msg` slice of the key and the seed carries the
tape. -/
theorem meanCanonicalMass_eq_jointAverage (D : Finset Bytes)
    (pay : Setup → (Bytes → HashOutput) → ℝ≥0∞) :
    let : MeasurableSpace Digest := ⊤
    let : MeasurableSpace (suffixDomain D → HashOutput) := ⊤
    let : MeasurableSpace (closeRandomizerDomain D → HashOutput) := ⊤
    let : MeasurableSpace Padding := ⊤
    meanCanonicalMass (closeRandomizerDomain D) pay =
      ∫⁻ seed, ∫⁻ tape, ∫⁻ table, ∫⁻ pad, ∑' ck : Cells × Digest,
        (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹ *
        pay ⟨ck.2, seed, (ck.1, pad)⟩ (extendHashTable (closeRandomizerDomain D)
          (replaceTableSlice (suffixEmbedding D ck.2 seed) tape table))
        ∂𝒟[$ᵗ Padding] ∂𝒟[$ᵗ (closeRandomizerDomain D → HashOutput)]
          ∂𝒟[$ᵗ (suffixDomain D → HashOutput)] ∂𝒟[$ᵗ Digest] := by
  intro _ _ _ _
  let : MeasurableSpace (FullPatchSample D) := ⊤
  rw [meanCanonicalMass_eq_jointPatched, jointPatchedDraw]
  iterate 4
    rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
    apply lintegral_congr
    intro
  rw [lintegral_evalDist_eq_tsum, tsum_prEvent_bind_mul]
  simp only [tsum_prEvent_pure_mul, SampleableType.prEvent_uniformSample_eq_singleton,
    Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]

open Classical in
private noncomputable def separatedFullVerifierMass (a : Adversary B E (PublicKeyCore FIPS205.core))
    (setup : Setup) (base : Bytes → HashOutput) (memo : Bytes → Digest) : ℝ≥0∞ :=
  if ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root) then
    fullVerifierMass a setup base memo else 0

open Classical in
private theorem root_goodFull_le_joint (a : Adversary B E (PublicKeyCore FIPS205.core))
    (D : Finset Bytes) (q s : ℕ) (cap : ∀ pk, (a.main pk).Within q s) :
    (meanCanonicalMass (closeRandomizerDomain D)
      (fun setup base => if setup.Good then fullWireWinMass a setup base else 0)) ^ (2⁻¹ : ℝ) ≤
      (meanIndependentMemoMass D (separatedFullVerifierMass a) + ((s : ℝ≥0∞) + 1) / 2 ^ 128)
        ^ (2⁻¹ : ℝ) + 2 * (q : ℝ≥0∞) / 2 ^ 64 := by
  classical
  let : MeasurableSpace Digest := ⊤
  let : MeasurableSpace (suffixDomain D → HashOutput) := ⊤
  let : MeasurableSpace (closeRandomizerDomain D → HashOutput) := ⊤
  let : MeasurableSpace Padding := ⊤
  let : MeasurableSpace Cells := ⊤
  rw [meanCanonicalMass_eq_jointAverage, meanIndependentMemoMass_eq_cells_last]
  apply root_integral_with_allowance
  intro seed
  apply root_integral_with_allowance
  intro tape
  apply root_integral_with_allowance
  intro table
  apply root_integral_with_allowance
  intro pad
  rw [lintegral_evalDist_eq_tsum]
  simpa only [SampleableType.prEvent_uniformSample_eq_singleton, separatedFullVerifierMass] using
    jointStock_fixed a D seed pad tape table q s cap

private theorem fullVerifierMass_le_noHit_add (a : Adversary B E (PublicKeyCore FIPS205.core))
    (setup : Setup) (base : Bytes → HashOutput) (memo : Bytes → Digest) :
    fullVerifierMass a setup base memo ≤ openWireFullVerifierNoHitWinMass a setup base memo +
      ENNReal.ofReal (wireVerifierHitMass a setup base memo) := by
  let forge := fun leaf => (wireOutput B E leaf).1
  let hits := {b : WireOutcome B E | VerifierHit base setup b.1 (forge b.2)}
  let event := wireAcceptanceEvent forge setup (wireFresh B E)
  have same : event (fun h => reference setup h base) ∩ hitsᶜ =
      event (fun _ => full setup base) ∩ hitsᶜ := by
    ext b
    constructor
    · rintro ⟨ok, safe⟩
      exact ⟨(mem_fullAcceptanceEvent_iff_reference_of_not_verifierHit base setup forge
        (wireFresh B E) b safe).mpr ok, safe⟩
    · rintro ⟨ok, safe⟩
      exact ⟨(mem_fullAcceptanceEvent_iff_reference_of_not_verifierHit base setup forge
        (wireFresh B E) b safe).mp ok, safe⟩
  have bound := (referenceTerminal_accept_le_add_verifierHitMass QuantumGame.Address.bytes base
    memo .instruments (program a) [] (a.initial.prod (SubState.basis ())) forge setup
    (wireFresh B E)).1
  let : MeasurableSpace (WireOutcome B E) := ⊤
  let outcome := (referenceTerminal QuantumGame.Address.bytes base memo .instruments setup
    (program a setup.pk) []).outcomeMeasure (a.initial.prod (SubState.basis ()))
  change fullVerifierMass a setup base memo ≤
    outcome (event (fun h => reference setup h base) ∩ hitsᶜ) + _ at bound
  rwa [same] at bound

private theorem meanFullVerifierMass_le_noHit (a : Adversary B E (PublicKeyCore FIPS205.core))
    (D : Finset Bytes) :
    meanIndependentMemoMass D (separatedFullVerifierMass a) ≤
      meanPrefixSeparatedFullVerifierNoHitWinMass a D + (Bridge.verifierCap / 2 ^ 128 : ℝ≥0∞) := by
  classical
  refine le_trans ?_ (add_le_add le_rfl (meanIndependentMemoMass_verifierHit_le a D))
  unfold meanPrefixSeparatedFullVerifierNoHitWinMass meanIndependentMemoMass
  dsimp only
  let : MeasurableSpace (Digest × MemoDraw D) := ⊤
  rw [← lintegral_add_right _ .of_discrete]
  apply lintegral_mono
  intro data
  dsimp only [separatedFullVerifierMass]
  split_ifs
  · exact zero_le
  · exact fullVerifierMass_le_noHit_add a _ _ _

/-- Stock strong-forgery advantage with the joint direct-query charge. The residual
uses the independent memo, public-prefix separation and full verification without
an unopened match on the open execution. Signing and terminal aliases cost one key
guess per request and one for the forgery. -/
theorem advantage_le_jointFullVerifierNoHitWinMass (a : Adversary B E (PublicKeyCore FIPS205.core))
    (D : Finset Bytes) (hc : canonicalDomain ⊆ D) (ha : analysisDomain FIPS205.scheme a ⊆ D)
    (q s : ℕ) (cap : ∀ pk, (a.main pk).Within q s) :
    advantage a ≤
      ((meanPrefixSeparatedFullVerifierNoHitWinMass a D + (Bridge.verifierCap : ℝ≥0∞) / 2 ^ 128 +
          ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) + 2 * (q : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  classical
  let domain := closeRandomizerDomain D
  let good := meanCanonicalMass domain
    (fun setup base => if setup.Good then fullWireWinMass a setup base else 0)
  have split : advantage a ≤ good +
      (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
    rw [advantage_eq_mean_fullWireWinMass_of_subset a domain
      (hc.trans (subset_closeRandomizerDomain D)) (ha.trans (subset_closeRandomizerDomain D))]
    exact lintegral_le_good_add_charge domain
      (fun setup t => fullWireWinMass a setup (extendHashTable domain t))
      (fun setup t => fullWireWinMass_le_one a setup (extendHashTable domain t))
  have root := root_goodFull_le_joint a D q s cap
  refine split.trans (add_le_add ?_ le_rfl)
  calc
    good = (good ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) := by
      rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, rpow_inv_two_rpow_two]
    _ ≤ _ := by
      apply pow_le_pow_left' _ 2
      refine root.trans (add_le_add ?_ le_rfl)
      exact ENNReal.rpow_le_rpow (add_le_add (meanFullVerifierMass_le_noHit a D) le_rfl)
        (by norm_num)

end SLHDSA.SHAKE128s.CanonicalOverlay
