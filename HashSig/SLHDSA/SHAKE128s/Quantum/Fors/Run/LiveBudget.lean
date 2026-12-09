/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.GuardBudget
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunBudget
public import VCVio.Quantum.Comp.ContinuationBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.GuardBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.SigningPort
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.SigningState
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Union
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LoadGuard
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.History
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay

/-!
# Continuation budget for live fresh-coverage branches

The primary budget tracks eligible covered digests and unsigned-frame
occupancy. The auxiliary budget uses the backward coverage mean scaled
by the load bound. Both include the reserve for remaining direct calls.
-/

public section

open Quantum Matrix OracleComp OracleSpec
open scoped ENNReal BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay
open QuantumComp QuantumGame ForsCoverage AdaptiveFors

variable {B : ℕ} {D : Finset Bytes} {pk : PublicKey} {S : Finset Bytes}

/-- Decode a raw oracle answer into its FORS instance and leaf indices. -/
noncomputable def liveParse (y : DigestBits) : View :=
  MessageDigest.parse (bitsEquiv.symm y)

/-- Backward mean coverage from the actual disclosure ledger. -/
noncomputable def liveMean (n : ℕ) (h : List HashOutput) : ℝ :=
  meanCandidatePotential liveParse n (servedDisclosures h)

/-- Upper bound on both current and next means at a live load guard. -/
noncomputable def liveScale : ℝ := 1 / 2 ^ 91

/-- Root growth rate of one direct compressed query. -/
noncomputable def liveRate : ℝ≥0∞ := (12 : ℝ≥0∞) ^ (2⁻¹ : ℝ)

private noncomputable def traceMass {A : QReg}
    (ρ : SubState (A × Database D DigestBits)) : ℝ≥0∞ :=
  ENNReal.ofReal ρ.matrix.trace.re

private noncomputable def reserve {A : QReg} (mask : Finset D) (r : ℕ)
    (ρ : SubState (A × Database D DigestBits)) : ℝ≥0∞ :=
  QuantumRuntime.potential (occupancyFactor (Y := DigestBits) mask) ρ.matrix +
    r * traceMass ρ

private noncomputable def liveFactor (eligible : Finset D) (n : ℕ) (h : List HashOutput) :=
  databaseScoreFactor liveParse 2 n (servedDisclosures h) eligible

/-- Candidate and scaled-mean budgets with their unsigned-frame reserves. -/
noncomputable def liveBudget (scope : SigningScope D pk S) (r n : ℕ)
    (c : NonceCache) (h : List HashOutput) {A : QReg}
    (ρ : SubState (A × Database D DigestBits)) : ContinuationBudget where
  primary := QuantumRuntime.potential (liveFactor (cacheEligible D pk c) n h) ρ.matrix +
    ENNReal.ofReal guardRate * reserve (scope.unsigned c) r ρ
  auxiliary := ENNReal.ofReal (scaledCoverageScore liveScale (liveMean n h)) * traceMass ρ +
    ENNReal.ofReal (guardRate * liveScale) * reserve (scope.unsigned c) r ρ

private theorem liveScore_nonneg (eligible : Finset D) (n : ℕ) (h : List HashOutput)
    (db : Database D DigestBits) :
    0 ≤ databaseScore liveParse 2 n (servedDisclosures h) eligible db :=
  (coverageScore_mem_Icc (unionProbability_mem_Icc ..)).1

/-- The primary budget dominates the incoming candidate score. -/
theorem liveScore_le_primary (scope : SigningScope D pk S) (r n : ℕ)
    (c : NonceCache) (h : List HashOutput) {A : QReg}
    (ρ : SubState (A × Database D DigestBits)) :
    ENNReal.ofReal (databaseWeight (databaseScore liveParse 2 n (servedDisclosures h)
      (cacheEligible D pk c)) ρ.matrix) ≤ (liveBudget scope r n c h ρ).primary := by
  rw [ofReal_databaseWeight_eq_potential _ (liveScore_nonneg _ _ _)]
  exact le_self_add

private theorem liveMean_mem_Icc (n : ℕ) (h : List HashOutput)
    (cap : n ≤ 2 ^ 64) (live : servedLoadGuard h = false) :
    liveMean n h ∈ Set.Icc 0 liveScale :=
  ⟨meanCandidatePotential_nonneg _ _ _,
    meanCandidatePotential_served_le_of_live bitsEquiv.symm n cap h live⟩

/-- On a live ledger the auxiliary budget pays the uniform candidate's mean
times the trace. The load bound enters through the scaled score. -/
theorem liveMean_trace_le_auxiliary (scope : SigningScope D pk S) (r n : ℕ)
    (c : NonceCache) (h : List HashOutput) {A : QReg}
    (ρ : SubState (A × Database D DigestBits)) (cap : n ≤ 2 ^ 64)
    (live : servedLoadGuard h = false) :
    ENNReal.ofReal (liveMean n h * ρ.matrix.trace.re) ≤
      (liveBudget scope r n c h ρ).auxiliary := by
  have hm := liveMean_mem_Icc n h cap live
  have h := (scaledCoverageScore_bounds liveScale _ (by norm_num [liveScale]) hm).1
  rw [ENNReal.ofReal_mul hm.1]
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _).trans le_self_add

private theorem root_add_le {a b x y c : ℝ≥0∞}
    (h : a ^ (2⁻¹ : ℝ) ≤ b ^ (2⁻¹ : ℝ) + c ^ (2⁻¹ : ℝ)) (h' : x ≤ y) :
    (a + x) ^ (2⁻¹ : ℝ) ≤ (b + y) ^ (2⁻¹ : ℝ) + c ^ (2⁻¹ : ℝ) := by
  have combine := Quantum.rpow_inv_two_tsum_le_of_le_add
    (t := fun t : Bool => if t then a else x)
    (a := fun t : Bool => if t then b else y)
    (b := fun t : Bool => if t then c else 0) (by
      intro t
      cases t
      · simpa using ENNReal.rpow_le_rpow h' (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      · simpa using h)
  simpa only [tsum_fintype, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    add_zero, zero_add, add_comm] using combine

private theorem tsum_square_le {ι : Type} {old : ContinuationBudget}
    {new : ι → ContinuationBudget} {k r : ℕ} (step : old.Step new liveRate k) (hk : k ≤ r) :
    (∑' z, ((new z).bound liveRate (r - k)) ^ (2 : ℝ)) ≤
      (old.bound liveRate r) ^ (2 : ℝ) := by
  have h := step.tsum_rpow_le hk (fun z => ((new z).bound liveRate (r - k)) ^ (2 : ℝ))
    (fun z => by rw [← ENNReal.rpow_mul]; norm_num)
  exact (rpow_inv_two_rpow_two _).ge.trans (ENNReal.rpow_le_rpow h (by norm_num))

private theorem scaled_bound (b : ContinuationBudget) (d : ℝ≥0∞) (r : ℕ) :
    ({ primary := d * b.primary, auxiliary := d * b.auxiliary } : ContinuationBudget).bound
        liveRate r ^ (2 : ℝ) = d * (b.bound liveRate r) ^ (2 : ℝ) := by
  unfold ContinuationBudget.bound
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  rw [mul_left_comm (_ * _ + 1), ← mul_add, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    rpow_inv_two_rpow_two]

private theorem tsum_reserve_frame_le {A : QReg} {ι : Type} {U : ι → QReg}
    (op : DSubInstrument A ι (fun z => (U z).carrier)) (mask : Finset D) (r : ℕ)
    (ρ : SubState (A × Database D DigestBits)) :
    (∑' z, reserve mask r ((op.frame (Database D DigestBits)).post ρ z)) ≤ reserve mask r ρ := by
  simp only [reserve, traceMass, tsum_add, ENNReal.tsum_mul_left]
  exact add_le_add (by
    simpa only [DSubInstrument.matrix_post] using QuantumRuntime.tsum_potential_frame_le
      (occupancyFactor (Y := DigestBits) mask) op ρ.posSemidef)
    (mul_le_mul_right (tsum_post_trace_le _ _) _)

private theorem local_step (scope : SigningScope D pk S)
    {A : QReg} (op : LocalSig.instruments.{0}.Op A) (r n : ℕ)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × Database D DigestBits)) :
    let post := ((LocalSig.Interp.instruments op).frame (Database D DigestBits)).post ρ
    (liveBudget scope r n c h ρ).Step
      (fun z => liveBudget scope r n c h (post z)) liveRate 0 := by
  intro post
  have hreserve := tsum_reserve_frame_le (LocalSig.Interp.instruments op) (scope.unsigned c) r ρ
  apply ContinuationBudget.step_zero
  · simp only [liveBudget, tsum_add, ENNReal.tsum_mul_left]
    have score := QuantumRuntime.tsum_potential_frame_le (liveFactor (cacheEligible D pk c) n h)
      (LocalSig.Interp.instruments op) ρ.posSemidef
    refine add_le_add ?_ (mul_le_mul_right hreserve _)
    simpa only [post, DSubInstrument.matrix_post] using score
  · simp only [liveBudget, tsum_add, ENNReal.tsum_mul_left]
    exact add_le_add (mul_le_mul_right (tsum_post_trace_le _ _) _) (mul_le_mul_right hreserve _)

private theorem direct_step (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (scope : SigningScope D setup.pk S)
    {A : QReg} (W : QReg) (e : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × W)
    (r n : ℕ) (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × Database D DigestBits))
    (cap : n ≤ 2 ^ 64) (live : servedLoadGuard h = false) :
    let post := deferredPortPost inside setup (.inl ()) W e c h ρ ()
    (liveBudget scope (r + 1) n c h ρ).Step
      (fun _ : Unit => liveBudget scope r n c h post) liveRate 1 := by
  intro post
  let eligible := cacheEligible D setup.pk c
  let mask := scope.unsigned c
  have occ : reserve mask r post ≤ reserve mask (r + 1) ρ := by
    simpa only [reserve, traceMass, post, deferredPortPost, Nat.cast_add, Nat.cast_one] using
      (occupancyReserve_direct_le inside setup c.installed h W e r mask ρ)
  have trace : traceMass post ≤ traceMass ρ :=
    (trace_and_occupancy_direct inside setup c.installed h W e mask ρ).1
  refine ⟨?_, ?_⟩
  · simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, liveBudget]
    exact add_le_add (mul_le_mul_right trace _) (mul_le_mul_right occ _)
  · simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, one_mul]
    have query := rpow_inv_two_databaseScorePotential_coveragePort_direct_le D inside setup
      c.installed h W e liveParse 2 n (servedDisclosures h) eligible ρ.posSemidef
    have mean := liveMean_trace_le_auxiliary scope (r + 1) n c h ρ cap live
    have charge : (ENNReal.ofReal (12 * liveMean n h * ρ.matrix.trace.re)) ^ (2⁻¹ : ℝ) ≤
        liveRate * (liveBudget scope (r + 1) n c h ρ).auxiliary ^ (2⁻¹ : ℝ) := by
      rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12), ENNReal.ofReal_ofNat,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), liveRate]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow mean (by norm_num)) _
    calc
      _ ≤ (liveBudget scope (r + 1) n c h ρ).primary ^ (2⁻¹ : ℝ) +
          (ENNReal.ofReal (12 * liveMean n h * ρ.matrix.trace.re)) ^ (2⁻¹ : ℝ) := by
        apply root_add_le _ (mul_le_mul_right occ _)
        change (QuantumRuntime.potential (liveFactor eligible n h)
          (deferredPortPost inside setup (.inl ()) W e c h ρ ()).matrix) ^ (2⁻¹ : ℝ) ≤ _
        unfold deferredPortPost
        erw [DSubInstrument.matrix_post]
        exact query
      _ ≤ _ := add_le_add le_rfl charge

/-- Local instruments sum the continuation bounds on their actual posts. -/
theorem liveValue_local_le (scope : SigningScope D pk S) {A : QReg}
    (op : LocalSig.instruments.{0}.Op A) (r n : ℕ) (c : NonceCache) (h : List HashOutput)
    (ρ : SubState (A × Database D DigestBits)) :
    (∑' z, ((liveBudget scope r n c h (((LocalSig.Interp.instruments op).frame
      (Database D DigestBits)).post ρ z)).bound liveRate r) ^ (2 : ℝ)) ≤
      ((liveBudget scope r n c h ρ).bound liveRate r) ^ (2 : ℝ) := by
  simpa only [Nat.sub_zero] using tsum_square_le (local_step scope op r n c h ρ) (Nat.zero_le r)

/-- A direct query spends a unit of reserve and one root charge. -/
theorem liveValue_direct_le (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (scope : SigningScope D setup.pk S)
    {A : QReg} (W : QReg) (e : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × W)
    (r n : ℕ) (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × Database D DigestBits))
    (cap : n ≤ 2 ^ 64) (live : servedLoadGuard h = false) :
    ((liveBudget scope r n c h (deferredPortPost inside setup (.inl ()) W e c h ρ ()
      )).bound liveRate r) ^ (2 : ℝ) ≤
      ((liveBudget scope (r + 1) n c h ρ).bound liveRate (r + 1)) ^ (2 : ℝ) := by
  simpa using tsum_square_le (direct_step inside setup scope W e r n c h ρ cap live)
    (Nat.le_add_left 1 r)

/-- Exposing a signing register preserves both budgets when the disclosures agree. -/
theorem liveValue_relabel_le (scope : SigningScope D pk S) {A : QReg}
    (W : QReg) (e : A ≃ Unit × W) (r n : ℕ) (c : NonceCache) (h h' : List HashOutput)
    (ρ : SubState (A × Database D DigestBits))
    (disclosures : servedDisclosures h' = servedDisclosures h) :
    ((liveBudget scope r n c h' (A := QReg.of (Unit × W)) (((SubInstrument.relabel e).frame
      (Database D DigestBits)).post ρ ())).bound liveRate r) ^ (2 : ℝ) ≤
      ((liveBudget scope r n c h ρ).bound liveRate r) ^ (2 : ℝ) := by
  have same : liveBudget scope r n c h' (A := QReg.of (Unit × W)) =
      liveBudget scope r n c h (A := QReg.of (Unit × W)) := by
    funext σ
    simp only [liveBudget, liveFactor, liveMean, disclosures]
  rw [same]
  let op := SubInstrument.relabel (B := QReg.of (Unit × W)) e
  have relabelled := liveValue_local_le scope (A := A)
    ⟨Unit, fun _ => QReg.of (Unit × W), op⟩ r n c h ρ
  simpa only [LocalSig.Interp.instruments_apply, op, tsum_fintype, Finset.univ_unique,
    Finset.sum_singleton] using relabelled

private theorem initial_score_eq_zero (eligible : Finset D) (n : ℕ) (h : List HashOutput) :
    databaseScore liveParse 2 n (servedDisclosures h) eligible Database.empty = 0 := by
  have crossing (m : ℕ) (d : Disclosures) : ledgerCrossingProbability liveParse 2 m d = 0 := by
    have below (k : ℕ) (s : Disclosures) : ¬ (2 : ℝ) ≤ meanCandidatePotential liveParse k s :=
      not_le_of_gt ((show meanCandidatePotential liveParse k s ≤ 1 from
        Finset.expect_le Finset.univ_nonempty (fun y _ => (completionPotential_mem_Icc ..).2)
        ).trans_lt (by norm_num))
    induction m generalizing d with
    | zero => simp [ledgerCrossingProbability, below]
    | succ m ih => simp [ledgerCrossingProbability, below, ih]
  rw [databaseScore, show eligibleViews liveParse eligible Database.empty = ∅ by
    ext; simp [eligibleViews, Database.empty], unionProbability_empty, crossing]
  simp [coverageScore]

/-- The live continuation bound at an empty ledger and database. -/
noncomputable def liveEnvelope (r n : ℕ) : ℝ :=
  (√(guardRate * r) +
    (r * √12 + 1) * √(2 * liveMean n [] + guardRate * liveScale * r)) ^ 2

/-- At initialization the candidate score is zero. The auxiliary budget is bounded
by twice the independent mean plus the scaled reserve. -/
theorem liveBudget_init_le (scope : SigningScope D pk S) (r n : ℕ) (cap : n ≤ 2 ^ 64)
    {A : QReg} (ρ : SubState A) :
    ((liveBudget scope r n (fun _ => none) []
      (ρ.prod (compressedRuntime D DigestBits).init)).bound liveRate r) ^ (2 : ℝ) ≤
      ENNReal.ofReal (liveEnvelope r n) := by
  let initial := ρ.prod (compressedRuntime D DigestBits).init
  let budget := liveBudget scope r n (fun _ => none) [] initial
  let c : NonceCache := fun _ => none
  have initialScore : QuantumRuntime.potential (liveFactor (cacheEligible D pk c) n [])
      initial.matrix = 0 := by
    exact databasePotential_init_eq_zero _ (liveScore_nonneg _ _ _)
      (initial_score_eq_zero _ _ _) ρ
  have htrace : traceMass initial ≤ 1 :=
    ENNReal.ofReal_le_one.mpr initial.trace_re_le_one
  have hreserve : reserve (scope.unsigned c) r initial ≤ r := by
    unfold reserve initial
    rw [occupancyPotential_init_eq_zero, zero_add]
    exact mul_le_of_le_one_right' htrace
  have hm : liveMean n [] ∈ Set.Icc 0 liveScale := by
    apply liveMean_mem_Icc n [] cap
    classical
    simp [servedLoadGuard, servedDisclosures_empty, LoadOverflow]
  have hg : 0 ≤ guardRate := guardRate_nonneg
  have hb : 0 ≤ guardRate * liveScale := mul_nonneg hg (by norm_num [liveScale])
  have hp : budget.primary ≤ ENNReal.ofReal (guardRate * r) := by
    change QuantumRuntime.potential (liveFactor (cacheEligible D pk c) n []) _ +
      ENNReal.ofReal guardRate * reserve (scope.unsigned c) r initial ≤ _
    rw [initialScore, zero_add, ENNReal.ofReal_mul hg, ENNReal.ofReal_natCast]
    exact mul_le_mul_right hreserve _
  have haux : budget.auxiliary ≤ ENNReal.ofReal
      (2 * liveMean n [] + guardRate * liveScale * r) := by
    change ENNReal.ofReal (scaledCoverageScore liveScale (liveMean n [])) * traceMass initial +
      ENNReal.ofReal (guardRate * liveScale) * reserve (scope.unsigned c) r initial ≤ _
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hm.1) (mul_nonneg hb (by positivity)),
      ENNReal.ofReal_mul hb, ENNReal.ofReal_natCast]
    refine add_le_add ((mul_le_of_le_one_right' htrace).trans
      (ENNReal.ofReal_le_ofReal (scaledCoverageScore_bounds _ _
        (by norm_num [liveScale]) hm).2)) (mul_le_mul_right hreserve _)
  have castRoot (x : ℝ) (hx : 0 ≤ x) :
      ENNReal.ofReal √x = (ENNReal.ofReal x) ^ (2⁻¹ : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]
  have root12 : ENNReal.ofReal √(12 : ℝ) = liveRate := by
    rw [castRoot 12 (by norm_num)]
    norm_num [liveRate]
  unfold liveEnvelope
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_one,
    root12, castRoot (guardRate * r) (mul_nonneg hg (by positivity)),
    castRoot _ (add_nonneg (mul_nonneg (by norm_num) hm.1) (mul_nonneg hb (by positivity))),
    ← ENNReal.rpow_natCast]
  change (budget.bound liveRate r) ^ (2 : ℝ) ≤
    ((ENNReal.ofReal (guardRate * r)) ^ (2⁻¹ : ℝ) + (r * liveRate + 1) *
      (ENNReal.ofReal (2 * liveMean n [] + guardRate * liveScale * r)) ^ (2⁻¹ : ℝ)) ^ (2 : ℝ)
  exact ENNReal.rpow_le_rpow (add_le_add (ENNReal.rpow_le_rpow hp (by norm_num))
    (mul_le_mul_right (ENNReal.rpow_le_rpow haux (by norm_num)) _)) (by norm_num)

end SLHDSA.SHAKE128s.CanonicalOverlay
