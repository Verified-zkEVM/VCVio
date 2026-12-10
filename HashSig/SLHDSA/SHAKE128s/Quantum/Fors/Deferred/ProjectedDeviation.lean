/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.ProjectedCharge
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LedgerVariance
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Horizon
import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.SigningPort

/-!
# The live ledger mean on the deferred projected run

A direct call of the FORS budget is charged the live ledger mean `liveMean (s - |h|) h` times the
weight of its input on the message-digest eligible rows (`projectedLiveCharge`). This file bounds
the deferred projected run of that charge, stopped at the load guard, by the exact ideal mean
`μ₀ = liveMean s []` times the run of the message-cell row weight (`directRowWeight`), plus `q`
times `2 √(ledgerVariance s) + occupancyReserveRate · q`, where
`occupancyReserveRate = kappaReserve 1 · 2⁻⁹¹ / 2¹²⁸`
(`deferredProjectedRun_projectedLiveCharge_le`). The second term is the occupancy reserve: each of
the `q` direct calls may add one occupied database record, and a fresh signing nonce meets a given
record with probability `2⁻¹²⁸`, at a cost of at most `kappaReserve 1 · 2⁻⁹¹` to the `κ = 1` score.

The live mean is at most `μ₀` plus its positive excess, and the excess is at most the
**ledger excess** `ledgerExcess s m d`: the backward average over `m` further independent reads of
the positive excess of the zero-horizon mean over `μ₀`. The ledger excess is a martingale in the
independent reads, at most the live mean, and grows with the horizon; at the start it is at most
`√(ledgerVariance s)`. On the projected run its `κ = 1` scaled score, with an occupancy reserve for
the database records that a signing read may meet, pays the excess charge at every direct call
(`deviationValue`, `deviationBudget`).
-/

public section

open Quantum Matrix OracleComp IPFunctor
open scoped ENNReal ComplexOrder BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumComp QuantumRuntime QuantumGame ForsCoverage NonceCache AdaptiveFors

/-! ## The ledger excess -/

/-- The backward average over `m` further independent reads of the positive excess of the
zero-horizon mean over the exact ideal mean `liveMean s []`. -/
noncomputable def ledgerExcess (s m : ℕ) (d : Disclosures) : ℝ :=
  disclosureAverage liveParse
    (fun e => max (meanCandidatePotential liveParse 0 e - liveMean s []) 0) m d

/-- The ledger excess is a martingale in the independent reads. -/
theorem ledgerExcess_succ (s m : ℕ) (d : Disclosures) :
    ledgerExcess s (m + 1) d = 𝔼 y, ledgerExcess s m (disclose d (liveParse y)) :=
  disclosureAverage_succ ..

/-- The ledger excess is nonnegative. -/
theorem ledgerExcess_nonneg (s m : ℕ) (d : Disclosures) : 0 ≤ ledgerExcess s m d :=
  disclosureAverage_nonneg _ (fun _ => le_max_right _ _) m d

private theorem liveMean_nonneg (n : ℕ) (h : List HashOutput) : 0 ≤ liveMean n h := by
  rw [liveMean_eq, meanCandidatePotential_eq_disclosureAverage]
  exact disclosureAverage_nonneg _ (fun e => Finset.expect_nonneg fun _ _ =>
    (completionPotential_mem_Icc ..).1) n _

private theorem meanCandidatePotential_live_nonneg (e : Disclosures) :
    0 ≤ meanCandidatePotential liveParse 0 e :=
  Finset.expect_nonneg fun _ _ => (completionPotential_mem_Icc ..).1

/-- **Jensen.** The positive excess of the mean over `μ₀` is at most the ledger excess. -/
theorem max_meanCandidatePotential_sub_le_ledgerExcess (s m : ℕ) (d : Disclosures) :
    max (meanCandidatePotential liveParse m d - liveMean s []) 0 ≤ ledgerExcess s m d := by
  have : Nonempty DigestBits := ⟨bitsEquiv (Classical.arbitrary _)⟩
  refine max_le ?_ (ledgerExcess_nonneg s m d)
  have shift := disclosureAverage_add liveParse (meanCandidatePotential liveParse 0)
    (fun _ => -liveMean s []) m d
  rw [disclosureAverage_const] at shift
  calc
    _ = disclosureAverage liveParse
          (fun e => meanCandidatePotential liveParse 0 e + -liveMean s []) m d := by
        rw [shift, meanCandidatePotential_eq_disclosureAverage, sub_eq_add_neg]
    _ ≤ _ := disclosureAverage_mono _ (fun e => by
        rw [← sub_eq_add_neg]; exact le_max_left _ _) m d

/-- The ledger excess is at most the mean candidate potential. -/
theorem ledgerExcess_le_meanCandidatePotential (s m : ℕ) (d : Disclosures) :
    ledgerExcess s m d ≤ meanCandidatePotential liveParse m d := by
  rw [meanCandidatePotential_eq_disclosureAverage]
  refine disclosureAverage_mono _ (fun e => max_le ?_ (meanCandidatePotential_live_nonneg e)) m d
  linarith [liveMean_nonneg s []]

private theorem monotone_meanCandidatePotential_live :
    Monotone (meanCandidatePotential liveParse 0) := by
  intro d e hde
  rw [liveParse_eq, meanCandidatePotential_zero_eq_sum bitsEquiv.symm,
    meanCandidatePotential_zero_eq_sum bitsEquiv.symm]
  exact Finset.sum_le_sum fun i _ => monotone_instanceMass i hde

/-- **Horizon monotonicity.** One more independent read still to come does not lower the ledger
excess. -/
theorem ledgerExcess_le_succ (s m : ℕ) (d : Disclosures) :
    ledgerExcess s m d ≤ ledgerExcess s (m + 1) d := by
  have : Nonempty DigestBits := ⟨bitsEquiv (Classical.arbitrary _)⟩
  have mono := monotone_disclosureAverage liveParse
    (f := fun e => max (meanCandidatePotential liveParse 0 e - liveMean s []) 0)
    (fun d e hde => max_le_max (sub_le_sub_right (monotone_meanCandidatePotential_live hde) _)
      le_rfl) m
  rw [ledgerExcess_succ]
  calc
    ledgerExcess s m d = 𝔼 _ : DigestBits, ledgerExcess s m d := (Fintype.expect_const _).symm
    _ ≤ _ := Finset.expect_le_expect fun y _ => mono (le_disclose d (liveParse y))

/-- The ledger excess grows with the horizon. -/
theorem ledgerExcess_mono {s m m' : ℕ} (hm : m ≤ m') (d : Disclosures) :
    ledgerExcess s m d ≤ ledgerExcess s m' d := by
  induction hm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (ledgerExcess_le_succ s _ d)

/-- At the start the ledger excess is at most the ledger standard deviation. -/
theorem ledgerExcess_start_le (s : ℕ) :
    ledgerExcess s s (servedDisclosures []) ≤ √(ledgerVariance s) :=
  disclosureAverage_ledgerExcess_le_sqrt s

/-- On a live ledger, at most `2⁶⁴` further reads keep the ledger excess at most `2⁻⁹¹`, also
after one more signing read. -/
theorem ledgerExcess_disclose_le (s : ℕ) {m : ℕ} (hm : m ≤ 2 ^ 64) {h : List HashOutput}
    (live : servedLoadGuard h = false) (v : View) :
    ledgerExcess s m (disclose (servedDisclosures h) v) ≤ 1 / 2 ^ 91 :=
  (ledgerExcess_le_meanCandidatePotential s m _).trans (by
    rw [liveParse_eq]
    exact meanCandidatePotential_disclose_le bitsEquiv.symm m hm _
      ((not_loadOverflow_iff _).mp ((servedLoadGuard_eq_false_iff h).mp live)) v)

/-- On a live ledger, at most `2⁶⁴` further reads keep the ledger excess at most `2⁻⁹¹`. -/
theorem ledgerExcess_le_of_live (s : ℕ) {m : ℕ} (hm : m ≤ 2 ^ 64) {h : List HashOutput}
    (live : servedLoadGuard h = false) :
    ledgerExcess s m (servedDisclosures h) ≤ 1 / 2 ^ 91 :=
  (ledgerExcess_le_meanCandidatePotential s m _).trans (by
    rw [liveParse_eq]
    exact meanCandidatePotential_served_le_of_live bitsEquiv.symm m hm h live)

/-! ## Charges on the direct-call rows -/

section charges

variable {B : ℕ} (D : Finset Bytes) (address : QuantumGame.Address B → D)

/-- The deviation charge: the positive excess of the live ledger mean over `μ₀ = liveMean s []`
times the weight of a direct call on the message-digest eligible rows. -/
noncomputable def deviationCharge (setup : Setup) (s : ℕ) : NonceCache → ProjectedWeight B D :=
  fun c h i σ => ENNReal.ofReal (max (liveMean (s - h.length) h - liveMean s []) 0) *
    directRowWeight D (fun x => address x ∈ messageEligible D setup.pk c) h i σ

/-- The live charge is at most `μ₀` times the message-cell row weight plus the deviation charge,
on positive inputs. -/
theorem projectedLiveCharge_le (setup : Setup) (s : ℕ) (c : NonceCache) (h : List HashOutput)
    (i : (referenceSpec (QuantumGame.Address B)).Port) {σ} (positive : σ.PosSemidef) :
    projectedLiveCharge D address setup s c h i σ ≤
      ENNReal.ofReal (liveMean s []) *
          directRowWeight D (fun x => address x ∈ messageCells D setup.pk) h i σ +
        deviationCharge D address setup s c h i σ := by
  cases i with
  | inr m => simp [deviationCharge]
  | inl u =>
    simp only [projectedLiveCharge_inl, deviationCharge, directRowWeight_inl]
    have split : ENNReal.ofReal (liveMean (s - h.length) h) ≤ ENNReal.ofReal (liveMean s []) +
        ENNReal.ofReal (max (liveMean (s - h.length) h - liveMean s []) 0) := by
      rw [← ENNReal.ofReal_add (liveMean_nonneg s []) (le_max_right _ _)]
      have := le_max_left (liveMean (s - h.length) h - liveMean s []) 0
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have rows := rowWeight_mono (p := fun q : QuantumGame.Address B × DigestBits =>
      address q.1 ∈ messageEligible D setup.pk c)
      (r := fun q : QuantumGame.Address B × DigestBits => address q.1 ∈ messageCells D setup.pk)
      (fun _ hx => (mem_messageEligible.mp hx).2) positive
    calc
      _ ≤ (ENNReal.ofReal (liveMean s []) +
            ENNReal.ofReal (max (liveMean (s - h.length) h - liveMean s []) 0)) *
          rowWeight (fun q : QuantumGame.Address B × DigestBits =>
            address q.1 ∈ messageEligible D setup.pk c) σ := by gcongr
      _ ≤ _ := by rw [add_mul]; gcongr

end charges

/-! ## The deviation value -/

/-- The `κ = 1` score of the ledger excess at horizon `s - |h|`, on the interval `[0, 2⁻⁹¹]`. -/
noncomputable def deviationScore (s : ℕ) (h : List HashOutput) : ℝ :=
  scaledKappaScore 1 (1 / 2 ^ 91) (ledgerExcess s (s - h.length) (servedDisclosures h))

/-- The occupancy reserve rate `kappaReserve 1 · 2⁻⁹¹ / 2¹²⁸` of the deviation value: its charge
per occupied database record that a fresh signing nonce may meet. -/
noncomputable def occupancyReserveRate : ℝ := kappaReserve 1 * (1 / 2 ^ 91) / Fintype.card Digest

theorem occupancyReserveRate_nonneg : 0 ≤ occupancyReserveRate :=
  div_nonneg (mul_nonneg (kappaReserve_nonneg one_pos) (by norm_num)) (Nat.cast_nonneg _)

private theorem le_scaledKappaScore_one {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1 / 2 ^ 91) :
    x ≤ scaledKappaScore 1 (1 / 2 ^ 91) x :=
  (scaledKappaScore_bounds zero_le_one _ x (by positivity) ⟨hx, hb⟩).1

theorem deviationScore_nonneg {s : ℕ} (hs : s ≤ 2 ^ 64) {h : List HashOutput}
    (live : servedLoadGuard h = false) : 0 ≤ deviationScore s h :=
  (ledgerExcess_nonneg ..).trans (le_scaledKappaScore_one (ledgerExcess_nonneg ..)
    (ledgerExcess_le_of_live s (by omega) live))

variable {B : ℕ} (D : Finset Bytes)

/-- The inner potential: the deviation score times the trace, plus the occupancy reserve of the
unsigned signing families and of the occupancy that `q` further direct calls may add. -/
noncomputable def deviationPotential {pk : PublicKey} {S : Finset Bytes}
    (scope : SigningScope D pk S) (q s : ℕ) {A : QReg} (c : NonceCache) (h : List HashOutput)
    (ρ : SubState (A × Database D DigestBits)) : ℝ≥0∞ :=
  ENNReal.ofReal (deviationScore s h) * ENNReal.ofReal ρ.matrix.trace.re +
    ENNReal.ofReal occupancyReserveRate *
      (QuantumRuntime.potential (occupancyFactor (Y := DigestBits) (scope.unsigned c)) ρ.matrix +
        q * ENNReal.ofReal ρ.matrix.trace.re)

/-- The deviation value: the inner potential once for each direct call still to come. -/
noncomputable def deviationValue {pk : PublicKey} {S : Finset Bytes}
    (scope : SigningScope D pk S) (q s : ℕ) : ProjectedBound D :=
  fun _ t c h ρ => ((q - t : ℕ) : ℝ≥0∞) * deviationPotential D scope q s c h ρ

/-- A local instrument does not raise the inner potential summed over its outcomes. -/
theorem tsum_deviationPotential_frame_le {pk : PublicKey} {S : Finset Bytes}
    (scope : SigningScope D pk S) (q s : ℕ) {A : QReg} {ι : Type} {U : ι → QReg}
    (op : DSubInstrument A ι (fun z => (U z).carrier)) (c : NonceCache) (h : List HashOutput)
    (ρ : SubState (A × Database D DigestBits)) :
    (∑' z, deviationPotential D scope q s c h ((op.frame (Database D DigestBits)).post ρ z)) ≤
      deviationPotential D scope q s c h ρ := by
  have trace := tsum_ofReal_trace_post_le (op.frame (Database D DigestBits)) ρ
  have occ : (∑' z, QuantumRuntime.potential (occupancyFactor (Y := DigestBits) (scope.unsigned c))
      ((op.frame (Database D DigestBits)).post ρ z).matrix) ≤
      QuantumRuntime.potential (occupancyFactor (Y := DigestBits) (scope.unsigned c)) ρ.matrix := by
    simpa only [DSubInstrument.matrix_post] using QuantumRuntime.tsum_potential_frame_le
      (occupancyFactor (Y := DigestBits) (scope.unsigned c)) op ρ.posSemidef
  simp only [deviationPotential, tsum_add, ENNReal.tsum_mul_left, mul_add]
  gcongr

variable (address : QuantumGame.Address B → D) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup)

/-- A live direct call pays the deviation charge out of one unit of the deviation value. -/
theorem deviationValue_direct_le
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {S : Finset Bytes} (scope : SigningScope D setup.pk S) {q s : ℕ} (hs : s ≤ 2 ^ 64)
    {A : QReg} (W : QReg) (e : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × W)
    (t : ℕ) (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × Database D DigestBits))
    (ht : t + 1 ≤ q) (live : servedLoadGuard h = false) :
    deviationValue D scope q s _ (t + 1) c h
        (projectedPost D address setup c.installed h (.inl ()) W e ρ ()) +
      deviationCharge D address setup s c h (.inl ())
        (callInput e (Database D DigestBits) ρ.matrix) ≤ deviationValue D scope q s A t c h ρ := by
  set post := projectedPost D address setup c.installed h (.inl ()) W e ρ ()
  have trace := ofReal_trace_projectedPost_le D address setup c.installed h (.inl ()) W e ρ ()
  have occ := occupancyPotential_projectedPost_inl_le D address setup separated c.installed h
    (scope.unsigned c) (scope.unsigned_subset_messageCells c) W e ρ
  have excess := ledgerExcess_le_of_live s (m := s - h.length) (by omega) live
  have charge : deviationCharge D address setup s c h (.inl ())
      (callInput e (Database D DigestBits) ρ.matrix) ≤
      ENNReal.ofReal (deviationScore s h) * ENNReal.ofReal ρ.matrix.trace.re := by
    simp only [deviationCharge, directRowWeight_inl]
    gcongr
    · rw [liveMean_eq, deviationScore]
      exact (max_meanCandidatePotential_sub_le_ledgerExcess s _ _).trans
        (le_scaledKappaScore_one (ledgerExcess_nonneg ..) excess)
    · refine (rowWeight_le_trace _ (posSemidef_callInput e ρ.posSemidef)).trans_eq ?_
      rw [trace_callInput]
  have hq : ((q - t : ℕ) : ℝ≥0∞) = ((q - (t + 1) : ℕ) : ℝ≥0∞) + 1 := by
    rw [← Nat.cast_add_one]; congr 1; omega
  have hn : ((q - (t + 1) : ℕ) : ℝ≥0∞) ≤ q := by exact_mod_cast Nat.sub_le _ _
  simp only [deviationValue, deviationPotential]
  rw [hq]
  generalize ((q - (t + 1) : ℕ) : ℝ≥0∞) = n at *
  generalize ENNReal.ofReal (deviationScore s h) = a at *
  generalize ENNReal.ofReal occupancyReserveRate = r
  generalize ENNReal.ofReal post.matrix.trace.re = T' at *
  generalize ENNReal.ofReal ρ.matrix.trace.re = T at *
  generalize QuantumRuntime.potential (occupancyFactor (Y := DigestBits) (scope.unsigned c))
    post.matrix = O' at *
  generalize QuantumRuntime.potential (occupancyFactor (Y := DigestBits) (scope.unsigned c))
    ρ.matrix = O at *
  calc
    _ ≤ n * (a * T + r * (O + T + q * T)) + a * T := by gcongr
    _ = n * (a * T + r * (O + q * T)) + (n * (r * T) + a * T) := by ring
    _ ≤ n * (a * T + r * (O + q * T)) + (a * T + r * (O + q * T)) := by
        rw [add_comm (n * (r * T))]
        gcongr (n * (a * T + r * (O + q * T))) + (a * T + ?_)
        calc
          n * (r * T) ≤ q * (r * T) := by gcongr
          _ = r * (q * T) := by ring
          _ ≤ r * (O + q * T) := by gcongr; exact le_add_self
    _ = _ := by ring

/-- A repeated or invalid signing request with no new disclosure does not raise the deviation
value: the horizon only shortens. -/
theorem deviationValue_relabel_le {pk : PublicKey} {S : Finset Bytes}
    (scope : SigningScope D pk S) {q s : ℕ} (hs : s ≤ 2 ^ 64) {A : QReg} (W : QReg)
    (e : A ≃ Unit × W) (t : ℕ) (c : NonceCache) (h h' : List HashOutput)
    (ρ : SubState (A × Database D DigestBits)) (live : servedLoadGuard h = false)
    (same : servedDisclosures h' = servedDisclosures h) (longer : h.length ≤ h'.length) :
    deviationValue D scope q s (QReg.of (Unit × W)) t c h'
        (((SubInstrument.relabel e).frame (Database D DigestBits)).post ρ ()) ≤
      deviationValue D scope q s A t c h ρ := by
  have score : deviationScore s h' ≤ deviationScore s h := by
    rw [deviationScore, deviationScore, same]
    exact scaledKappaScore_le_scaledKappaScore ⟨zero_le_one, le_rfl⟩ (by positivity)
      (ledgerExcess_le_of_live s (by omega) live) (ledgerExcess_mono (by omega) _)
  have frame := tsum_deviationPotential_frame_le D scope q s
    (U := fun _ : Unit => QReg.of (Unit × W)) (SubInstrument.relabel e) c h ρ
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at frame
  refine mul_le_mul_right (le_trans ?_ frame) _
  simp only [deviationPotential]
  gcongr

private theorem ofReal_databaseWeight_add_occupied (mask : Finset D) {x : ℝ} (hx : 0 ≤ x)
    {A : QReg} (σ : SubState (A × Database D DigestBits)) :
    ENNReal.ofReal (databaseWeight (fun db => x + occupancyReserveRate * occupiedCount mask db)
        σ.matrix) =
      ENNReal.ofReal x * ENNReal.ofReal σ.matrix.trace.re + ENNReal.ofReal occupancyReserveRate *
        QuantumRuntime.potential (occupancyFactor (Y := DigestBits) mask) σ.matrix := by
  have split :
      databaseWeight (fun db => x + occupancyReserveRate * occupiedCount mask db) σ.matrix =
      databaseWeight (fun _ => x) σ.matrix +
        occupancyReserveRate * databaseWeight (occupiedCount mask) σ.matrix := by
    rw [databaseWeight_add, databaseWeight_const_mul]
  rw [split, ENNReal.ofReal_add (databaseWeight_nonneg _ (fun _ => hx) σ.posSemidef)
    (mul_nonneg occupancyReserveRate_nonneg (databaseWeight_nonneg _ (occupiedCount_nonneg mask)
      σ.posSemidef)), databaseWeight_const, ENNReal.ofReal_mul hx,
    ENNReal.ofReal_mul occupancyReserveRate_nonneg,
    ofReal_databaseWeight_eq_potential _ (occupiedCount_nonneg mask)]
  rfl

/-- A live first signing request does not raise the deviation value, averaged over its fresh
nonce and its replies: the ledger excess is a martingale in the signing read, and the occupancy
reserve pays the database records the read may meet. -/
theorem deviationValue_fresh_le {S : Finset Bytes} (scope : SigningScope D setup.pk S)
    {q s : ℕ} (hs : s ≤ 2 ^ 64) {A : QReg} (m : Message) (W : QReg) (e : A ≃ Unit × W) (t : ℕ)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × Database D DigestBits))
    (f : scope.frames) (valid : m.frame = some f.val) (absent : c f.val = none)
    (hlen : h.length + 1 ≤ s) (live : servedLoadGuard h = false) :
    (withSigningNonce S c (some f.val) fun c' => ∑' z,
      deviationValue D scope q s _ t c' (referenceLedger (QuantumGame.Address B) (.inr m) z h)
        (deferredPortPost inside setup (.inr m) W e c' h ρ z)) ≤
      deviationValue D scope q s A t c h ρ := by
  classical
  simp only [deviationValue, ENNReal.tsum_mul_left, withSigningNonce_mul_left]
  refine mul_le_mul_right ?_ _
  set d := servedDisclosures h
  set M := s - (h.length + 1)
  have hM : s - h.length = M + 1 := by omega
  have mem : f.val ∈ S := scope.tape f.property
  let addr := signingFamily setup.pk f.val (scope.raw f.val f.property)
  let mask := scope.unsigned c
  let w (y : DigestBits) := ledgerExcess s M (disclose d (liveParse y))
  let after : Digest → DigestBits → Database D DigestBits → ℝ := fun _ y _ =>
    scaledKappaScore 1 (1 / 2 ^ 91) (w y)
  have hcap (y : DigestBits) : w y ≤ 1 / 2 ^ 91 := ledgerExcess_disclose_le s (by omega) live _
  have ha : ∀ r y db, 0 ≤ after r y db := fun _ y _ =>
    (ledgerExcess_nonneg ..).trans (le_scaledKappaScore_one (ledgerExcess_nonneg ..) (hcap y))
  have contract := deferredSigningWeight_le_of_freshReadWeight inside setup m W e c h valid
    (scope.raw f.val f.property) mask S mem absent ρ occupancyReserveRate after
    (fun _ => deviationScore s h) occupancyReserveRate_nonneg ha (fun σ hσ => by
      apply freshReadWeight_add_occupancy_le addr mask (scope.signingFamily_mem_unsigned c f absent)
        after (fun _ => deviationScore s h) (kappaReserve 1 * (1 / 2 ^ 91)) _ hσ
      intro _ _ v
      have read := scaledKappaScore_read_le ⟨one_pos, le_rfl⟩ (0 : DigestBits) w (1 / 2 ^ 91)
        (by positivity) (fun y => ⟨ledgerExcess_nonneg .., hcap y⟩) v
      rw [← ledgerExcess_succ, ← hM] at read
      simpa only [readMass_singleton, Finset.mul_sum, after, deviationScore] using read)
  rw [ofReal_databaseWeight_add_occupied D mask (deviationScore_nonneg hs live)] at contract
  have first : (withSigningNonce S c (some f.val) fun c' => ∑' z : SigningResult,
      (ENNReal.ofReal (deviationScore s (referenceLedger (QuantumGame.Address B) (.inr m) z h)) *
          ENNReal.ofReal (deferredPortPost inside setup (.inr m) W e c' h ρ z).matrix.trace.re +
        ENNReal.ofReal occupancyReserveRate * QuantumRuntime.potential
          (occupancyFactor (Y := DigestBits) (scope.unsigned c'))
          (deferredPortPost inside setup (.inr m) W e c' h ρ z).matrix)) =
      deferredSigningWeight inside setup m W e c h S f.val (signingDigestScore fun r y db =>
        after r y db + occupancyReserveRate * occupiedCount (mask \ Finset.univ.map addr) db)
        ρ := by
    rw [deferredSigningWeight_eq, withSigningNonce_fresh mem absent,
      withSigningNonce_fresh mem absent]
    refine tsum_congr fun v => congrArg (_ * ·) (tsum_congr fun z => ?_)
    erw [← deferredPortPost_eq]
    rw [scope.unsigned_update c f v]
    by_cases zero : (deferredPortPost inside setup (.inr m) W e
      (Function.update c f.val (some v)) h ρ z).matrix = 0
    · simp only [zero, databaseWeight_zero, QuantumRuntime.potential, map_zero, Matrix.trace_zero,
        Complex.zero_re, mul_zero, ENNReal.ofReal_zero, add_zero]
    obtain ⟨word, rfl⟩ := deferredPortPost_fresh_reply inside setup m W e valid c v
      (scope.raw f.val f.property v) h ρ z zero
    have installed : NonceCache.installed (Function.update c f.val (some v)) f.val = v :=
      NonceCache.installed_update_self c f.val v
    have ledger : referenceLedger (QuantumGame.Address B) (.inr m)
        (some (v, word), assembleSignature setup (some (v, word))) h = h ++ [word] := by
      erw [referenceLedger_inr]
      exact serveSigningDigest_some h (v, word)
    have score : deviationScore s (h ++ [word]) = after v (bitsEquiv word) Database.empty := by
      simp only [deviationScore, after, w, List.length_append, List.length_singleton,
        servedDisclosures_append, liveParse_eq, Equiv.symm_apply_apply, M, d]
    rw [installed, ledger, score, ← ofReal_databaseWeight_add_occupied D _ (ha v _ Database.empty),
      signingDigestScore_some]
  have second : (withSigningNonce S c (some f.val) fun c' => ∑' z : SigningResult,
      ENNReal.ofReal (deferredPortPost inside setup (.inr m) W e c' h ρ z).matrix.trace.re) ≤
      ENNReal.ofReal ρ.matrix.trace.re := by
    refine (withSigningNonce_mono _ _ _ fun c' => ?_).trans
      (le_of_eq (withSigningNonce_const _ _ _ _))
    refine le_trans (le_of_eq (tsum_congr fun z => ?_)) (tsum_ofReal_trace_post_le
      ((compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup c'.installed (.inr m) W e h)) ρ)
    erw [deferredPortPost_eq]
  calc
    _ = (withSigningNonce S c (some f.val) fun c' => ∑' z : SigningResult,
          (ENNReal.ofReal (deviationScore s
              (referenceLedger (QuantumGame.Address B) (.inr m) z h)) *
              ENNReal.ofReal (deferredPortPost inside setup (.inr m) W e c' h ρ z).matrix.trace.re +
            ENNReal.ofReal occupancyReserveRate * QuantumRuntime.potential
              (occupancyFactor (Y := DigestBits) (scope.unsigned c'))
              (deferredPortPost inside setup (.inr m) W e c' h ρ z).matrix)) +
        ENNReal.ofReal occupancyReserveRate * q * (withSigningNonce S c (some f.val) fun c' =>
          ∑' z : SigningResult,
            ENNReal.ofReal
              (deferredPortPost inside setup (.inr m) W e c' h ρ z).matrix.trace.re) := by
        rw [← withSigningNonce_mul_left, ← withSigningNonce_add]
        congr 1
        funext c'
        rw [← ENNReal.tsum_mul_left, ← tsum_add]
        congr 1
        funext z
        simp only [deviationPotential]
        ring
    _ ≤ _ := by
        rw [first]
        refine (add_le_add contract (mul_le_mul_right second _)).trans_eq ?_
        simp only [deviationPotential, mask]
        ring

/-- **The deviation budget.** On a publicly separated setup and a horizon of at most `2⁶⁴`
signing requests, the deviation value pays the deviation charge of the run stopped at the load
guard. -/
theorem deviationBudget (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {S : Finset Bytes} (scope : SigningScope D setup.pk S) (q s : ℕ) (hs : s ≤ 2 ^ 64) :
    ProjectedChargeBudget D address inside setup scope servedLoadGuard q s
      (deviationCharge D address setup s) (deviationValue D scope q s) where
  direct_zero c h := by
    simp only [deviationCharge, directRowWeight_zero, mul_zero]
  signing_zero c h m σ := by simp [deviationCharge]
  local_le o t c h ρ := by
    simp only [deviationValue, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (tsum_deviationPotential_frame_le D scope q s _ c h ρ) _
  direct_le W e t c h ρ ht _ live :=
    deviationValue_direct_le D address setup separated scope hs W e t c h ρ ht live
  relabel_le W e t c h h' ρ live _ same longer :=
    deviationValue_relabel_le D scope hs W e t c h h' ρ live same longer
  fresh_le m W e t c h ρ f valid absent hlen live :=
    deviationValue_fresh_le D inside setup scope hs m W e t c h ρ f valid absent hlen live

/-! ## The live charge of the run -/

/-- At an empty cache, ledger and database the deviation value is at most `q` times
`2 √(ledgerVariance s) + kappaReserve 1 · 2⁻⁹¹ · q / 2¹²⁸`. -/
theorem deviationValue_init_le {pk : PublicKey} {S : Finset Bytes} (scope : SigningScope D pk S)
    (q s : ℕ) (hs : s ≤ 2 ^ 64) {A : QReg} (σ : SubState A) :
    deviationValue D scope q s A 0 (fun _ => none) []
        (σ.prod (SubState.basis (Database.empty : Database D DigestBits))) ≤
      ENNReal.ofReal (q * (2 * √(ledgerVariance s) +
        kappaReserve 1 * (1 / 2 ^ 91) * q / 2 ^ 128)) := by
  rw [← compressedRuntime_init]
  have live : servedLoadGuard [] = false := servedLoadGuard_nil
  have score : deviationScore s [] ≤ 2 * √(ledgerVariance s) := by
    unfold deviationScore
    rw [List.length_nil, Nat.sub_zero]
    have bounds := scaledKappaScore_bounds zero_le_one (1 / 2 ^ 91) _ (by positivity)
      ⟨ledgerExcess_nonneg s s _, ledgerExcess_le_of_live s hs live⟩
    linarith [bounds.2, ledgerExcess_start_le s]
  have trace : ENNReal.ofReal (σ.prod (compressedRuntime D DigestBits).init).matrix.trace.re ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (σ.prod (compressedRuntime D DigestBits).init).trace_re_le_one
  have rate : occupancyReserveRate = kappaReserve 1 * (1 / 2 ^ 91) / 2 ^ 128 := by
    rw [occupancyReserveRate, show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _,
      Nat.cast_pow, Nat.cast_ofNat]
  have nonneg : 0 ≤ 2 * √(ledgerVariance s) := by positivity
  unfold deviationValue deviationPotential
  rw [occupancyPotential_init_eq_zero, zero_add, Nat.sub_zero]
  calc _ ≤ (q : ℝ≥0∞) * (ENNReal.ofReal (2 * √(ledgerVariance s)) * 1 +
          ENNReal.ofReal occupancyReserveRate * (q * 1)) := by
        gcongr
    _ = _ := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul occupancyReserveRate_nonneg,
          ← ENNReal.ofReal_add nonneg (mul_nonneg occupancyReserveRate_nonneg (Nat.cast_nonneg _)),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), rate]
        ring_nf

include inside in
/-- **The live charge of the deferred projected run.** On a publicly separated setup, a program
with at most `q` direct calls and at most `s ≤ 2⁶⁴` signing requests, run from an empty cache,
ledger and database and stopped at the load guard, pays the live charge at most
`μ₀ = liveMean s []` times the unstopped run of the message-cell row weight, plus `q` times
`2 √(ledgerVariance s) + kappaReserve 1 · 2⁻⁹¹ · q / 2¹²⁸`. -/
theorem deferredProjectedRun_projectedLiveCharge_le
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {S : Finset Bytes} (scope : SigningScope D setup.pk S) {q s : ℕ} (hs : s ≤ 2 ^ 64)
    {Z : QReg → Type} {A : QReg}
    {p : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A}
    (cover : SigningFrameSupport scope.frames p)
    (direct : p.IsQueryBoundAt (.inl ()) q) (signing : p.IsQueryChargeBound signingCharge s)
    (σ : SubState A) :
    deferredProjectedRun D address S setup servedLoadGuard (projectedLiveCharge D address setup s)
        (fun _ _ _ _ _ => 0) p (fun _ => none) []
        (σ.prod (SubState.basis (Database.empty : Database D DigestBits))).matrix ≤
      ENNReal.ofReal (liveMean s []) *
          deferredProjectedRun D address S setup (fun _ => false)
            (fun _ => directRowWeight D (fun x => address x ∈ messageCells D setup.pk))
            (fun _ _ _ _ _ => 0) p (fun _ => none) []
            (σ.prod (SubState.basis (Database.empty : Database D DigestBits))).matrix +
        ENNReal.ofReal (q * (2 * √(ledgerVariance s) +
          kappaReserve 1 * (1 / 2 ^ 91) * q / 2 ^ 128)) := by
  refine (deferredProjectedRun_charge_le D address setup S (stop₂ := servedLoadGuard)
    (fun _ _ => rfl) (fun _ live => live) (ENNReal.ofReal (liveMean s []))
    (fun c h i _ positive => projectedLiveCharge_le D address setup s c h i positive) p _ _
    (SubState.posSemidef _)).trans ?_
  gcongr
  exact (deferredProjectedRun_charge_le_of_budget D address inside setup separated scope
    servedLoadGuard q s _ _ (deviationBudget D address inside setup separated scope q s hs) cover
    direct signing (by omega) (by simp) (by
      simpa only [compressedRuntime_init] using recordedSigningHistory_init D setup σ)).trans
    (deviationValue_init_le D scope q s hs σ)

end SLHDSA.SHAKE128s.CanonicalOverlay
