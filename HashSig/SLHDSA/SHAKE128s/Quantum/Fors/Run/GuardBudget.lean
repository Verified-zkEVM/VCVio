/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunBudget
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.QueryState
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Load
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.SigningFrameDomain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Domain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.SigningState
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.SigningPort
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LoadGuard
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Occupancy
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.History
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo

/-!
# A budget for actual FORS load-guard crossings

An overflow score averages over the remaining ideal disclosures. An occupancy
reserve pays for bias from the adversary's direct queries. At the first guard
crossing, the overflow score is one and pays the full incoming trace.
-/

public section

open Quantum Matrix
open scoped ENNReal BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open AdaptiveFors ForsCoverage QuantumGame QuantumComp RandomizerGate

variable {D : Finset Bytes}

/-- The occupancy charge per adversary query. -/
noncomputable def guardRate : ℝ := 5 / Fintype.card Digest

/-- The occupancy charge is nonnegative. -/
theorem guardRate_nonneg : 0 ≤ guardRate := by
  unfold guardRate
  positivity

private noncomputable def guardScore (n : ℕ) (ledger : List HashOutput) : ℝ :=
  coverageScore (overflowProbability bitsEquiv.symm n (servedDisclosures ledger))

private theorem guardScore_nonneg (n : ℕ) (ledger : List HashOutput) : 0 ≤ guardScore n ledger :=
  (coverageScore_mem_Icc (overflowProbability_mem_Icc ..)).1

/-- Counts of occupied cells are nonnegative. -/
theorem occupiedCount_nonneg (mask : Finset D) (db : Database D DigestBits) :
    0 ≤ occupiedCount mask db := by
  unfold occupiedCount
  positivity

/-- The budget consists of the backward overflow score, unsigned-frame
occupancy, and a reserve for the remaining direct queries. -/
noncomputable def guardBudget (r n : ℕ) (mask : Finset D) (ledger : List HashOutput) {A : QReg}
    (ρ : SubState (A × Database D DigestBits)) : ℝ≥0∞ :=
  (ENNReal.ofReal (guardScore n ledger) + ENNReal.ofReal guardRate * r) *
      ENNReal.ofReal ρ.matrix.trace.re +
    ENNReal.ofReal guardRate * QuantumRuntime.potential
      (occupancyFactor (Y := DigestBits) mask) ρ.matrix

private theorem guardBudget_eq {A : QReg} (r n : ℕ) (mask : Finset D)
    (ledger : List HashOutput) (ρ : SubState (A × Database D DigestBits)) :
    guardBudget r n mask ledger ρ = ENNReal.ofReal (databaseWeight
        (fun db => guardScore n ledger + guardRate * occupiedCount mask db) ρ.matrix) +
      (ENNReal.ofReal guardRate * r) * ENNReal.ofReal ρ.matrix.trace.re := by
  have split : databaseWeight (fun db => guardScore n ledger + guardRate * occupiedCount mask db)
      ρ.matrix = guardScore n ledger * ρ.matrix.trace.re +
        guardRate * databaseWeight (occupiedCount mask) ρ.matrix := by
    simp only [databaseWeight, Matrix.trace, Complex.re_sum, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc, Matrix.diag_apply]
  rw [split, ENNReal.ofReal_add (mul_nonneg (guardScore_nonneg ..) ρ.posSemidef.trace_re_nonneg)
    (mul_nonneg guardRate_nonneg
      (databaseWeight_nonneg _ (occupiedCount_nonneg mask) ρ.posSemidef)),
    ENNReal.ofReal_mul (guardScore_nonneg ..), ENNReal.ofReal_mul guardRate_nonneg,
    ofReal_databaseWeight_eq_potential _ (occupiedCount_nonneg mask)]
  unfold guardBudget occupancyFactor
  rw [add_mul, add_right_comm]

/-- The guard budget vanishes on the zero state. -/
theorem guardBudget_eq_zero_of_matrix_eq_zero {A : QReg} (r n : ℕ) (mask : Finset D)
    (ledger : List HashOutput) {ρ : SubState (A × Database D DigestBits)} (zero : ρ.matrix = 0) :
    guardBudget r n mask ledger ρ = 0 := by
  have occupancy : QuantumRuntime.potential (occupancyFactor (Y := DigestBits) mask)
      (0 : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ) = 0 := by
    unfold occupancyFactor
    rw [← ofReal_databaseWeight_eq_potential _ (occupiedCount_nonneg mask), databaseWeight_zero,
      ENNReal.ofReal_zero]
  simp [guardBudget, zero, occupancy]

/-- The guard budget does not grow when the horizon shrinks: the ideal overflow probability is
monotone in the number of remaining disclosures, and the score is monotone on `[0, 1]`. -/
theorem guardBudget_le_of_horizon_le {A : QReg} (r : ℕ) {n n' : ℕ} (hn : n' ≤ n)
    (mask : Finset D) (ledger : List HashOutput) (ρ : SubState (A × Database D DigestBits)) :
    guardBudget r n' mask ledger ρ ≤ guardBudget r n mask ledger ρ := by
  have score : guardScore n' ledger ≤ guardScore n ledger := by
    have mono : overflowProbability bitsEquiv.symm n' (servedDisclosures ledger) ≤
        overflowProbability bitsEquiv.symm n (servedDisclosures ledger) :=
      monotone_nat_of_le_succ (f := fun m => overflowProbability bitsEquiv.symm m
        (servedDisclosures ledger))
        (fun m => overflowProbability_le_succ bitsEquiv.symm m _) hn
    have lower := overflowProbability_mem_Icc bitsEquiv.symm n' (servedDisclosures ledger)
    have upper := overflowProbability_mem_Icc bitsEquiv.symm n (servedDisclosures ledger)
    unfold guardScore coverageScore
    nlinarith [lower.1, upper.2]
  unfold guardBudget
  gcongr

/-- A step that does not raise the trace and raises the masked occupancy by at most the incoming
trace spends one unit of the reserve. -/
theorem guardBudget_le_of_step {A U : QReg} (r n : ℕ) (mask : Finset D)
    (ledger : List HashOutput) (ρ : SubState (A × Database D DigestBits))
    (σ : SubState (U × Database D DigestBits))
    (trace : ENNReal.ofReal σ.matrix.trace.re ≤ ENNReal.ofReal ρ.matrix.trace.re)
    (occ : QuantumRuntime.potential (occupancyFactor (Y := DigestBits) mask) σ.matrix ≤
      QuantumRuntime.potential (occupancyFactor (Y := DigestBits) mask) ρ.matrix +
        ENNReal.ofReal ρ.matrix.trace.re) :
    guardBudget r n mask ledger σ ≤ guardBudget (r + 1) n mask ledger ρ := by
  unfold guardBudget
  refine (add_le_add (mul_le_mul_of_nonneg_left trace zero_le)
    (mul_le_mul_of_nonneg_left occ zero_le)).trans_eq ?_
  simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_mul]
  ac_rfl

/-- At a crossed guard the budget pays the trace of the first stopped state. -/
theorem trace_le_guardBudget {A : QReg} (r n : ℕ) (mask : Finset D) (ledger : List HashOutput)
    (hit : servedLoadGuard ledger = true) (ρ : SubState (A × Database D DigestBits)) :
    ENNReal.ofReal ρ.matrix.trace.re ≤ guardBudget r n mask ledger ρ := by
  classical
  have overflow : LoadOverflow (servedDisclosures ledger) := of_decide_eq_true hit
  have score : guardScore n ledger = 1 := by
    unfold guardScore
    rw [overflowProbability_of_overflow _ _ _ overflow]
    norm_num [coverageScore]
  unfold guardBudget
  rw [score, ENNReal.ofReal_one]
  exact (le_mul_of_one_le_left' (le_add_of_nonneg_right zero_le)).trans le_self_add

/-- Local instruments contract the guard budget when the ledger and cache
stay fixed. -/
theorem tsum_guardBudget_frame_le {A : QReg} {ι : Type} {U : ι → QReg}
    (step : DSubInstrument A ι (fun z => (U z).carrier))
    (r n : ℕ) (mask : Finset D) (ledger : List HashOutput)
    (ρ : SubState (A × Database D DigestBits)) :
    (∑' z, guardBudget r n mask ledger ((step.frame (Database D DigestBits)).post ρ z)) ≤
      guardBudget r n mask ledger ρ := by
  simp only [guardBudget, tsum_add, ENNReal.tsum_mul_left]
  apply add_le_add
  · gcongr
    exact tsum_ofReal_trace_post_le _ _
  · gcongr
    simpa only [DSubInstrument.matrix_post] using QuantumRuntime.tsum_potential_frame_le
      (occupancyFactor (Y := DigestBits) mask) step ρ.posSemidef

private theorem trace_and_occupancy_direct {B : ℕ}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
    (memo : Bytes → Digest) (ledger : List HashOutput) {A : QReg}
    (W : QReg) (ports : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × W)
    (mask : Finset D) (ρ : SubState (A × Database D DigestBits)) :
    let post := ((compressedRuntime D DigestBits).run₂ .instruments
      (coveragePort D inside setup memo (.inl ()) W ports ledger)).post ρ ()
    ENNReal.ofReal post.matrix.trace.re ≤ ENNReal.ofReal ρ.matrix.trace.re ∧
      QuantumRuntime.potential (occupancyFactor (Y := DigestBits) mask) post.matrix ≤
        QuantumRuntime.potential (occupancyFactor (Y := DigestBits) mask) ρ.matrix +
          ENNReal.ofReal ρ.matrix.trace.re := by
  let step := (compressedRuntime D DigestBits).run₂ .instruments
    (coveragePort D inside setup memo (.inl ()) W ports ledger)
  dsimp only
  erw [DSubInstrument.matrix_post]
  exact ⟨ENNReal.ofReal_le_ofReal (step.trace_re_branch_apply_le () ρ.posSemidef),
    occupancyPotential_coveragePort_direct_le D inside setup memo ledger W ports mask
      ρ.posSemidef⟩

/-- One direct port spends a unit of the reserve for masked occupancy. -/
theorem occupancyReserve_direct_le {B : ℕ}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
    (memo : Bytes → Digest) (ledger : List HashOutput) {A : QReg}
    (W : QReg) (ports : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × W)
    (r : ℕ) (mask : Finset D) (ρ : SubState (A × Database D DigestBits)) :
    let post := ((compressedRuntime D DigestBits).run₂ .instruments
      (coveragePort D inside setup memo (.inl ()) W ports ledger)).post ρ ()
    let factor := occupancyFactor (Y := DigestBits) mask
    QuantumRuntime.potential factor post.matrix + r * ENNReal.ofReal post.matrix.trace.re ≤
      QuantumRuntime.potential factor ρ.matrix + (r + 1) * ENNReal.ofReal ρ.matrix.trace.re := by
  intro post factor
  obtain ⟨trace, occ⟩ := trace_and_occupancy_direct inside setup memo ledger W ports mask ρ
  refine (add_le_add occ (mul_le_mul_of_nonneg_left trace zero_le)).trans_eq ?_
  simp only [add_mul, one_mul]
  ac_rfl

/-- A direct port spends one unit of reserve and leaves the guard budget
nonincreasing. -/
theorem guardBudget_direct_le {B : ℕ} (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (memo : Bytes → Digest) (ledger : List HashOutput) {A : QReg}
    (W : QReg) (ports : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × W)
    (r n : ℕ) (mask : Finset D) (ρ : SubState (A × Database D DigestBits)) :
    guardBudget r n mask ledger (((compressedRuntime D DigestBits).run₂ .instruments
      (coveragePort D inside setup memo (.inl ()) W ports ledger)).post ρ ()) ≤
      guardBudget (r + 1) n mask ledger ρ := by
  obtain ⟨trace, occ⟩ := trace_and_occupancy_direct inside setup memo ledger W ports mask ρ
  unfold guardBudget
  refine (add_le_add (mul_le_mul_of_nonneg_left trace zero_le)
    (mul_le_mul_of_nonneg_left occ zero_le)).trans_eq ?_
  simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_mul]
  ac_rfl

/-- Summing posts and averaging over a nonce preserves the incoming trace bound. -/
theorem withSigningNonce_tsum_post_trace_le {A : Type} [Fintype A] {ι : Type}
    {U : ι → Type} [∀ z, Fintype (U z)]
    (S : Finset Bytes) (cache : NonceCache) (frame : Option Bytes)
    (step : NonceCache → DSubInstrument A ι U) (ρ : SubState A) :
    (withSigningNonce S cache frame fun c => ∑' z,
      ENNReal.ofReal ((step c).post ρ z).matrix.trace.re) ≤
      ENNReal.ofReal ρ.matrix.trace.re :=
  (withSigningNonce_mono _ _ _ (fun c => tsum_ofReal_trace_post_le (step c) ρ)).trans
    (le_of_eq (withSigningNonce_const _ _ _ _))

/-- A fresh signing request contracts the guard budget after retiring its
entire nonce family, averaged over the actual replies and joint substates. -/
theorem withSigningNonce_guardBudget_fresh_le {B : ℕ}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup) {A : QReg}
    (request : Message) (W : QReg) (ports : A ≃ Unit × W)
    (cache : NonceCache) (ledger : List HashOutput) {f : Bytes} (valid : request.frame = some f)
    (addresses : ∀ x, Hashing.messageInput x setup.pk f ∈ D)
    (mask : Finset D) (counted : ∀ x, signingFamily setup.pk f addresses x ∈ mask)
    (S : Finset Bytes) (mem : f ∈ S) (absent : cache f = none)
    (r n : ℕ) (hn : n ≤ 2 ^ 64) (live : servedLoadGuard ledger = false)
    (ρ : SubState (A × Database D DigestBits)) :
    (withSigningNonce S cache (some f) fun c => ∑' z,
      let step := (compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup c.installed (.inr request) W ports ledger)
      guardBudget r n (mask \ Finset.univ.map (signingFamily setup.pk f addresses))
        (referenceLedger (QuantumGame.Address B) (.inr request) z ledger) (step.post ρ z)) ≤
      guardBudget r (n + 1) mask ledger ρ := by
  classical
  let retired := mask \ Finset.univ.map (signingFamily setup.pk f addresses)
  let core := fun (y : DigestBits) (db : Database D DigestBits) =>
    coverageScore (overflowProbability bitsEquiv.symm n
      (disclose (servedDisclosures ledger) (MessageDigest.parse (bitsEquiv.symm y)))) +
      guardRate * occupiedCount retired db
  let P (c : NonceCache) := (compressedRuntime D DigestBits).run₂ .instruments
    (coveragePort D inside setup c.installed (.inr request) W ports ledger)
  have pointwise (c : NonceCache) (z : SigningResult) :
      guardBudget r n retired (referenceLedger (QuantumGame.Address B) (.inr request) z ledger)
          ((P c).post ρ z) =
        ENNReal.ofReal (databaseWeight (signingDigestScore (fun _ => core) (c.installed f) z)
          ((P c).post ρ z).matrix) +
          (ENNReal.ofReal guardRate * r) * ENNReal.ofReal ((P c).post ρ z).matrix.trace.re := by
    rw [guardBudget_eq]
    congr 1
    rcases hz : z.1 with _ | ⟨nonce, word⟩
    · have gone : ((P c).post ρ z).matrix = 0 := by
        by_contra hnz
        have live' := hnz
        erw [DSubInstrument.matrix_post, run₂_coveragePort_sign_branch] at live'
        obtain ⟨word, shape⟩ := coverageSign_reply_of_ne_zero setup c.installed request valid
          (addresses (c.installed f)) z live'
        simp [shape, signingReply] at hz
      rw [gone]
      simp only [databaseWeight, Matrix.zero_apply, Complex.zero_re, mul_zero,
        Finset.sum_const_zero]
    · change ENNReal.ofReal (databaseWeight (fun db => guardScore n
        (serveSigningDigest ledger z.1) + guardRate * occupiedCount retired db)
          ((P c).post ρ z).matrix) = _
      unfold signingDigestScore
      simp only [hz, serveSigningDigest, servedDisclosures_append, guardScore,
        Option.elim_some, core, Equiv.symm_apply_apply]
  change (withSigningNonce S cache (some f) fun c => ∑' z : SigningResult,
    guardBudget r n retired (referenceLedger (QuantumGame.Address B) (.inr request) z ledger)
        ((P c).post ρ z)) ≤ _
  simp_rw [pointwise, tsum_add, ENNReal.tsum_mul_left]
  rw [withSigningNonce_add, guardBudget_eq]
  apply add_le_add
  · exact (signingPortWeight_fresh_bounds inside setup request W ports cache ledger valid addresses
      ∅ mask counted S mem absent n hn live 2 ρ).2.2
  · refine (withSigningNonce_mono _ _ _ (fun c => mul_le_mul_of_nonneg_left
      (tsum_ofReal_trace_post_le (P c) ρ) zero_le)).trans ?_
    exact le_of_eq (withSigningNonce_const _ _ _ _)

/-- A relabelled post with unchanged parsed disclosures preserves the guard
budget bound for the current cache and remaining resources. -/
theorem guardBudget_relabel_le {A U : QReg} (ports : A ≃ U)
    (r n : ℕ) (mask : Finset D) (ledger ledger' : List HashOutput)
    (same : servedDisclosures ledger' = servedDisclosures ledger)
    (ρ : SubState (A × Database D DigestBits)) :
    guardBudget r n mask ledger'
        (((SubInstrument.relabel ports).frame (Database D DigestBits)).post ρ ()) ≤
      guardBudget r n mask ledger ρ := by
  have eq : guardScore n ledger' = guardScore n ledger := by
    simp only [guardScore, same]
  unfold guardBudget
  rw [eq]
  simpa [guardBudget, tsum_fintype] using
    tsum_guardBudget_frame_le (SubInstrument.relabel ports) r n mask ledger ρ

/-- A diagonal weight that vanishes on the empty database has zero initial potential. -/
theorem databasePotential_init_eq_zero {A : QReg} (w : Database D DigestBits → ℝ)
    (nonneg : ∀ db, 0 ≤ w db) (empty : w Database.empty = 0) (ρ : SubState A) :
    QuantumRuntime.potential (diagonal fun db => (√(w db) : ℂ))
      (ρ.prod (compressedRuntime D DigestBits).init).matrix = 0 := by
  classical
  rw [← ofReal_databaseWeight_eq_potential _ nonneg]
  have init : (compressedRuntime D DigestBits).init =
      SubState.basis Database.empty := rfl
  rw [init, SubState.matrix_prod]
  unfold databaseWeight
  rw [← ENNReal.ofReal_zero]
  congr 1
  apply Finset.sum_eq_zero
  rintro ⟨a, db⟩ _
  by_cases h : db = (Database.empty : Database D DigestBits)
  · subst db
    simp [empty]
  · simp [SubState.matrix_basis, Ne.symm h]

/-- The empty initial database carries no masked occupancy. -/
theorem occupancyPotential_init_eq_zero {A : QReg} (mask : Finset D) (ρ : SubState A) :
    QuantumRuntime.potential (occupancyFactor (Y := DigestBits) mask)
      (ρ.prod (compressedRuntime D DigestBits).init).matrix = 0 := by
  unfold occupancyFactor
  apply databasePotential_init_eq_zero _ (occupiedCount_nonneg mask)
  simp [occupiedCount, Database.empty]

/-- At initialization the occupancy reserve is the only correction to twice
the ideal overflow bound. -/
theorem guardBudget_init_le {A : QReg} (r n : ℕ) (hn : n ≤ 2 ^ 64) (mask : Finset D)
    (ρ : SubState A) :
    guardBudget r n mask [] (ρ.prod (compressedRuntime D DigestBits).init) ≤
      (2 : ℝ≥0∞) / 2 ^ 60 + 5 * r / 2 ^ 128 := by
  have act : guardScore n [] ≤ 2 / 2 ^ 60 := by
    unfold guardScore
    rw [servedDisclosures_empty]
    have h := overflowProbability_empty_lt bitsEquiv.symm n hn
    have hnonneg := (overflowProbability_mem_Icc bitsEquiv.symm n (fun _ _ => ∅)).1
    unfold coverageScore
    nlinarith
  have t : ENNReal.ofReal (ρ.prod (compressedRuntime D DigestBits).init).matrix.trace.re ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (ρ.prod (compressedRuntime D DigestBits).init).trace_re_le_one
  unfold guardBudget
  rw [occupancyPotential_init_eq_zero, mul_zero, add_zero]
  refine (mul_le_of_le_one_right' t).trans (add_le_add (ENNReal.ofReal_le_ofReal act) le_rfl)
    |>.trans_eq ?_
  rw [guardRate, show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have cast (m k : ℕ) :
      ENNReal.ofReal ((m : ℝ) / 2 ^ k) = (m : ℝ≥0∞) / 2 ^ k := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [show ENNReal.ofReal (2 / 2 ^ 60) = 2 / 2 ^ 60 from cast 2 60,
    show ENNReal.ofReal (5 / 2 ^ 128) = 5 / 2 ^ 128 from cast 5 128]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

/-- The guard budget applies to the same deferred run as the live coverage budget. -/
noncomputable def guardContinuationBudget {B : ℕ} (inside : ∀ x : QuantumGame.Address B,
    x.bytes ∈ D) (setup : Setup) {S : Finset Bytes} (scope : SigningScope D setup.pk S) :
    DeferredBudget inside setup scope where
  value := fun _ r n c ledger ρ => guardBudget r n (scope.unsigned c) ledger ρ
  local_le := fun o r n c ledger ρ => tsum_guardBudget_frame_le
    (LocalSig.Interp.instruments o) r n (scope.unsigned c) ledger ρ
  direct_le := fun W e r n c ledger ρ _ _ =>
    guardBudget_direct_le inside setup c.installed ledger W e r n (scope.unsigned c) ρ
  relabel_le := fun W e r n c ledger ledger' ρ same =>
    guardBudget_relabel_le (U := QReg.of (Unit × W)) e r n (scope.unsigned c) ledger ledger' same ρ
  fresh_le := by
    intro A m W e r n c ledger ρ f valid absent cap live
    have mem := scope.tape f.property
    have step := withSigningNonce_guardBudget_fresh_le inside setup m W e c ledger valid
      (scope.raw f.val f.property) (scope.unsigned c) (scope.signingFamily_mem_unsigned c f absent)
      S mem absent r n (by omega) live ρ
    rw [withSigningNonce_fresh mem absent] at step ⊢
    simpa only [scope.unsigned_update, deferredPortPost] using step

private theorem deferredHistoryValid_true {B : ℕ} {Z : QReg → Type} {A : QReg}
    (setup : Setup)
    (p : QuantumComp LocalSig.instruments (referenceSpec (QuantumGame.Address B)) Z A)
    (cache : NonceCache) : DeferredHistoryValid setup (fun _ _ _ => True) p cache := by
  induction p using QuantumComp.inductionOn generalizing cache with
  | pure _ _ => trivial
  | primBind _ _ _ ih => exact fun b _ => ih b cache
  | queryBind _ _ _ _ _ ih => exact fun b _ => ih b _

/-- The signing scope induced by the source adversary in its stock forgery domain. -/
@[expose]
noncomputable def wireSigningScope {B : ℕ} {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (pk : PublicKey) :
    SigningScope (closeRandomizerDomain (forgeryFrameDomain a)) pk
      (suffixDomain (forgeryFrameDomain a)) where
  frames := referenceSigningFrames a
  tape := by
    intro frame hf
    unfold suffixDomain
    exact Finset.image_subset_image (signingFrameDomain_subset_forgeryFrameDomain a)
      (mem_suffixDomain_of_mem_referenceSigningFrames a hf)
  raw := fun _ hf nonce => subset_closeRandomizerDomain (forgeryFrameDomain a)
    (messageInput_mem_forgeryFrameDomain_of_signingFrame a hf nonce pk)

/-- The scope covers every signing frame of the compiled wire program. -/
theorem wireSigningScope_cover {B : ℕ} {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (pk : PublicKey) :
    SigningFrameSupport (wireSigningScope a pk).frames
      (wireProgram (a.main (Bridge.pkMap pk)) []) := by
  unfold wireSigningScope referenceSigningFrames
  exact (exists_frameCover a).choose_spec pk

/-- The actual first-load-guard trace is at most twice the ideal overflow bound
plus the occupancy reserve spent on direct queries. -/
theorem deferredWireGuardMass_le {B : ℕ} {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (setup : Setup)
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    let F := forgeryFrameDomain a
    let D := closeRandomizerDomain F
    let inside := fun x => subset_closeRandomizerDomain F (Address.mem_forgeryFrameDomain a x)
    deferredWireGuardMass D inside setup (suffixDomain F) a ≤
      (2 : ℝ≥0∞) / 2 ^ 60 + 5 * q / 2 ^ 128 := by
  intro F D inside
  classical
  let S := suffixDomain F
  let scope : SigningScope D setup.pk S := wireSigningScope a setup.pk
  let p := wireProgram (a.main (Bridge.pkMap setup.pk)) []
  refine le_trans (b := guardBudget (A := QReg.of (Workspace B E))
      q s (scope.unsigned (fun _ => none)) []
      (a.initial.prod (compressedRuntime D DigestBits).init))
    ?_ (guardBudget_init_le (A := QReg.of (Workspace B E)) q s hs _ a.initial)
  exact stoppedDeferredMemoRun_le_of_budget inside setup scope
    (A := QReg.of (Workspace B E))
    (Z := QuantumComp₂.Leaf (QReg.of (Workspace B E)) (Game.Forgery × Game.SigningLog))
    (guardContinuationBudget inside setup scope) (fun _ _ _ => True)
    (fun _ σ => ENNReal.ofReal σ.matrix.trace.re) (fun _ _ _ _ => 0)
    (fun _ _ => le_rfl) (fun _ _ _ _ => zero_le)
    (fun _ r n c h ρ hit => trace_le_guardBudget r n (scope.unsigned c) h hit ρ)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => zero_le)
    (p := p) (wireSigningScope_cover a setup.pk) (r := q) (s := s) (n := s)
    (wireProgram_queryBound _ [] (cap _)) (wireProgram_signingBound _ [] (cap _))
    le_rfl hs (c := fun _ => none) (h := []) (recordedSigningHistory_init D setup
      (A := QReg.of (Workspace B E)) a.initial) (deferredHistoryValid_true setup p _)

end SLHDSA.SHAKE128s.CanonicalOverlay
