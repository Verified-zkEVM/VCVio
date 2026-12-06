/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.SigningState
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.History
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LoadGuard
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.SigningState
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.History
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LoadGuard
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Load
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Occupancy
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo

/-!
# Diagonal scores across a stock signing request

Averaging a score over the fresh nonce and all replies of the compiled signing
port equals the basis-read expectation. The register relabelling before the read
preserves the incoming database weight.
-/

public section

open Quantum Matrix OracleComp OracleSpec
open scoped BigOperators ComplexOrder ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay
open AdaptiveFors QuantumGame ForsCoverage

/-- All raw digest addresses available to a signing request at one frame,
indexed injectively by the full nonce. -/
def signingFamily {D : Finset Bytes} (pk : PublicKey) (frame : Bytes)
    (inside : ∀ r, Hashing.messageInput r pk frame ∈ D) : Digest ↪ D where
  toFun r := ⟨_, inside r⟩
  inj' _ _ eq := (Hashing.messageInput_injective (congrArg Subtype.val eq)).1

/-- Injective signing result built from the full measured digest and the installed nonce. -/
noncomputable def digestSigningReply (setup : Setup) (r : Digest) : DigestBits ↪ SigningResult where
  toFun y := (some (r, bitsEquiv.symm y), assembleSignature setup (some (r, bitsEquiv.symm y)))
  inj' _ _ eq := bitsEquiv.symm.injective
    (Prod.mk.inj (Option.some.inj (Prod.mk.inj eq).1)).2

private theorem signing_branch (D : Finset Bytes) (setup : Setup) (memo : Bytes → Digest)
    (A : QReg) (m : Message) {f : Bytes} (valid : m.frame = some f)
    (addr : Hashing.messageInput (memo f) setup.pk f ∈ D) (y : DigestBits)
    (ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ) :
    ((compressedRuntime D DigestBits).run₂ .instruments (coverageSign D A setup memo m)).branch
        (digestSigningReply setup (memo f) y) ρ =
      ((compressedRuntime D DigestBits).run₂ .instruments (QComp.callBasis () A
        ((⟨_, addr⟩ : D), 0) (fun p _ => p.2))).branch y ρ := by
  classical
  simp only [coverageSign, valid, coverageRead, dite_eq_left addr, QuantumRuntime.run₂_bind,
    QuantumRuntime.run₂_pure, SubInstrument.bind, DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single y]
  · erw [SubInstrument.branch_pure_self, LinearMap.id_apply]
  · intro i hi
    erw [SubInstrument.branch_pure_of_ne (show digestSigningReply setup (memo f) y ≠
        digestSigningReply setup (memo f) i from
      fun h => hi ((digestSigningReply setup (memo f)).injective h.symm)), LinearMap.zero_apply]

private theorem tsum_replies {I O : Type} [Fintype I] (out : I ↪ O) (v : O → ℝ)
    (supported : ∀ z, v z ≠ 0 → z ∈ Set.range out) : ∑' z, v z = ∑ y, v (out y) := by
  rw [tsum_eq_sum (s := Finset.univ.map out) (fun z hz => by
    by_contra hv
    obtain ⟨i, rfl⟩ := supported z hv
    exact hz (Finset.mem_map_of_mem out (Finset.mem_univ i))), Finset.sum_map]

private theorem weight_zero {W : QReg} {D : Finset Bytes} (w : Database D DigestBits → ℝ) :
    databaseWeight (W := W) w 0 = 0 := by
  unfold databaseWeight
  exact Finset.sum_eq_zero fun j _ => mul_zero _

private theorem summable_replies {I O : Type} [Finite I] (out : I ↪ O) (v : O → ℝ)
    (supported : ∀ z, v z ≠ 0 → z ∈ Set.range out) : Summable v := by
  classical
  let := Fintype.ofFinite I
  apply summable_of_ne_finset_zero (s := Finset.univ.map out)
  intro z hz
  by_contra hv
  obtain ⟨i, rfl⟩ := supported z hv
  exact hz (Finset.mem_map_of_mem out (Finset.mem_univ i))

variable {B : ℕ} {D : Finset Bytes} (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) {A : QReg} (m : Message) (W : QReg) (e : A ≃ Unit × W)
  (cache : NonceCache) (ledger : List HashOutput) {f : Bytes} (valid : m.frame = some f)
  (addresses : ∀ r, Hashing.messageInput r setup.pk f ∈ D)

/-- Real diagonal weight summed over every actual reply, averaged over a fresh
uniform nonce installed at the requested frame before running the port. -/
noncomputable def signingPortWeight (f : Bytes)
    (score : Digest → SigningResult → Database D DigestBits → ℝ)
    (ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ) : ℝ :=
  𝔼 r, ∑' z, databaseWeight (score r z) (((compressedRuntime D DigestBits).run₂ .instruments
    (coveragePort D inside setup (NonceCache.installed (Function.update cache f (some r)))
      (.inr m) W e ledger)).branch z ρ)

include valid in
/-- Exact transport of a stock signing-port score to its compressed basis read,
including the workspace preparation and all zero-mass outcomes. -/
theorem signingPortWeight_eq_freshReadWeight
    (score : Digest → SigningResult → Database D DigestBits → ℝ)
    (ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ) :
    signingPortWeight inside setup m W e cache ledger f score ρ =
      freshReadWeight (W := QReg.of (Unit × W)) (signingFamily setup.pk f addresses)
        (fun r y => score r (digestSigningReply setup r y))
        (((SubInstrument.relabel e).frame (Database D DigestBits)).branch () ρ) := by
  classical
  unfold signingPortWeight freshReadWeight
  apply Finset.expect_congr rfl
  intro r _
  let memo := NonceCache.installed (Function.update cache f (some r))
  have value : memo f = r := by simp [memo, NonceCache.installed]
  have addr : Hashing.messageInput (memo f) setup.pk f ∈ D := value ▸ addresses r
  let σ := ((SubInstrument.relabel e).frame (Database D DigestBits)).branch () ρ
  let P := (compressedRuntime D DigestBits).run₂ .instruments
    (coverageSign D (QReg.of (Unit × W)) setup memo m)
  let out := digestSigningReply setup (memo f)
  trans ∑' z, databaseWeight (score r z) (P.branch z σ)
  · exact tsum_congr fun z => congrArg (databaseWeight (score r z))
      (run₂_coveragePort_sign_branch D inside setup memo m W e ledger z ρ)
  rw [tsum_replies out _ (fun z hz => by
    have live : P.branch z σ ≠ 0 := fun h => hz (by simp [h, databaseWeight])
    obtain ⟨word, heq⟩ := coverageSign_reply_of_ne_zero setup memo m valid addr z live
    refine ⟨bitsEquiv word, ?_⟩
    exact (congrArg (signingReply setup (memo f))
      (bitsEquiv.symm_apply_apply word)).trans heq.symm)]
  apply Finset.sum_congr rfl
  intro y _
  change databaseWeight _ (((compressedRuntime D DigestBits).run₂ .instruments
    (coverageSign D (QReg.of (Unit × W)) setup memo m)).branch
      (digestSigningReply setup (memo f) y) σ) = _
  rw [signing_branch D setup memo _ m valid addr]
  have eqx : (⟨_, addr⟩ : D) = signingFamily setup.pk f addresses r :=
    Subtype.ext (congrArg (fun n => Hashing.messageInput n setup.pk f) value)
  dsimp only [out]
  rw [eqx, value]

/-- The branch score used by the deferred interpreter at a signing request.
The continuation sees the actual updated cache, reply and joint post. -/
noncomputable def deferredSigningWeight (S : Finset Bytes) (f : Bytes)
    (score : Digest → SigningResult → Database D DigestBits → ℝ)
    (ρ : SubState (A × Database D DigestBits)) : ℝ≥0∞ :=
  withSigningNonce S cache (some f) fun c =>
    ∑' result, ENNReal.ofReal (databaseWeight (score (c.installed f) result)
      (((compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup c.installed (.inr m) W e ledger)).post ρ result).matrix)

include valid addresses in
/-- On a fresh in-domain frame the deferred cache transition sums precisely the
unnormalized branch scores of the uniformly randomized signing instrument. -/
theorem deferredSigningWeight_fresh (S : Finset Bytes) (mem : f ∈ S) (absent : cache f = none)
    (score : Digest → SigningResult → Database D DigestBits → ℝ)
    (nonneg : ∀ r z db, 0 ≤ score r z db) (ρ : SubState (A × Database D DigestBits)) :
    deferredSigningWeight inside setup m W e cache ledger S f score ρ =
      ENNReal.ofReal (signingPortWeight inside setup m W e cache ledger f score ρ.matrix) := by
  classical
  rw [deferredSigningWeight, withSigningNonce_fresh mem absent, signingPortWeight,
    Fintype.expect_eq_sum_div_card, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, tsum_fintype]
  let memo r := NonceCache.installed (Function.update cache f (some r))
  let P r := (compressedRuntime D DigestBits).run₂ .instruments
    (coveragePort D inside setup (memo r) (.inr m) W e ledger)
  let g r z := databaseWeight (score r z) ((P r).branch z ρ.matrix)
  have hn r z : 0 ≤ g r z := databaseWeight_nonneg _ (nonneg r z)
    ((P r).posSemidef_branch_apply z ρ.posSemidef)
  have finite (r : Digest) : Summable (g r) := by
    apply summable_replies (digestSigningReply setup (memo r f))
    intro z hz
    have ha : Hashing.messageInput (memo r f) setup.pk f ∈ D := addresses _
    have live : (P r).branch z ρ.matrix ≠ 0 := by
      intro zero
      apply hz
      change databaseWeight (score r z) ((P r).branch z ρ.matrix) = 0
      rw [zero]
      exact weight_zero (W := QReg.of (Unit × W)) (score r z)
    rw [show (P r).branch z ρ.matrix = _ from
      run₂_coveragePort_sign_branch D inside setup (memo r) m W e ledger z ρ.matrix] at live
    obtain ⟨word, eq⟩ := coverageSign_reply_of_ne_zero setup (memo r) m valid ha z live
    refine ⟨bitsEquiv word, ?_⟩
    exact (congrArg (signingReply setup (memo r f)) (bitsEquiv.symm_apply_apply word)).trans eq.symm
  change _ = ENNReal.ofReal (∑ r, ∑' z, g r z) / (Fintype.card Digest : ℝ≥0∞)
  rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => tsum_nonneg (hn r)), div_eq_mul_inv,
    mul_comm (∑ _, _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  congr 1
  have value : memo r f = r := by simp [memo, NonceCache.installed]
  change (∑' z, ENNReal.ofReal (databaseWeight (score (memo r f) z) ((P r).post ρ z).matrix)) = _
  rw [value]
  exact (ENNReal.ofReal_tsum_of_nonneg (hn r) (finite r)).symm

/-- Score the installed nonce and full measured digest carried by a signing result. -/
noncomputable def signingDigestScore
    (w : Digest → DigestBits → Database D DigestBits → ℝ)
    (r : Digest) (result : SigningResult) (db : Database D DigestBits) : ℝ :=
  result.1.elim 0 fun answer => w r (bitsEquiv answer.2) db

private theorem weight_relabel (w : Database D DigestBits → ℝ)
    (ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ) :
    databaseWeight (W := QReg.of (Unit × W)) w
      (((SubInstrument.relabel e).frame (Database D DigestBits)).branch () ρ) =
        databaseWeight w ρ := by
  classical
  rw [SubInstrument.frame_relabel, SubInstrument.relabel_branch_apply]
  unfold databaseWeight
  let g := e.prodCongr (Equiv.refl (Database D DigestBits))
  exact g.symm.sum_comp (fun j => w j.2 * (ρ j j).re)

include valid in
/-- An inequality for all mixed inputs of the basis read applies to the source signing
port on the original incoming state, for every register layout. -/
theorem signingPortWeight_le_of_freshReadWeight
    (w : Digest → DigestBits → Database D DigestBits → ℝ) (prior : Database D DigestBits → ℝ)
    (bound : ∀ σ : Matrix ((Unit × W) × Database D DigestBits)
        ((Unit × W) × Database D DigestBits) ℂ,
      σ.PosSemidef →
      freshReadWeight (W := QReg.of (Unit × W)) (signingFamily setup.pk f addresses) w σ ≤
        databaseWeight (W := QReg.of (Unit × W)) prior σ)
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (positive : ρ.PosSemidef) :
    signingPortWeight inside setup m W e cache ledger f (signingDigestScore w) ρ ≤
      databaseWeight prior ρ := by
  rw [signingPortWeight_eq_freshReadWeight inside setup m W e cache ledger valid addresses]
  have decode : (fun r y => signingDigestScore w r (digestSigningReply setup r y)) = w := by
    funext r y db
    exact congrArg (fun z => w r z db) (bitsEquiv.apply_symm_apply y)
  rw [decode]
  have h := ((SubInstrument.relabel e).frame (Database D DigestBits)).posSemidef_branch_apply
    () positive
  exact (bound _ h).trans_eq (weight_relabel W e prior ρ)

include valid in
private theorem deferredSigningWeight_le_of_freshReadWeight (mask : Finset D)
    (S : Finset Bytes) (mem : f ∈ S) (absent : cache f = none)
    (ρ : SubState (A × Database D DigestBits)) (k : ℝ)
    (after : Digest → DigestBits → Database D DigestBits → ℝ)
    (before : Database D DigestBits → ℝ) (hk : 0 ≤ k) (ha : ∀ r y db, 0 ≤ after r y db)
    (bound : ∀ σ : Matrix ((Unit × W) × Database D DigestBits)
        ((Unit × W) × Database D DigestBits) ℂ, σ.PosSemidef →
      freshReadWeight (W := QReg.of (Unit × W)) (signingFamily setup.pk f addresses)
        (fun r y db => after r y db + k * occupiedCount
          (mask \ Finset.univ.map (signingFamily setup.pk f addresses)) db) σ ≤
        databaseWeight (W := QReg.of (Unit × W))
          (fun db => before db + k * occupiedCount mask db) σ) :
    deferredSigningWeight inside setup m W e cache ledger S f (signingDigestScore
      (fun r y db => after r y db + k * occupiedCount
        (mask \ Finset.univ.map (signingFamily setup.pk f addresses)) db)) ρ ≤
      ENNReal.ofReal (databaseWeight (fun db => before db + k * occupiedCount mask db)
        ρ.matrix) := by
  let addr := signingFamily setup.pk f addresses
  let w := fun r y db => after r y db + k * occupiedCount (mask \ Finset.univ.map addr) db
  have hw r z db : 0 ≤ signingDigestScore w r z db := by
    cases hz : z.1 with
    | none => simp [signingDigestScore, hz]
    | some pair =>
      simp only [signingDigestScore, hz, Option.elim_some]
      exact add_nonneg (ha ..) (mul_nonneg hk (by unfold occupiedCount; positivity))
  rw [deferredSigningWeight_fresh inside setup m W e cache ledger valid addresses S mem absent
    (signingDigestScore w) hw ρ]
  exact ENNReal.ofReal_le_ofReal (signingPortWeight_le_of_freshReadWeight inside setup m W e
    cache ledger valid addresses w _ bound ρ.posSemidef)

include valid in
/-- The stock fresh signing port contracts the candidate, scaled-mean and overflow
budgets on the same incoming joint state. Crossing the load guard keeps the full
overflow score on that answer. -/
theorem signingPortWeight_fresh_bounds (eligible mask : Finset D)
    (counted : ∀ r, signingFamily setup.pk f addresses r ∈ mask)
    (S : Finset Bytes) (mem : f ∈ S) (absent : cache f = none)
    (n : ℕ) (hn : n ≤ 2 ^ 64) (live : servedLoadGuard ledger = false) (τ : ℝ)
    (ρ : SubState (A × Database D DigestBits)) :
    let d := servedDisclosures ledger
    let b := (1 : ℝ) / 2 ^ 91
    let addr := signingFamily setup.pk f addresses
    let parse := fun y : DigestBits => MessageDigest.parse (bitsEquiv.symm y)
    let q := 5 / (Fintype.card Digest : ℝ)
    let contracts := fun (k : ℝ) (after : Digest → DigestBits → Database D DigestBits → ℝ)
        (before : Database D DigestBits → ℝ) =>
      deferredSigningWeight inside setup m W e cache ledger S f (signingDigestScore
        (fun r y db => after r y db + k * occupiedCount (mask \ Finset.univ.map addr) db)) ρ ≤
        ENNReal.ofReal (databaseWeight (fun db => before db + k * occupiedCount mask db) ρ.matrix)
    contracts q (fun r y =>
      databaseScore parse τ n (disclose d (parse y)) (eligible.erase (addr r)))
        (databaseScore parse τ (n + 1) d eligible) ∧
      contracts (5 * b / Fintype.card Digest)
        (fun _ y _ => scaledCoverageScore b (meanCandidatePotential parse n (disclose d (parse y))))
        (fun _ => scaledCoverageScore b (meanCandidatePotential parse (n + 1) d)) ∧
      contracts q (fun _ y _ => coverageScore (overflowProbability bitsEquiv.symm n
        (disclose d (parse y)))) (fun _ => coverageScore (overflowProbability bitsEquiv.symm
          (n + 1) d)) := by
  intro d b addr parse q contracts
  have hb : 0 < b := by norm_num [b]
  have hcap : ∀ y, meanCandidatePotential parse n (disclose d (parse y)) ≤ b :=
    fun y => meanCandidatePotential_disclose_le bitsEquiv.symm n hn d
      ((not_loadOverflow_iff d).mp (by simpa [servedLoadGuard, d] using live)) (parse y)
  have lift := deferredSigningWeight_le_of_freshReadWeight inside setup m W e cache ledger
    valid addresses mask S mem absent ρ
  have hq : 0 ≤ q := by positivity
  refine ⟨lift _ _ _ hq (fun _ _ _ => (coverageScore_mem_Icc (unionProbability_mem_Icc ..)).1)
      (fun _ h => freshReadWeight_coverage_le parse τ n d eligible mask addr counted h), ?_, ?_⟩
  · apply lift _ _ _ (by positivity) _ (fun _ h =>
      freshReadWeight_mean_le parse n d b hb hcap mask addr counted h)
    intro r y db
    have h := meanCandidatePotential_nonneg parse n (disclose d (parse y))
    exact h.trans (scaledCoverageScore_bounds _ _ hb ⟨h, hcap y⟩).1
  · exact lift _ _ _ hq (fun _ _ _ => (coverageScore_mem_Icc (overflowProbability_mem_Icc ..)).1)
      (fun _ h => freshReadWeight_overflow_le bitsEquiv.symm n d mask addr counted h)

include valid in
/-- The stock fresh signing port contracts the joint `κ`-candidate budget and the scaled
`κ`-mean budget on the same incoming joint state, at the occupied-mass reserve
`kappaReserve κ`. -/
theorem signingPortWeight_fresh_kappa_bounds {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1)
    (eligible mask : Finset D)
    (counted : ∀ r, signingFamily setup.pk f addresses r ∈ mask)
    (S : Finset Bytes) (mem : f ∈ S) (absent : cache f = none)
    (n : ℕ) (hn : n ≤ 2 ^ 64) (live : servedLoadGuard ledger = false) (τ : ℝ)
    (ρ : SubState (A × Database D DigestBits)) :
    let d := servedDisclosures ledger
    let b := (1 : ℝ) / 2 ^ 91
    let addr := signingFamily setup.pk f addresses
    let parse := fun y : DigestBits => MessageDigest.parse (bitsEquiv.symm y)
    let q := kappaReserve κ / (Fintype.card Digest : ℝ)
    let contracts := fun (k : ℝ) (after : Digest → DigestBits → Database D DigestBits → ℝ)
        (before : Database D DigestBits → ℝ) =>
      deferredSigningWeight inside setup m W e cache ledger S f (signingDigestScore
        (fun r y db => after r y db + k * occupiedCount (mask \ Finset.univ.map addr) db)) ρ ≤
        ENNReal.ofReal (databaseWeight (fun db => before db + k * occupiedCount mask db) ρ.matrix)
    contracts q (fun r y =>
      kappaDatabaseScore κ parse τ n (disclose d (parse y)) (eligible.erase (addr r)))
        (kappaDatabaseScore κ parse τ (n + 1) d eligible) ∧
      contracts (kappaReserve κ * b / Fintype.card Digest)
        (fun _ y _ =>
          scaledKappaScore κ b (meanCandidatePotential parse n (disclose d (parse y))))
        (fun _ => scaledKappaScore κ b (meanCandidatePotential parse (n + 1) d)) := by
  intro d b addr parse q contracts
  have hb : 0 < b := by norm_num [b]
  have hcap : ∀ y, meanCandidatePotential parse n (disclose d (parse y)) ≤ b :=
    fun y => meanCandidatePotential_disclose_le bitsEquiv.symm n hn d
      ((not_loadOverflow_iff d).mp (by simpa [servedLoadGuard, d] using live)) (parse y)
  have hreserve := kappaReserve_nonneg hκ.1
  have lift := deferredSigningWeight_le_of_freshReadWeight inside setup m W e cache ledger
    valid addresses mask S mem absent ρ
  refine ⟨lift _ _ _ (by positivity)
      (fun _ _ _ => (kappaDatabaseScore_mem_Icc ⟨hκ.1.le, hκ.2⟩ ..).1)
      (fun _ h => freshReadWeight_kappaCoverage_le hκ parse τ n d eligible mask addr counted h),
    ?_⟩
  apply lift _ _ _ (by positivity) _ (fun _ h =>
    freshReadWeight_kappaMean_le hκ parse n d b hb hcap mask addr counted h)
  intro r y db
  have h := meanCandidatePotential_nonneg parse n (disclose d (parse y))
  exact h.trans (scaledKappaScore_bounds hκ.1.le _ _ hb ⟨h, hcap y⟩).1

private theorem crossing_weight {U : QReg} (n : ℕ) (mask : Finset D) (q : ℝ) (hq : 0 ≤ q)
    (z : SigningResult) (r : Digest) (post : SubState (U × Database D DigestBits))
    (live : servedLoadGuard ledger = false)
    (crossed : servedLoadGuard (serveSigningDigest ledger z.1) = true) :
    post.matrix.trace.re ≤ databaseWeight (signingDigestScore (fun _ y db =>
      coverageScore (overflowProbability bitsEquiv.symm n
        (disclose (servedDisclosures ledger) (MessageDigest.parse (bitsEquiv.symm y)))) +
        q * occupiedCount mask db) r z) post.matrix := by
  rcases z with ⟨_ | ⟨nonce, word⟩, bytes⟩
  · simp [serveSigningDigest, live] at crossed
  · have hit : LoadOverflow (disclose (servedDisclosures ledger) (MessageDigest.parse word)) := by
      rw [← servedDisclosures_append]
      classical
      exact of_decide_eq_true crossed
    change post.matrix.trace.re ≤ databaseWeight (fun db => coverageScore
      (overflowProbability bitsEquiv.symm n (disclose (servedDisclosures ledger)
        (MessageDigest.parse (bitsEquiv.symm (bitsEquiv word))))) + q * occupiedCount mask db)
        post.matrix
    rw [Equiv.symm_apply_apply, overflowProbability_of_overflow _ _ _ hit,
      show coverageScore 1 = 1 by norm_num [coverageScore]]
    calc
      _ = databaseWeight (W := U) (fun _ => 1) post.matrix := by
        rw [databaseWeight_const, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hq (by unfold occupiedCount; positivity)))
        (Complex.nonneg_iff.mp (post.posSemidef.diag_nonneg (i := j))).1

include valid in
/-- The trace of fresh signing branches that first reach the load guard is paid
together with the successor budget on branches that stay live. The incoming
overflow budget pays the sum before the adversary's continuation runs. -/
theorem stoppedOverflow_freshSigning_le (mask : Finset D)
    (counted : ∀ r, signingFamily setup.pk f addresses r ∈ mask)
    (S : Finset Bytes) (mem : f ∈ S) (absent : cache f = none)
    (n : ℕ) (hn : n ≤ 2 ^ 64) (live : servedLoadGuard ledger = false)
    (ρ : SubState (A × Database D DigestBits)) :
    let addr := signingFamily setup.pk f addresses
    let q := 5 / (Fintype.card Digest : ℝ)
    let d := servedDisclosures ledger
    let w := fun (_ : Digest) (y : DigestBits) (db : Database D DigestBits) =>
      coverageScore (overflowProbability bitsEquiv.symm n
        (disclose d (MessageDigest.parse (bitsEquiv.symm y)))) +
          q * occupiedCount (mask \ Finset.univ.map addr) db
    (withSigningNonce S cache (some f) fun c => ∑' z,
      let post := ((compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup c.installed (.inr m) W e ledger)).post ρ z
      if servedLoadGuard (referenceLedger (QuantumGame.Address B) (.inr m) z ledger) then
        ENNReal.ofReal post.matrix.trace.re
      else ENNReal.ofReal (databaseWeight (signingDigestScore w (c.installed f) z) post.matrix)) ≤
      ENNReal.ofReal (databaseWeight (fun db =>
        coverageScore (overflowProbability bitsEquiv.symm (n + 1) (servedDisclosures ledger)) +
          (5 / (Fintype.card Digest : ℝ)) * occupiedCount mask db) ρ.matrix) := by
  intro addr q d w
  refine le_trans (b := deferredSigningWeight inside setup m W e cache ledger S f
    (signingDigestScore w) ρ) ?_ (signingPortWeight_fresh_bounds inside setup m W e cache ledger
      valid addresses ∅ mask counted S mem absent n hn live 2 ρ).2.2
  apply withSigningNonce_mono
  intro c
  apply tsum_le_tsum
  intro z
  let post := ((compressedRuntime D DigestBits).run₂ .instruments
    (coveragePort D inside setup c.installed (.inr m) W e ledger)).post ρ z
  change (if servedLoadGuard (referenceLedger (QuantumGame.Address B) (.inr m) z ledger) then
    ENNReal.ofReal post.matrix.trace.re else
    ENNReal.ofReal (databaseWeight (signingDigestScore w (c.installed f) z) post.matrix)) ≤ _
  split_ifs with crossed
  · change ENNReal.ofReal post.matrix.trace.re ≤
      ENNReal.ofReal (databaseWeight (signingDigestScore w (c.installed f) z) post.matrix)
    apply ENNReal.ofReal_le_ofReal
    exact crossing_weight ledger n _ q (by positivity) z (c.installed f) post live crossed
  · exact le_rfl

end SLHDSA.SHAKE128s.CanonicalOverlay
