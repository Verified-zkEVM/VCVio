/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.ProjectedCharge
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.NonceLog
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedTerminal
public import Mathlib.NumberTheory.Harmonic.Defs
import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.SigningPort
import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.TerminalState
import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Horizon
import ToMathlib.Data.ENNReal.HarmonicStep
import ToMathlib.NumberTheory.Harmonic.Defs

/-!
# The harmonic FORS budget on the deferred projected run

The FreshCoveredDigest terminal of the deferred projected run is charged against the joint
`κ`-score of the message-digest eligible cells (`messageEligible`) at the ledger horizon
`s - |h|`. A direct call raises the root of that score by the root of the live charge
`projectedLiveCharge`. Dividing by the number `t` of direct calls made linearises the root step
(`ENNReal.div_add_one_le_div_add_of_rpow_le`): the harmonic value

`(q + 1) ((S + r O) / t + (r (H_q - H_t) + 2⁻⁹¹) T)`

with `S` the score, `O` the occupancy of the unsigned signing families, `r = kappaGuardRate κ`
and `T` the trace, is a linear budget (`ProjectedBudget`) with rate `(q + 1) 6 (1 + κ)`.
The occupancy term pays the growth of the occupied unsigned families at direct calls, and the
reserve `r (H_q - H_t)` pays the occupancy itself at the next division. Once the load guard has
fired the value is zero (`forsHarmonicValue`).

## Main statements

* `forsHarmonicBudget`: the guarded harmonic value is a budget for the live charge.
* `forsHarmonicValue_init_le`: at the start the value is at most
  `(q + 1) (r H_q + 2⁻⁹¹)`.
* `guardedFreshCoveredFinish_le_forsHarmonicValue`: on a live ledger the FreshCoveredDigest
  terminal is one more harmonic step, paid by the value.
* `tsum_projectedHistoryRun_eq_deferredProjectedRun`: a terminal payoff summed over the leaves of
  the projected reference with a fixed memo is the deferred run from the cache of that memo.
-/

public section

open Quantum Matrix OracleComp IPFunctor
open scoped ENNReal ComplexOrder

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumComp QuantumRuntime QuantumGame AdaptiveFors ForsCoverage NonceCache

variable {B : ℕ} (D : Finset Bytes) (address : QuantumGame.Address B → D)

/-! ## The harmonic value -/

variable (setup : Setup) {S : Finset Bytes} (scope : SigningScope D setup.pk S) (κ : ℝ) (q s : ℕ)

/-- The harmonic FORS bound `(q + 1) ((S + r O) / t + (r (H_q - H_t) + 2⁻⁹¹) T)`: `S` is the
joint `κ`-score of the message-digest eligible cells at the horizon `s - |h|`, `O` the occupancy
of the unsigned signing families, `r = kappaGuardRate κ`, `T` the trace and `t` the number of
direct calls made. -/
noncomputable def forsHarmonicBound : ProjectedBound D := fun _ t c h ρ =>
  ((q : ℝ≥0∞) + 1) *
    ((potential (kappaDatabaseScoreFactor κ liveParse 2 (s - h.length) (servedDisclosures h)
          (messageEligible D setup.pk c)) ρ.matrix +
        ENNReal.ofReal (kappaGuardRate κ) *
          potential (occupancyFactor (Y := DigestBits) (scope.unsigned c)) ρ.matrix) / t +
      ENNReal.ofReal (kappaGuardRate κ * ((harmonic q : ℝ) - harmonic t) + liveScale) *
        ENNReal.ofReal ρ.matrix.trace.re)

/-- The harmonic FORS value: the harmonic bound on a live ledger, zero once the load guard has
fired. -/
noncomputable def forsHarmonicValue : ProjectedBound D := fun A t c h ρ =>
  if servedLoadGuard h then 0 else forsHarmonicBound D setup scope κ q s A t c h ρ

/-- The harmonic bound, unfolded. -/
theorem forsHarmonicBound_eq {A : QReg} (t : ℕ) (c : NonceCache) (h : List HashOutput)
    (ρ : SubState (A × Database D DigestBits)) :
    forsHarmonicBound D setup scope κ q s A t c h ρ = ((q : ℝ≥0∞) + 1) *
      ((potential (kappaDatabaseScoreFactor κ liveParse 2 (s - h.length) (servedDisclosures h)
            (messageEligible D setup.pk c)) ρ.matrix +
          ENNReal.ofReal (kappaGuardRate κ) *
            potential (occupancyFactor (Y := DigestBits) (scope.unsigned c)) ρ.matrix) / t +
        ENNReal.ofReal (kappaGuardRate κ * ((harmonic q : ℝ) - harmonic t) + liveScale) *
          ENNReal.ofReal ρ.matrix.trace.re) := by
  rw [forsHarmonicBound]

/-- On a live ledger the value is the harmonic bound. -/
theorem forsHarmonicValue_of_live {A : QReg} (t : ℕ) (c : NonceCache) {h : List HashOutput}
    (live : servedLoadGuard h = false) (ρ : SubState (A × Database D DigestBits)) :
    forsHarmonicValue D setup scope κ q s A t c h ρ =
      forsHarmonicBound D setup scope κ q s A t c h ρ := by
  simp only [forsHarmonicValue, live, Bool.false_eq_true, ite_false]

/-- Once the load guard has fired the value is zero. -/
theorem forsHarmonicValue_of_guard {A : QReg} (t : ℕ) (c : NonceCache) {h : List HashOutput}
    (hit : servedLoadGuard h = true) (ρ : SubState (A × Database D DigestBits)) :
    forsHarmonicValue D setup scope κ q s A t c h ρ = 0 := by
  simp only [forsHarmonicValue, hit, ite_true]

/-- The value is at most the harmonic bound. -/
theorem forsHarmonicValue_le_bound {A : QReg} (t : ℕ) (c : NonceCache) (h : List HashOutput)
    (ρ : SubState (A × Database D DigestBits)) :
    forsHarmonicValue D setup scope κ q s A t c h ρ ≤
      forsHarmonicBound D setup scope κ q s A t c h ρ := by
  unfold forsHarmonicValue
  split_ifs
  · exact zero_le
  · exact le_rfl

/-! ## Contraction of the harmonic bound -/

/-- An instrument that keeps the history contracts the harmonic bound summed over its outcomes. -/
theorem tsum_forsHarmonicBound_frame_le {A : QReg} {ι : Type} {U : ι → QReg}
    (step : DSubInstrument A ι (fun z => (U z).carrier)) (t : ℕ) (c : NonceCache)
    (h : List HashOutput) (ρ : SubState (A × Database D DigestBits)) :
    (∑' z, forsHarmonicBound D setup scope κ q s (U z) t c h
      ((step.frame (Database D DigestBits)).post ρ z)) ≤
        forsHarmonicBound D setup scope κ q s A t c h ρ := by
  have potential_le (K : Matrix (Database D DigestBits) (Database D DigestBits) ℂ) :
      (∑' z, potential K ((step.frame (Database D DigestBits)).post ρ z).matrix) ≤
        potential K ρ.matrix := by
    simpa only [DSubInstrument.matrix_post] using
      QuantumRuntime.tsum_potential_frame_le K step ρ.posSemidef
  simp only [forsHarmonicBound, div_eq_mul_inv, ENNReal.tsum_mul_left, tsum_add,
    ENNReal.tsum_mul_right]
  gcongr
  · exact potential_le _
  · exact potential_le _
  · exact tsum_ofReal_trace_post_le _ ρ

/-- The joint `κ`-score potential does not grow when the horizon shrinks. -/
theorem potential_kappaDatabaseScoreFactor_le_of_le (hκ : κ ∈ Set.Icc 0 1) {n n' : ℕ}
    (hn : n' ≤ n) (d : Disclosures) (eligible : Finset D) {A : QReg}
    (ρ : SubState (A × Database D DigestBits)) :
    potential (kappaDatabaseScoreFactor κ liveParse 2 n' d eligible) ρ.matrix ≤
      potential (kappaDatabaseScoreFactor κ liveParse 2 n d eligible) ρ.matrix := by
  have nonneg (m : ℕ) (db : Database D DigestBits) :
      0 ≤ kappaDatabaseScore κ liveParse 2 m d eligible db :=
    (kappaDatabaseScore_mem_Icc hκ ..).1
  rw [kappaDatabaseScoreFactor, kappaDatabaseScoreFactor,
    ← ofReal_databaseWeight_eq_potential _ (nonneg n'),
    ← ofReal_databaseWeight_eq_potential _ (nonneg n)]
  refine ENNReal.ofReal_le_ofReal (databaseWeight_mono (fun db => ?_) ρ.posSemidef)
  exact monotone_nat_of_le_succ (fun m => kappaDatabaseScore_le_succ hκ liveParse 2 m d eligible db)
    hn

/-- A longer ledger with the same disclosures has no larger harmonic bound. -/
theorem forsHarmonicBound_le_of_length_le (hκ : κ ∈ Set.Icc 0 1) {A : QReg} (t : ℕ)
    (c : NonceCache) {h h' : List HashOutput} (same : servedDisclosures h' = servedDisclosures h)
    (longer : h.length ≤ h'.length) (ρ : SubState (A × Database D DigestBits)) :
    forsHarmonicBound D setup scope κ q s A t c h' ρ ≤
      forsHarmonicBound D setup scope κ q s A t c h ρ := by
  rw [forsHarmonicBound_eq, forsHarmonicBound_eq, same]
  gcongr
  exact potential_kappaDatabaseScoreFactor_le_of_le D κ hκ (by omega) _ _ ρ

/-! ## The budget comparisons -/

/-- **Direct step.** A direct call raises the harmonic bound by at most `(q + 1) 6 (1 + κ)` times
its live charge while spending one direct call: the root step of the eligible `κ`-score, the
occupancy step of the unsigned families, and the reserve `r T / (t + 1)` of this call. -/
theorem forsHarmonicBound_direct_le (hκ : κ ∈ Set.Ioc 0 1)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root)) {A : QReg}
    (W : QReg) (e : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × W) (t : ℕ)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × Database D DigestBits))
    (ht : t + 1 ≤ q) :
    forsHarmonicBound D setup scope κ q s _ (t + 1) c h
        (projectedPost D address setup c.installed h (.inl ()) W e ρ ()) ≤
      forsHarmonicBound D setup scope κ q s A t c h ρ +
        ((q : ℝ≥0∞) + 1) * ENNReal.ofReal (6 * (1 + κ)) *
          projectedLiveCharge D address setup s c h (.inl ())
            (callInput e (Database D DigestBits) ρ.matrix) := by
  have hκ0 : (0 : ℝ) ≤ 6 * (1 + κ) := by linarith [hκ.1]
  have hscore := rpow_inv_two_kappaDatabaseScorePotential_projectedPost_inl_le D address
    ⟨hκ.1.le, hκ.2⟩ setup separated c.installed h c liveParse 2 (s - h.length)
    (servedDisclosures h) W e ρ
  have hocc := occupancyPotential_projectedPost_inl_le D address setup separated c.installed h
    (scope.unsigned c) (scope.unsigned_subset_messageCells c) W e ρ
  have htr := ofReal_trace_projectedPost_le D address setup c.installed h (.inl ()) W e ρ ()
  have hH := ENNReal.div_add_one_le_div_add_of_rpow_le t hscore
  rw [ENNReal.ofReal_mul hκ0, mul_assoc] at hH
  rw [forsHarmonicBound_eq, forsHarmonicBound_eq, projectedLiveCharge_inl, liveMean_eq]
  push_cast
  have hHt : (harmonic (t + 1) : ℝ) = harmonic t + 1 / ((t : ℝ) + 1) := by
    rw [harmonic_succ]; push_cast; ring
  have hq1 : (harmonic (t + 1) : ℝ) ≤ harmonic q := Rat.cast_le.mpr (harmonic_le_harmonic ht)
  have hL : (0 : ℝ) ≤ liveScale := by rw [liveScale_eq]; positivity
  have hr : 0 ≤ kappaGuardRate κ := kappaGuardRate_nonneg hκ.1
  have hres : 0 ≤ kappaGuardRate κ * ((harmonic q : ℝ) - harmonic (t + 1)) + liveScale := by
    have := sub_nonneg.mpr hq1; positivity
  generalize kappaGuardRate κ = r at *
  generalize (liveScale : ℝ) = L at *
  generalize potential (kappaDatabaseScoreFactor κ liveParse 2 (s - h.length)
    (servedDisclosures h) (messageEligible D setup.pk c))
    (projectedPost D address setup c.installed h (.inl ()) W e ρ ()).matrix = S' at *
  generalize potential (kappaDatabaseScoreFactor κ liveParse 2 (s - h.length)
    (servedDisclosures h) (messageEligible D setup.pk c)) ρ.matrix = S₀ at *
  generalize potential (occupancyFactor (Y := DigestBits) (scope.unsigned c))
    (projectedPost D address setup c.installed h (.inl ()) W e ρ ()).matrix = O' at *
  generalize potential (occupancyFactor (Y := DigestBits) (scope.unsigned c)) ρ.matrix = O at *
  generalize ENNReal.ofReal (projectedPost D address setup c.installed h (.inl ()) W e ρ
    ()).matrix.trace.re = T' at *
  generalize ENNReal.ofReal ρ.matrix.trace.re = T at *
  generalize ENNReal.ofReal (meanCandidatePotential liveParse (s - h.length)
    (servedDisclosures h)) * rowWeight (fun x : QuantumGame.Address B × DigestBits =>
      address x.1 ∈ messageEligible D setup.pk c)
      (callInput e (Database D DigestBits) ρ.matrix) = x at *
  -- the reserve charge of this call plus the remaining reserve is the reserve before it
  have hsplit : ENNReal.ofReal r * T / ((t : ℝ≥0∞) + 1) +
      ENNReal.ofReal (r * ((harmonic q : ℝ) - harmonic (t + 1)) + L) * T =
      ENNReal.ofReal (r * ((harmonic q : ℝ) - harmonic t) + L) * T := by
    rw [ENNReal.mul_div_right_comm, show ((t : ℝ≥0∞) + 1) = ENNReal.ofReal ((t : ℝ) + 1) by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one],
      ← ENNReal.ofReal_div_of_pos (by positivity), ← add_mul,
      ← ENNReal.ofReal_add (by positivity) hres]
    congr 2
    rw [hHt]; ring
  have hdiv : ENNReal.ofReal r * O / ((t : ℝ≥0∞) + 1) ≤ ENNReal.ofReal r * O / t :=
    ENNReal.div_le_div_left (by simp) _
  rw [mul_assoc (((q : ℝ≥0∞) + 1)), ← mul_add]
  refine mul_le_mul_right ?_ _
  have hO : ENNReal.ofReal r * O' / ((t : ℝ≥0∞) + 1) ≤
      ENNReal.ofReal r * O / ((t : ℝ≥0∞) + 1) + ENNReal.ofReal r * T / ((t : ℝ≥0∞) + 1) := by
    rw [← ENNReal.add_div, ← mul_add]; gcongr
  calc
    _ ≤ (S' / ((t : ℝ≥0∞) + 1) + (ENNReal.ofReal r * O / ((t : ℝ≥0∞) + 1) +
          ENNReal.ofReal r * T / ((t : ℝ≥0∞) + 1))) +
        ENNReal.ofReal (r * ((harmonic q : ℝ) - harmonic (t + 1)) + L) * T := by
        rw [ENNReal.add_div]
        gcongr
    _ ≤ (S₀ / t + ENNReal.ofReal (6 * (1 + κ)) * x + (ENNReal.ofReal r * O / t +
          ENNReal.ofReal r * T / ((t : ℝ≥0∞) + 1))) +
        ENNReal.ofReal (r * ((harmonic q : ℝ) - harmonic (t + 1)) + L) * T := by
        gcongr
    _ = (S₀ + ENNReal.ofReal r * O) / t +
        ENNReal.ofReal (r * ((harmonic q : ℝ) - harmonic t) + L) * T +
          ENNReal.ofReal (6 * (1 + κ)) * x := by
        rw [← hsplit, ENNReal.add_div]
        ring

variable (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)

/-- **Fresh step.** A first request for a frame contracts the harmonic bound, averaged over its
fresh nonce and its actual replies: a reply with a digest discloses it, shortens the horizon by
one and retires the nonce family of the frame, and a reply without one has the zero post-state.
-/
theorem withSigningNonce_forsHarmonicBound_fresh_le (hκ : κ ∈ Set.Ioc 0 1) {A : QReg}
    (m : Message) (W : QReg) (e : A ≃ Unit × W) (t : ℕ) (c : NonceCache) (h : List HashOutput)
    (ρ : SubState (A × Database D DigestBits)) (f : scope.frames) (valid : m.frame = some f.val)
    (absent : c f.val = none) (hs : h.length + 1 ≤ s) (cap : s ≤ 2 ^ 64)
    (live : servedLoadGuard h = false) :
    (withSigningNonce S c (some f.val) fun c' => ∑' z,
      forsHarmonicBound D setup scope κ q s _ t c'
        (referenceLedger (QuantumGame.Address B) (.inr m) z h)
        (deferredPortPost inside setup (.inr m) W e c' h ρ z)) ≤
      forsHarmonicBound D setup scope κ q s A t c h ρ := by
  set n := s - h.length - 1 with hn
  have hn1 : n + 1 = s - h.length := by omega
  let addr := signingFamily setup.pk f.val (scope.raw f.val f.property)
  let mask := scope.unsigned c
  let eligible := messageEligible D setup.pk c
  let d := servedDisclosures h
  let r := kappaGuardRate κ
  let primary (v : Digest) (y : DigestBits) (db : Database D DigestBits) :=
    kappaDatabaseScore κ liveParse 2 n (disclose d (liveParse y)) (eligible.erase (addr v)) db +
      r * occupiedCount (mask \ Finset.univ.map addr) db
  have signing := (signingPortWeight_fresh_kappa_bounds inside setup m W e c h valid
    (scope.raw f.val f.property) hκ eligible mask (scope.signingFamily_mem_unsigned c f absent) S
    (scope.tape f.property) absent n (by omega) live 2 ρ).1
  simp only [← liveParse_apply, ← kappaGuardRate_eq] at signing
  change deferredSigningWeight inside setup m W e c h S f.val (signingDigestScore primary) ρ ≤
    ENNReal.ofReal (databaseWeight (fun db =>
      kappaDatabaseScore κ liveParse 2 (n + 1) d eligible db + r * occupiedCount mask db)
        ρ.matrix) at signing
  have hr : 0 ≤ r := kappaGuardRate_nonneg hκ.1
  have scoreNonneg (m' : ℕ) (d' : Disclosures) (E : Finset D) (db : Database D DigestBits) :
      0 ≤ kappaDatabaseScore κ liveParse 2 m' d' E db :=
    (kappaDatabaseScore_mem_Icc ⟨hκ.1.le, hκ.2⟩ ..).1
  let ti := ((t : ℝ≥0∞))⁻¹
  let k := ENNReal.ofReal (kappaGuardRate κ * ((harmonic q : ℝ) - harmonic t) + liveScale)
  let post (c' : NonceCache) (z : SigningResult) :=
    deferredPortPost inside setup (.inr m) W e c' h ρ z
  let X (v : Digest) (z : SigningResult) := ENNReal.ofReal (databaseWeight
    (signingDigestScore primary v z) (post (Function.update c f.val (some v)) z).matrix)
  let T (c' : NonceCache) (z : SigningResult) := ENNReal.ofReal (post c' z).matrix.trace.re
  -- one reply of one nonce
  have each (v : Digest) (z : SigningResult) :
      forsHarmonicBound D setup scope κ q s _ t (Function.update c f.val (some v))
          (referenceLedger (QuantumGame.Address B) (.inr m) z h)
          (post (Function.update c f.val (some v)) z) =
        ((q : ℝ≥0∞) + 1) * (X v z * ti + k * T (Function.update c f.val (some v)) z) := by
    rw [forsHarmonicBound_eq, div_eq_mul_inv]
    by_cases zero : (post (Function.update c f.val (some v)) z).matrix = 0
    · simp only [X, T, zero, potential_zero, mul_zero, add_zero, zero_mul, databaseWeight_zero,
        ENNReal.ofReal_zero, Matrix.trace_zero, Complex.zero_re]
    obtain ⟨draw, signature⟩ := z
    cases draw with
    | none =>
      exact (zero (deferredPortPost_inr_matrix_eq_zero inside setup m W e _ h ρ valid
        (by rw [NonceCache.installed_update_self]; exact scope.raw f.val f.property v) rfl)).elim
    | some pair =>
      obtain ⟨v', w⟩ := pair
      have ledger : referenceLedger (QuantumGame.Address B) (.inr m) (some (v', w), signature) h =
          h ++ [w] := by
        exact (referenceLedger_inr (X := QuantumGame.Address B) m (some (v', w), signature)
          h).trans (serveSigningDigest_some h (v', w))
      have disclosed : servedDisclosures (h ++ [w]) = disclose d (liveParse (bitsEquiv w)) := by
        rw [liveParse_apply, Equiv.symm_apply_apply]
        exact servedDisclosures_append h w
      have horizon : s - (h ++ [w]).length = n := by
        rw [List.length_append, List.length_singleton]; omega
      have hpos := (post (Function.update c f.val (some v)) (some (v', w), signature)).posSemidef
      have score : signingDigestScore primary v (some (v', w), signature) =
          primary v (bitsEquiv w) := signingDigestScore_some _ _ _ _
      simp only [X, T, ledger, disclosed, horizon, score, primary]
      rw [ofReal_databaseWeight_add_mul _ _ (scoreNonneg _ _ _) (occupiedCount_nonneg _) hr hpos,
        scope.unsigned_update c f v, messageEligible_update setup.pk c f.val v absent
          (scope.raw f.val f.property v)]
      simp only [addr, signingFamily_apply]
      rfl
  -- the post-states of the compiled port, at each installed nonce
  let step (c' : NonceCache) := (compressedRuntime D DigestBits).run₂ .instruments
    (coveragePort D inside setup c'.installed (.inr m) W e h)
  have postEq (c' : NonceCache) (z : SigningResult) : post c' z = (step c').post ρ z :=
    deferredPortPost_eq inside setup (.inr m) W e c' h ρ z
  have weight : (∑' v, Pr{let y ← ($ᵗ Digest : ProbComp _)}[y = v] * ∑' z, X v z) ≤
      potential (kappaDatabaseScoreFactor κ liveParse 2 (s - h.length) d eligible) ρ.matrix +
        ENNReal.ofReal r * potential (occupancyFactor (Y := DigestBits) mask) ρ.matrix := by
    rw [← hn1, kappaDatabaseScoreFactor, occupancyFactor, ← ofReal_databaseWeight_add_mul _ _
      (scoreNonneg _ _ _) (occupiedCount_nonneg _) hr ρ.posSemidef]
    refine le_of_eq_of_le ?_ signing
    rw [deferredSigningWeight_eq, withSigningNonce_fresh (scope.tape f.property) absent]
    refine tsum_congr fun v => congrArg _ (tsum_congr fun z => ?_)
    simp only [X, postEq, NonceCache.installed_update_self]
    rfl
  have trace : (∑' v, Pr{let y ← ($ᵗ Digest : ProbComp _)}[y = v] *
      ∑' z, T (Function.update c f.val (some v)) z) ≤ ENNReal.ofReal ρ.matrix.trace.re := by
    have bound := withSigningNonce_tsum_post_trace_le S c (some f.val) step ρ
    rw [withSigningNonce_fresh (scope.tape f.property) absent] at bound
    simp only [T, postEq]
    exact bound
  have regroup (v : Digest) : Pr{let y ← ($ᵗ Digest : ProbComp _)}[y = v] *
      ∑' z, ((q : ℝ≥0∞) + 1) * (X v z * ti + k * T (Function.update c f.val (some v)) z) =
      ((q : ℝ≥0∞) + 1) * ((Pr{let y ← ($ᵗ Digest : ProbComp _)}[y = v] * ∑' z, X v z) * ti +
        k * (Pr{let y ← ($ᵗ Digest : ProbComp _)}[y = v] *
          ∑' z, T (Function.update c f.val (some v)) z)) := by
    rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    ring
  rw [withSigningNonce_fresh (scope.tape f.property) absent]
  calc
    _ = ∑' v, Pr{let y ← ($ᵗ Digest : ProbComp _)}[y = v] *
          ∑' z, ((q : ℝ≥0∞) + 1) * (X v z * ti + k * T (Function.update c f.val (some v)) z) :=
        tsum_congr fun v => congrArg _ (tsum_congr fun z => each v z)
    _ = ((q : ℝ≥0∞) + 1) * ((∑' v, Pr{let y ← ($ᵗ Digest : ProbComp _)}[y = v] *
          ∑' z, X v z) * ti + k * ∑' v, Pr{let y ← ($ᵗ Digest : ProbComp _)}[y = v] *
            ∑' z, T (Function.update c f.val (some v)) z) := by
        rw [tsum_congr regroup, ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_right,
          ENNReal.tsum_mul_left]
    _ ≤ _ := by
        rw [forsHarmonicBound_eq, div_eq_mul_inv]
        gcongr

/-- **The harmonic FORS budget.** On a publicly separated setup with ledger horizon `s ≤ 2⁶⁴`, the
guarded harmonic value is a linear budget for the live charge at rate `(q + 1) 6 (1 + κ)`, with the
load guard as the stopping rule. -/
theorem forsHarmonicBudget (hκ : κ ∈ Set.Ioc 0 1)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root)) (cap : s ≤ 2 ^ 64) :
    ProjectedBudget D inside address setup scope servedLoadGuard q s
      (((q : ℝ≥0∞) + 1) * ENNReal.ofReal (6 * (1 + κ))) (projectedLiveCharge D address setup s)
      (forsHarmonicValue D setup scope κ q s) where
  local_le o t c h ρ := by
    cases guard : servedLoadGuard h
    · rw [forsHarmonicValue_of_live D setup scope κ q s t c guard]
      exact (tsum_le_tsum fun z => forsHarmonicValue_le_bound ..).trans
        (tsum_forsHarmonicBound_frame_le D setup scope κ q s (LocalSig.Interp.instruments o)
          t c h ρ)
    · simp only [forsHarmonicValue_of_guard D setup scope κ q s _ c guard, tsum_zero, le_refl]
  direct_le W e t c h ρ ht _ live := by
    rw [forsHarmonicValue_of_live D setup scope κ q s _ c live,
      forsHarmonicValue_of_live D setup scope κ q s _ c live]
    exact forsHarmonicBound_direct_le D address setup scope κ q s hκ separated W e t c h ρ ht
  relabel_le W e t c h h' ρ live _ same longer := by
    rw [forsHarmonicValue_of_live D setup scope κ q s _ c live]
    refine (forsHarmonicValue_le_bound ..).trans
      ((forsHarmonicBound_le_of_length_le D setup scope κ q s ⟨hκ.1.le, hκ.2⟩ t c same longer
        _).trans ?_)
    have single := tsum_forsHarmonicBound_frame_le D setup scope κ q s
      (U := fun _ : Unit => QReg.of (Unit × W)) (SubInstrument.relabel e) t c h ρ
    rwa [tsum_eq_single () (fun z hz => (hz rfl).elim)] at single
  fresh_le m W e t c h ρ f valid absent hs live := by
    rw [forsHarmonicValue_of_live D setup scope κ q s _ c live]
    exact (withSigningNonce_mono _ _ _ fun c' => tsum_le_tsum fun z =>
      forsHarmonicValue_le_bound ..).trans
        (withSigningNonce_forsHarmonicBound_fresh_le D setup scope κ q s inside hκ m W e t c h ρ
          f valid absent hs cap live)

/-! ## The initial value -/

/-- **Initial value.** From the empty cache, ledger and database, with no direct call made, the
score and the occupancy vanish, so the value is at most `(q + 1) (r H_q + 2⁻⁹¹)` times the
trace. -/
theorem forsHarmonicValue_init_le (hκ : κ ∈ Set.Ioc 0 1) {A : QReg} (initial : SubState A) :
    forsHarmonicValue D setup scope κ q s _ 0 (fun _ => none) []
        (initial.prod (SubState.basis (Database.empty : Database D DigestBits))) ≤
      ((q : ℝ≥0∞) + 1) * ENNReal.ofReal (kappaGuardRate κ * harmonic q + liveScale) := by
  refine (forsHarmonicValue_le_bound ..).trans ?_
  have score : potential (kappaDatabaseScoreFactor κ liveParse 2
      (s - ([] : List HashOutput).length) (servedDisclosures [])
      (messageEligible D setup.pk (fun _ => none)))
      (initial.prod (SubState.basis (Database.empty : Database D DigestBits))).matrix = 0 := by
    have zero := databasePotential_init_eq_zero (D := D)
      (kappaDatabaseScore κ liveParse 2 (s - ([] : List HashOutput).length) (servedDisclosures [])
        (messageEligible D setup.pk fun _ => none))
      (fun db => (kappaDatabaseScore_mem_Icc ⟨hκ.1.le, hκ.2⟩ ..).1)
      (kappaDatabaseScore_liveParse_empty _ _ _) initial
    rwa [compressedRuntime_init] at zero
  have occupancy : potential (occupancyFactor (Y := DigestBits) (scope.unsigned fun _ => none))
      (initial.prod (SubState.basis (Database.empty : Database D DigestBits))).matrix = 0 := by
    have zero := occupancyPotential_init_eq_zero (D := D) (scope.unsigned fun _ => none) initial
    rwa [compressedRuntime_init] at zero
  have trace : ENNReal.ofReal
      (initial.prod (SubState.basis (Database.empty : Database D DigestBits))).matrix.trace.re ≤
        1 := ENNReal.ofReal_le_one.mpr
          (initial.prod (SubState.basis Database.empty)).trace_re_le_one
  rw [forsHarmonicBound_eq, score, occupancy]
  simp only [mul_zero, add_zero, Nat.cast_zero, ENNReal.zero_div, zero_add, harmonic_zero,
    Rat.cast_zero, sub_zero]
  gcongr
  exact mul_le_of_le_one_right' trace

/-! ## The FreshCoveredDigest terminal -/

/-- **Terminal root step.** At a wire leaf whose log follows the nonce cache and whose forged
digest address lies in the database domain, on a total table, the root of the FreshCoveredDigest
mass is at most the root of the message-digest eligible `κ`-score plus the root of the backward
mean times the trace, at any horizon `n`. A logged digest address pays nothing; a fresh one is
eligible. -/
theorem rpow_inv_two_freshCoveredFinish_le (hκ : κ ∈ Set.Icc 0 1) {W : QReg} (U : QReg)
    (y : QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog) U) (c : NonceCache)
    (served : List HashOutput) (n : ℕ) (ρ : SubState (U × Database D DigestBits))
    (total : CompressedTotalTable ρ.matrix) (track : NonceLogTracks c y.2.2)
    (inside : ∀ f sig, y.2.1.message.frame = some f → Signature.fromBytes? y.2.1.signature =
      some sig → Hashing.messageInput sig.randomizer setup.pk f ∈ D) :
    (freshCoveredFinish D setup U y served ρ.matrix) ^ (2⁻¹ : ℝ) ≤
      (potential (kappaDatabaseScoreFactor κ liveParse 2 n (servedDisclosures served)
          (messageEligible D setup.pk c)) ρ.matrix) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (meanCandidatePotential liveParse n (servedDisclosures served)) *
          ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) := by
  obtain ⟨rfl, forge, log⟩ := y
  change NonceLogTracks c log at track
  have fresh f sig (hf : forge.message.frame = some f)
      (hs : Signature.fromBytes? forge.signature = some sig)
      (notLogged : ¬ LoggedDigestAddress setup.pk (loggedNonce log) log
        (Hashing.messageInput sig.randomizer setup.pk f)) :
      (⟨_, inside f sig hf hs⟩ : D) ∈ messageEligible D setup.pk c := by
    refine mem_messageEligible.mpr ⟨?_, mem_messageCells.mpr ⟨sig.randomizer, f, rfl⟩⟩
    rw [mem_cacheEligible]
    rintro ⟨oldFrame, oldNonce, known, eq⟩
    change Hashing.messageInput sig.randomizer setup.pk f =
      Hashing.messageInput oldNonce setup.pk oldFrame at eq
    rw [eq] at notLogged
    exact notLogged (track.loggedDigestAddress_of_cache setup.pk known)
  have terminal := rpow_inv_two_kappaTerminalCoverageCall_le hκ setup (loggedNonce log) served
    forge log (messageEligible D setup.pk c) 2 n ρ total inside fresh
  have hparse : (MessageDigest.parse ∘ bitsEquiv.symm) = liveParse :=
    funext fun y => (liveParse_apply y).symm
  rw [DSubInstrument.outcomeMeasure_apply_singleton, hparse,
    ofReal_databaseWeight_eq_potential _ fun db => (kappaDatabaseScore_mem_Icc hκ ..).1,
    ENNReal.ofReal_mul (meanCandidatePotential_nonneg ..)] at terminal
  rw [freshCoveredFinish_mk]
  exact terminal

/-- **Terminal.** On a leaf with `t ≤ q` direct calls made and a ledger within the horizon, the
FreshCoveredDigest mass, zeroed once the load guard has fired, is at most the harmonic value: the
terminal read is one more harmonic step, and the live load guard caps the backward mean by
`2⁻⁹¹`. -/
theorem guardedFreshCoveredFinish_le_forsHarmonicValue (hκ : κ ∈ Set.Ioc 0 1)
    (cap : s ≤ 2 ^ 64) {W : QReg} (U : QReg)
    (y : QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog) U) (t : ℕ) (c : NonceCache)
    (h : List HashOutput) (ρ : SubState (U × Database D DigestBits)) (ht : t ≤ q)
    (total : CompressedTotalTable ρ.matrix) (track : NonceLogTracks c y.2.2)
    (inside : ∀ f sig, y.2.1.message.frame = some f → Signature.fromBytes? y.2.1.signature =
      some sig → Hashing.messageInput sig.randomizer setup.pk f ∈ D) :
    (if servedLoadGuard h then 0 else freshCoveredFinish D setup U y h ρ.matrix) ≤
      forsHarmonicValue D setup scope κ q s U t c h ρ := by
  cases guard : servedLoadGuard h
  swap
  · simp
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [forsHarmonicValue_of_live D setup scope κ q s t c guard, forsHarmonicBound_eq]
  have hroot := rpow_inv_two_freshCoveredFinish_le D setup κ ⟨hκ.1.le, hκ.2⟩ U y c h
    (s - h.length) ρ total track inside
  have hH := ENNReal.div_add_one_le_div_add_of_rpow_le t hroot
  have hμ : meanCandidatePotential liveParse (s - h.length) (servedDisclosures h) ≤ liveScale := by
    have bound := meanCandidatePotential_served_le_of_live bitsEquiv.symm (s - h.length)
      (by omega) h guard
    rwa [show (fun y => MessageDigest.parse (bitsEquiv.symm y)) = liveParse from
      funext fun y => (liveParse_apply y).symm, ← liveScale_eq] at bound
  have hr : 0 ≤ kappaGuardRate κ := kappaGuardRate_nonneg hκ.1
  have hres : liveScale ≤ kappaGuardRate κ * ((harmonic q : ℝ) - harmonic t) + liveScale := by
    have := sub_nonneg.mpr
      (show (harmonic t : ℝ) ≤ harmonic q from Rat.cast_le.mpr (harmonic_le_harmonic ht))
    nlinarith
  generalize freshCoveredFinish D setup U y h ρ.matrix = F at *
  generalize potential (kappaDatabaseScoreFactor κ liveParse 2 (s - h.length)
    (servedDisclosures h) (messageEligible D setup.pk c)) ρ.matrix = S₀ at *
  generalize ENNReal.ofReal ρ.matrix.trace.re = T at *
  have hF : F ≤ ((t : ℝ≥0∞) + 1) * (S₀ / t +
      ENNReal.ofReal (meanCandidatePotential liveParse (s - h.length) (servedDisclosures h)) *
        T) := by
    rwa [ENNReal.div_le_iff (by simp) (by simp), mul_comm] at hH
  refine hF.trans ?_
  gcongr
  · exact le_self_add
  · exact hμ.trans hres

/-! ## Terminal payoffs of the fixed-memo projected reference -/

/-- **Leaf sums as a deferred run.** A terminal payoff that vanishes on zero and is additive on
summable positive families, summed over the leaves of the projected reference with a fixed memo,
is the deferred projected run from the cache of that memo, with no stop and no call charge. -/
theorem tsum_projectedHistoryRun_eq_deferredProjectedRun (memo : Bytes → Digest) {Z : QReg → Type}
    (finish : ∀ U, Z U → List HashOutput →
      Matrix (U × Database D DigestBits) (U × Database D DigestBits) ℂ → ℝ≥0∞)
    (zero : ∀ U y h, finish U y h 0 = 0)
    (additive : ∀ (U : QReg) (y : Z U) (h : List HashOutput) {ι : Type}
      (g : ι → Matrix (U × Database D DigestBits)
      (U × Database D DigestBits) ℂ), Summable g → (∀ i, (g i).PosSemidef) →
        finish U y h (∑' i, g i) = ∑' i, finish U y h (g i))
    {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A)
    (served : List HashOutput)
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ} (hρ : ρ.PosSemidef) :
    ∑' b, finish b.2.1 b.2.2 b.1
        ((projectedHistoryRun D address setup memo LocalSig.Interp.instruments x served).branch
          b ρ) =
      deferredProjectedRun D address ∅ setup (fun _ => false) (fun _ _ _ _ => 0)
        (fun U y _ h => finish U y h) x (NonceCache.ofMemo memo) served ρ := by
  have additive' : ∀ (b : List HashOutput × (Σ u, Z u)) {ι : Type}
      (g : ι → Matrix (b.2.1 × Database D DigestBits) (b.2.1 × Database D DigestBits) ℂ),
      Summable g → (∀ i, (g i).PosSemidef) →
        finish b.2.1 b.2.2 b.1 (∑' i, g i) = ∑' i, finish b.2.1 b.2.2 b.1 (g i) :=
    fun b _ g hg hpos => additive _ _ _ g hg hpos
  induction x using QuantumComp.inductionOn generalizing served with
  | pure A y =>
    rw [deferredProjectedRun_pure, projectedHistoryRun, runWithRuntimeHistory_eq,
      runWithHistory_pure_eq, ← DSubInstrument.branchWeight_eq_tsum]
    exact DSubInstrument.branchWeight_ret
      (S := fun b : List HashOutput × (Σ u, Z u) => b.2.1 × Database D DigestBits)
      (served, ⟨A, y⟩) (fun b => finish b.2.1 b.2.2 b.1) (fun b => zero _ _ _) ρ
  | primBind A o k ih =>
    rw [deferredProjectedRun_primBind, projectedHistoryRun, runWithRuntimeHistory_eq,
      runWithHistory_primBind, ← DSubInstrument.branchWeight_eq_tsum,
      DSubInstrument.branchWeight_bind _ _ _ (fun b g hg hpos => additive' b g hg hpos) hρ]
    refine tsum_congr fun b => ?_
    rw [DSubInstrument.branchWeight_eq_tsum, ← ih b served
      (DSubInstrument.posSemidef_branch_apply _ b hρ), projectedHistoryRun,
      runWithRuntimeHistory_eq]
  | queryBind A i W e k ih =>
    rw [deferredProjectedRun_queryBind_ofMemo]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [projectedHistoryRun, runWithRuntimeHistory_eq, runWithHistory_queryBind,
      ← DSubInstrument.branchWeight_eq_tsum,
      DSubInstrument.branchWeight_bind _ _ _ (fun b g hg hpos => additive' b g hg hpos) hρ]
    refine tsum_congr fun r => ?_
    rw [DSubInstrument.branchWeight_eq_tsum, ← ih r _
      (DSubInstrument.posSemidef_branch_apply _ r hρ), projectedHistoryRun,
      runWithRuntimeHistory_eq]

end SLHDSA.SHAKE128s.CanonicalOverlay
