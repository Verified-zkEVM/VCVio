/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.HarmonicBudget
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.GuardBudget

/-!
# FreshCoveredDigest on the deferred projected run

The FreshCoveredDigest payoff of the deferred projected run splits at the load guard. On live
ledgers it is charged against the harmonic FORS budget (`forsHarmonicBudget`), with the load guard
as the stopping rule. On guarded ledgers it is at most the trace, and the trace that reaches a
guarded ledger is bounded by the guard budget `guardBudget`, which reads the remaining direct calls
and the remaining disclosures (`projectedGuardBudget`).

## Main statements

* `deferredProjectedRun_add_finish`: with no call charge the run is additive in the payoff.
* `deferredProjectedRun_eq_zero_of_guard`: a payoff that vanishes on guarded ledgers pays nothing
  from a guarded ledger, since the guard stays reached along the ledger.
* `deferredProjectedRun_eq_live_add_guard`: the unstopped run splits into the live payoff stopped
  at the guard and the guarded payoff.
* `projectedGuardBudget`: the trace on guarded ledgers and the guard budget on live ones form a
  budget for the unstopped run with no charge.
* `wireFreshCoveredFinish_le`: the FreshCoveredDigest mass of the deferred projected run of the
  wire program is at most `(q + 1) (6 (1 + κ) L + r H_q + 2⁻⁹¹)`, with `L` the live charge run
  stopped at the load guard and `r = kappaGuardRate κ`, plus the guard mass
  `2 / 2⁶⁰ + 5 q / 2¹²⁸`.
-/

public section

open Quantum Matrix OracleComp IPFunctor
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumComp QuantumRuntime QuantumGame AdaptiveFors ForsCoverage NonceCache RandomizerGate

section algebra

variable {B : ℕ} (D : Finset Bytes) (address : QuantumGame.Address B → D) (S : Finset Bytes)
  (setup : Setup) {Z : QReg → Type}

/-! ## Run algebra -/

/-- With no call charge, the deferred projected run is additive in the terminal payoff. -/
theorem deferredProjectedRun_add_finish (stop : List HashOutput → Bool)
    (f g : ∀ U, Z U → NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database D DigestBits)) (U × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞)
    {A : QReg} (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B))
      Z A) (c : NonceCache) (h : List HashOutput)
    (ρ : Matrix (A × QReg.of (Database D DigestBits)) (A × QReg.of (Database D DigestBits)) ℂ) :
    deferredProjectedRun D address S setup stop (fun _ _ _ _ => 0)
        (fun U y c h ρ => f U y c h ρ + g U y c h ρ) x c h ρ =
      deferredProjectedRun D address S setup stop (fun _ _ _ _ => 0) f x c h ρ +
        deferredProjectedRun D address S setup stop (fun _ _ _ _ => 0) g x c h ρ := by
  induction x using QuantumComp.inductionOn generalizing c h with
  | pure A y => simp only [deferredProjectedRun_pure]
  | primBind A o k ih =>
    simp only [deferredProjectedRun_primBind, ← tsum_add]
    exact tsum_congr fun b => ih b c h _
  | queryBind A i W e k ih =>
    simp only [deferredProjectedRun_queryBind]
    cases stop h
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ← withSigningNonce_add, ← tsum_add]
      exact congrArg _ (funext fun c' => tsum_congr fun r => ih r c' _ _)
    · simp

/-- A payoff that vanishes on guarded ledgers pays nothing from a guarded ledger: the load guard
stays reached along the ledger. -/
theorem deferredProjectedRun_eq_zero_of_guard (stop : List HashOutput → Bool)
    (finish : ∀ U, Z U → NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database D DigestBits)) (U × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞)
    (vanish : ∀ U y c h ρ, servedLoadGuard h = true → finish U y c h ρ = 0)
    {A : QReg} (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B))
      Z A) (c : NonceCache) {h : List HashOutput} (hit : servedLoadGuard h = true)
    (ρ : Matrix (A × QReg.of (Database D DigestBits)) (A × QReg.of (Database D DigestBits)) ℂ) :
    deferredProjectedRun D address S setup stop (fun _ _ _ _ => 0) finish x c h ρ = 0 := by
  induction x using QuantumComp.inductionOn generalizing c h with
  | pure A y => rw [deferredProjectedRun_pure, vanish _ _ _ _ _ hit]
  | primBind A o k ih =>
    rw [deferredProjectedRun_primBind]
    exact (tsum_congr fun b => ih b c hit _).trans tsum_zero
  | queryBind A i W e k ih =>
    have each (c' : NonceCache) (r : (referenceSpec (QuantumGame.Address B)).Result i) ρ' :
        deferredProjectedRun D address S setup stop (fun _ _ _ _ => 0) finish (k r) c'
          (referenceLedger _ i r h) ρ' = 0 :=
      ih r c' (servedLoadGuard_referenceLedger hit i r) ρ'
    rw [deferredProjectedRun_queryBind]
    simp only [each, tsum_zero, add_zero, withSigningNonce_const, ite_self]

/-- For a payoff that vanishes on guarded ledgers, the unstopped run is the run stopped at the
load guard. -/
theorem deferredProjectedRun_false_eq_guard
    (finish : ∀ U, Z U → NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database D DigestBits)) (U × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞)
    (vanish : ∀ U y c h ρ, servedLoadGuard h = true → finish U y c h ρ = 0)
    {A : QReg} (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B))
      Z A) (c : NonceCache) (h : List HashOutput)
    (ρ : Matrix (A × QReg.of (Database D DigestBits)) (A × QReg.of (Database D DigestBits)) ℂ) :
    deferredProjectedRun D address S setup (fun _ => false) (fun _ _ _ _ => 0) finish x c h ρ =
      deferredProjectedRun D address S setup servedLoadGuard (fun _ _ _ _ => 0) finish x c h
        ρ := by
  induction x using QuantumComp.inductionOn generalizing c h with
  | pure A y => simp only [deferredProjectedRun_pure]
  | primBind A o k ih =>
    simp only [deferredProjectedRun_primBind]
    exact tsum_congr fun b => ih b c h _
  | queryBind A i W e k ih =>
    cases guard : servedLoadGuard h
    · simp only [deferredProjectedRun_queryBind, guard, Bool.false_eq_true, ↓reduceIte]
      exact congrArg _ (funext fun c' => congrArg _ (tsum_congr fun r => ih r c' _ _))
    · rw [deferredProjectedRun_eq_zero_of_guard D address S setup _ finish vanish _ c guard,
        deferredProjectedRun_queryBind, guard]
      simp only [↓reduceIte]

/-- **Guard split.** The unstopped run of a payoff is the run of its live part, stopped at the
load guard, plus the unstopped run of its guarded part. -/
theorem deferredProjectedRun_eq_live_add_guard
    (finish : ∀ U, Z U → NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database D DigestBits)) (U × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞)
    {A : QReg} (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B))
      Z A) (c : NonceCache) (h : List HashOutput)
    (ρ : Matrix (A × QReg.of (Database D DigestBits)) (A × QReg.of (Database D DigestBits)) ℂ) :
    deferredProjectedRun D address S setup (fun _ => false) (fun _ _ _ _ => 0) finish x c h ρ =
      deferredProjectedRun D address S setup servedLoadGuard (fun _ _ _ _ => 0)
          (fun U y c h ρ => if servedLoadGuard h then 0 else finish U y c h ρ) x c h ρ +
        deferredProjectedRun D address S setup (fun _ => false) (fun _ _ _ _ => 0)
          (fun U y c h ρ => if servedLoadGuard h then finish U y c h ρ else 0) x c h ρ := by
  have split : finish = fun U y c h ρ => (if servedLoadGuard h then 0 else finish U y c h ρ) +
      (if servedLoadGuard h then finish U y c h ρ else 0) := by
    funext U y c h ρ
    cases servedLoadGuard h <;> simp
  conv_lhs => rw [split]
  rw [deferredProjectedRun_add_finish, deferredProjectedRun_false_eq_guard]
  intro U y c h ρ hit
  simp [hit]

end algebra

/-! ## The guard budget on the projected run -/

section guard

variable {B : ℕ} (D : Finset Bytes) (address : QuantumGame.Address B → D)
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup) {S : Finset Bytes}
  (scope : SigningScope D setup.pk S) (q s : ℕ)

/-- The guard value of a branch: its trace once the load guard has fired, and otherwise the guard
budget with `q - t` direct calls and `s - |h|` disclosures left. -/
noncomputable def projectedGuardValue : ProjectedBound D := fun _ t c h ρ =>
  if servedLoadGuard h then ENNReal.ofReal ρ.matrix.trace.re else
    guardBudget (q - t) (s - h.length) (scope.unsigned c) h ρ

/-- On a live ledger the guard value is the guard budget. -/
theorem projectedGuardValue_of_live {A : QReg} (t : ℕ) (c : NonceCache) {h : List HashOutput}
    (live : servedLoadGuard h = false) (ρ : SubState (A × Database D DigestBits)) :
    projectedGuardValue D setup scope q s A t c h ρ =
      guardBudget (q - t) (s - h.length) (scope.unsigned c) h ρ := by
  rw [projectedGuardValue, live]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- On a guarded ledger the guard value is the trace. -/
theorem projectedGuardValue_of_guard {A : QReg} (t : ℕ) (c : NonceCache) {h : List HashOutput}
    (hit : servedLoadGuard h = true) (ρ : SubState (A × Database D DigestBits)) :
    projectedGuardValue D setup scope q s A t c h ρ = ENNReal.ofReal ρ.matrix.trace.re := by
  rw [projectedGuardValue, hit]
  simp only [↓reduceIte]

/-- The guard value vanishes on the zero state. -/
theorem projectedGuardValue_eq_zero_of_matrix_eq_zero {A : QReg} (t : ℕ) (c : NonceCache)
    (h : List HashOutput) {ρ : SubState (A × Database D DigestBits)} (zero : ρ.matrix = 0) :
    projectedGuardValue D setup scope q s A t c h ρ = 0 := by
  cases guard : servedLoadGuard h
  · rw [projectedGuardValue_of_live D setup scope q s t c guard,
      guardBudget_eq_zero_of_matrix_eq_zero _ _ _ _ zero]
  · rw [projectedGuardValue_of_guard D setup scope q s t c guard, zero, Matrix.trace_zero,
      Complex.zero_re, ENNReal.ofReal_zero]

/-- On a first request, the guard value of one reply at the nonce `v` is at most the guard budget
with one disclosure fewer: a reply without a digest has the zero post-state, and a guarded reply
pays its trace. -/
theorem projectedGuardValue_fresh_le {A : QReg} (m : Message) (W : QReg) (e : A ≃ Unit × W)
    (t : ℕ) (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × Database D DigestBits))
    (f : scope.frames) (valid : m.frame = some f.val) (v : Digest)
    (z : (referenceSpec (QuantumGame.Address B)).Result (.inr m)) :
    projectedGuardValue D setup scope q s _ t (Function.update c f.val (some v))
        (referenceLedger (QuantumGame.Address B) (.inr m) z h)
        (deferredPortPost inside setup (.inr m) W e (Function.update c f.val (some v)) h ρ z) ≤
      guardBudget (q - t) (s - h.length - 1) (scope.unsigned (Function.update c f.val (some v)))
        (referenceLedger (QuantumGame.Address B) (.inr m) z h)
        (deferredPortPost inside setup (.inr m) W e (Function.update c f.val (some v)) h ρ z) := by
  by_cases zero : (deferredPortPost inside setup (.inr m) W e (Function.update c f.val (some v)) h
      ρ z).matrix = 0
  · rw [projectedGuardValue_eq_zero_of_matrix_eq_zero D setup scope q s _ _ _ zero]
    exact zero_le
  cases guard : servedLoadGuard (referenceLedger (QuantumGame.Address B) (.inr m) z h)
  · rw [projectedGuardValue_of_live D setup scope q s t _ guard]
    have ledger := referenceLedger_inr (X := QuantumGame.Address B) m z h
    rcases draw : z.1 with _ | pair
    · exact (zero (deferredPortPost_inr_matrix_eq_zero inside setup m W e _ h ρ valid
        (by rw [NonceCache.installed_update_self]; exact scope.raw f.val f.property v)
          draw)).elim
    · rw [draw, serveSigningDigest_some] at ledger
      rw [ledger, List.length_append, List.length_singleton, Nat.sub_add_eq]
  · rw [projectedGuardValue_of_guard D setup scope q s t _ guard]
    exact trace_le_guardBudget _ _ _ _ guard _

/-- **The guard budget on the projected run.** On a publicly separated setup with ledger horizon
`s ≤ 2⁶⁴`, the guard value is a budget for the unstopped run with no call charge: guarded
branches only lose trace, a live direct call spends one unit of the occupancy reserve, and a live
first request spends one disclosure. -/
theorem projectedGuardBudget
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root)) (cap : s ≤ 2 ^ 64) :
    ProjectedBudget D inside address setup scope (fun _ => false) q s 0 (fun _ _ _ _ => 0)
      (projectedGuardValue D setup scope q s) where
  local_le o t c h ρ := by
    cases guard : servedLoadGuard h
    · simp only [projectedGuardValue_of_live D setup scope q s t c guard]
      exact tsum_guardBudget_frame_le (LocalSig.Interp.instruments o) _ _ _ h ρ
    · simp only [projectedGuardValue_of_guard D setup scope q s t c guard]
      exact tsum_ofReal_trace_post_le _ ρ
  direct_le W e t c h ρ ht _ _ := by
    rw [zero_mul, add_zero]
    cases guard : servedLoadGuard h
    · rw [projectedGuardValue_of_live D setup scope q s _ c guard,
        projectedGuardValue_of_live D setup scope q s _ c guard,
        show q - t = q - (t + 1) + 1 by omega]
      exact guardBudget_le_of_step _ _ _ h ρ _
        (ofReal_trace_projectedPost_le D address setup c.installed h (.inl ()) W e ρ ())
        (occupancyPotential_projectedPost_inl_le D address setup separated c.installed h
          (scope.unsigned c) (scope.unsigned_subset_messageCells c) W e ρ)
    · rw [projectedGuardValue_of_guard D setup scope q s _ c guard,
        projectedGuardValue_of_guard D setup scope q s _ c guard]
      exact ofReal_trace_projectedPost_le D address setup c.installed h (.inl ()) W e ρ ()
  relabel_le W e t c h h' ρ _ _ same longer := by
    have guards := servedLoadGuard_congr same
    cases guard : servedLoadGuard h
    · rw [projectedGuardValue_of_live D setup scope q s _ c (guards.trans guard),
        projectedGuardValue_of_live D setup scope q s _ c guard]
      exact (guardBudget_relabel_le (U := QReg.of (Unit × W)) e _ _ _ h h' same ρ).trans
        (guardBudget_le_of_horizon_le _ (by omega) _ h ρ)
    · rw [projectedGuardValue_of_guard D setup scope q s _ c (guards.trans guard),
        projectedGuardValue_of_guard D setup scope q s _ c guard]
      have single := tsum_ofReal_trace_post_le
        ((SubInstrument.relabel e).frame (Database D DigestBits)) ρ
      rwa [tsum_eq_single () (fun z hz => (hz rfl).elim)] at single
  fresh_le m W e t c h ρ f valid absent hs _ := by
    have mem := scope.tape f.property
    cases guard : servedLoadGuard h
    · have bound := withSigningNonce_guardBudget_fresh_le inside setup m W e c h valid
        (scope.raw f.val f.property) (scope.unsigned c)
        (scope.signingFamily_mem_unsigned c f absent) S mem absent (q - t) (s - h.length - 1)
        (by omega) guard ρ
      rw [show s - h.length - 1 + 1 = s - h.length by omega] at bound
      rw [projectedGuardValue_of_live D setup scope q s _ c guard]
      rw [withSigningNonce_fresh mem absent] at bound ⊢
      have each (v : Digest) (z : (referenceSpec (QuantumGame.Address B)).Result (.inr m)) :
          projectedGuardValue D setup scope q s _ t (Function.update c f.val (some v))
              (referenceLedger (QuantumGame.Address B) (.inr m) z h)
              (deferredPortPost inside setup (.inr m) W e (Function.update c f.val (some v)) h ρ
                z) ≤
            guardBudget (q - t) (s - h.length - 1)
              (scope.unsigned c \ Finset.univ.map (signingFamily setup.pk f.val
                (scope.raw f.val f.property)))
              (referenceLedger (QuantumGame.Address B) (.inr m) z h)
              (((compressedRuntime D DigestBits).run₂ .instruments (coveragePort D inside setup
                (NonceCache.installed (Function.update c f.val (some v))) (.inr m) W e h)).post ρ
                z) := by
        refine (projectedGuardValue_fresh_le D inside setup scope q s m W e t c h ρ f valid v
          z).trans_eq ?_
        rw [scope.unsigned_update c f v]
        exact congrArg _ (deferredPortPost_eq inside setup (.inr m) W e _ h ρ z)
      exact (tsum_le_tsum fun v => mul_le_mul_of_nonneg_left (tsum_le_tsum fun z => each v z)
        zero_le).trans bound
    · rw [projectedGuardValue_of_guard D setup scope q s _ c guard]
      refine (withSigningNonce_mono _ _ _ fun c' => (tsum_congr fun z => ?_).le).trans
        (withSigningNonce_tsum_post_trace_le S c (some f.val) (fun c' =>
          (compressedRuntime D DigestBits).run₂ .instruments
            (coveragePort D inside setup c'.installed (.inr m) W e h)) ρ)
      rw [projectedGuardValue_of_guard D setup scope q s _ c'
        (servedLoadGuard_referenceLedger (B := B) guard (.inr m) z)]
      exact congrArg (fun σ => ENNReal.ofReal (SubState.matrix σ).trace.re)
        (deferredPortPost_eq inside setup (.inr m) W e c' h ρ z)

/-- At the start, with no direct call made and the empty cache, ledger and database, the guard
value is at most `2 / 2⁶⁰ + 5 q / 2¹²⁸`. -/
theorem projectedGuardValue_init_le (cap : s ≤ 2 ^ 64) {A : QReg} (initial : SubState A) :
    projectedGuardValue D setup scope q s _ 0 (fun _ => none) []
        (initial.prod (SubState.basis (Database.empty : Database D DigestBits))) ≤
      (2 : ℝ≥0∞) / 2 ^ 60 + 5 * q / 2 ^ 128 := by
  rw [projectedGuardValue_of_live D setup scope q s _ _ servedLoadGuard_nil, Nat.sub_zero,
    List.length_nil, Nat.sub_zero, ← compressedRuntime_init]
  exact guardBudget_init_le q s cap _ initial

end guard

/-! ## FreshCoveredDigest on the wire program -/

section wire

variable {B : ℕ} {E : QReg}

/-- **FreshCoveredDigest on the deferred projected run.** For the wire program of an adversary
with at most `q` direct calls and `s ≤ 2⁶⁴` signing requests, on a publicly separated setup, the
FreshCoveredDigest mass of the unstopped deferred projected run from the empty cache, ledger and
database is at most `(q + 1) (6 (1 + κ) L + r H_q + 2⁻⁹¹)` plus the guard mass
`2 / 2⁶⁰ + 5 q / 2¹²⁸`. Here `L` is the run of the live charge stopped at the load guard,
`r = kappaGuardRate κ`, and `r H_q + 2⁻⁹¹` is the initial harmonic value. -/
theorem wireFreshCoveredFinish_le (a : Adversary B E (PublicKeyCore FIPS205.core))
    (address : QuantumGame.Address B → closeRandomizerDomain (forgeryFrameDomain a))
    (setup : Setup) (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (hs : s ≤ 2 ^ 64) :
    deferredProjectedRun (closeRandomizerDomain (forgeryFrameDomain a)) address
        (suffixDomain (forgeryFrameDomain a)) setup (fun _ => false) (fun _ _ _ _ => 0)
        (fun U y _ h ρ => freshCoveredFinish (closeRandomizerDomain (forgeryFrameDomain a)) setup U
          y h ρ)
        (wireProgram (a.main (Bridge.pkMap setup.pk)) []) (fun _ => none) []
        (a.initial.prod (SubState.basis (Database.empty :
          Database (closeRandomizerDomain (forgeryFrameDomain a)) DigestBits))).matrix ≤
      ((q : ℝ≥0∞) + 1) * (ENNReal.ofReal (6 * (1 + κ)) *
          deferredProjectedRun (closeRandomizerDomain (forgeryFrameDomain a)) address
            (suffixDomain (forgeryFrameDomain a)) setup servedLoadGuard
            (projectedLiveCharge (closeRandomizerDomain (forgeryFrameDomain a)) address setup s)
            (fun _ _ _ _ _ => 0) (wireProgram (a.main (Bridge.pkMap setup.pk)) [])
            (fun _ => none) []
            (a.initial.prod (SubState.basis (Database.empty :
              Database (closeRandomizerDomain (forgeryFrameDomain a)) DigestBits))).matrix +
        ENNReal.ofReal (kappaGuardRate κ * harmonic q + liveScale)) +
        ((2 : ℝ≥0∞) / 2 ^ 60 + 5 * q / 2 ^ 128) := by
  let F := forgeryFrameDomain a
  let D := closeRandomizerDomain F
  have inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D :=
    fun x => subset_closeRandomizerDomain F (Address.mem_forgeryFrameDomain a x)
  let scope : SigningScope D setup.pk (suffixDomain F) := wireSigningScope a setup.pk
  let p := wireProgram (a.main (Bridge.pkMap setup.pk)) []
  let start := a.initial.prod (SubState.basis (Database.empty : Database D DigestBits))
  have history : RecordedSigningHistory D setup (fun _ => none) (fun _ => none) []
      start.matrix := by
    have init := recordedSigningHistory_init D setup (A := QReg.of (Workspace B E)) a.initial
    rwa [compressedRuntime_init] at init
  have valid := wireProgram_forsTerminal_valid setup a
  have domain {W : QReg} (y : QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog) W)
      (framed : ∀ f, y.2.1.message.frame = some f → f ∈ referenceForgeryFrames a) :
      ∀ f sig, y.2.1.message.frame = some f → Signature.fromBytes? y.2.1.signature = some sig →
        Hashing.messageInput sig.randomizer setup.pk f ∈ D :=
    fun f sig hf _ => subset_closeRandomizerDomain F
      (messageInput_mem_forgeryFrameDomain (framed f hf) sig.randomizer setup.pk)
  have live := deferredProjectedRun_le_of_budget D inside address setup separated scope
    servedLoadGuard q s _ _ _ (forsHarmonicBudget D address setup scope κ q s inside hκ separated
      hs) _ (fun U y _ h ρ => if servedLoadGuard h then 0 else
        freshCoveredFinish D setup U y h ρ)
    (fun U y _ h => by simp)
    (fun U t c h ρ y _ ht _ hp hist => by
      obtain ⟨rfl, forge, log⟩ := y
      exact guardedFreshCoveredFinish_le_forsHarmonicValue D setup scope κ q s hκ hs _
        ⟨rfl, forge, log⟩ t c h ρ ht hist.total hp.1 (domain ⟨rfl, forge, log⟩ hp.2))
    (wireSigningScope_cover a setup.pk) (wireProgram_queryBound _ [] (cap _))
    (wireProgram_signingBound _ [] (cap _)) (t := 0) (by omega) (h := []) (by simp)
    (ρ := start) history valid
  have guarded := deferredProjectedRun_le_of_budget D inside address setup separated scope
    (fun _ => false) q s _ _ _ (projectedGuardBudget D address inside setup scope q s separated
      hs) _ (fun U y _ h ρ => if servedLoadGuard h then freshCoveredFinish D setup U y h ρ else 0)
    (fun U y _ h => by simp)
    (fun U t c h ρ y _ _ _ _ _ => by
      cases guard : servedLoadGuard h
      · simp
      · simp only [↓reduceIte]
        rw [projectedGuardValue_of_guard D setup scope q s t c guard, freshCoveredFinish]
        exact ENNReal.ofReal_le_ofReal (DSubInstrument.trace_re_branch_apply_le _ _ ρ.posSemidef))
    (wireSigningScope_cover a setup.pk) (wireProgram_queryBound _ [] (cap _))
    (wireProgram_signingBound _ [] (cap _)) (t := 0) (by omega) (h := []) (by simp)
    (ρ := start) history valid
  rw [zero_mul, add_zero] at guarded
  refine le_of_eq_of_le (deferredProjectedRun_eq_live_add_guard D address (suffixDomain F) setup
    _ p (fun _ => none) [] start.matrix) ?_
  calc
    _ ≤ (((q : ℝ≥0∞) + 1) * ENNReal.ofReal (kappaGuardRate κ * harmonic q + liveScale) +
          ((q : ℝ≥0∞) + 1) * ENNReal.ofReal (6 * (1 + κ)) *
            deferredProjectedRun D address (suffixDomain F) setup servedLoadGuard
              (projectedLiveCharge D address setup s) (fun _ _ _ _ _ => 0) p (fun _ => none) []
              start.matrix) +
        ((2 : ℝ≥0∞) / 2 ^ 60 + 5 * q / 2 ^ 128) :=
      add_le_add (live.trans (add_le_add (forsHarmonicValue_init_le D setup scope κ q s hκ _)
        le_rfl)) (guarded.trans (projectedGuardValue_init_le D setup scope q s hs _))
    _ = _ := by
      have regroup (Q C K R G : ℝ≥0∞) : Q * C + Q * K * R + G = Q * (K * R + C) + G := by ring
      exact regroup _ _ _ _ _

end wire

end SLHDSA.SHAKE128s.CanonicalOverlay
