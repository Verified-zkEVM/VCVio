/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.ProjectedBudget
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LiveBudget

/-!
# Call charges of the deferred projected run

The deferred projected run with no terminal payoff sums its call charges along every branch.

* `deferredProjectedRun_charge_le`: the run is monotone and subadditive in the charge on positive
  call inputs, and stopping at more ledgers only lowers it.
* `deferredProjectedRun_charge_le_of_budget`: the run is at most a budget at the start when every
  live direct call pays its charge out of the budget (`ProjectedChargeBudget`). The
  local-instrument, relabelling and fresh-request comparisons (`local_le`, `relabel_le`,
  `fresh_le`) are those of `ProjectedBudget`.
* `projectedLiveCharge`: the live FORS charge of a direct call, the live ledger mean at the
  ledger horizon times the row weight (`directRowWeight`) of the call input on the
  message-digest eligible addresses.
-/

public section

open Quantum Matrix OracleComp IPFunctor
open scoped ENNReal ComplexOrder

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumComp QuantumRuntime QuantumGame ForsCoverage NonceCache

variable {B : ℕ} (D : Finset Bytes)

variable (address : QuantumGame.Address B → D)
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)

/-- **Charge comparison.** If a charge is at most `k` times a first charge plus a second charge on
positive call inputs, and the two other runs stop only where the first does, then the run of the
charge is at most `k` times the run of the first charge plus the run of the second. -/
theorem deferredProjectedRun_charge_le (S : Finset Bytes)
    {stop stop₁ stop₂ : List HashOutput → Bool}
    (live₁ : ∀ h, stop h = false → stop₁ h = false)
    (live₂ : ∀ h, stop h = false → stop₂ h = false)
    {charge charge₁ charge₂ : NonceCache → ProjectedWeight B D} (k : ℝ≥0∞)
    (split : ∀ c h i σ, σ.PosSemidef → charge c h i σ ≤ k * charge₁ c h i σ + charge₂ c h i σ)
    {Z : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A)
    (c : NonceCache) (h : List HashOutput)
    {ρ : Matrix (A × QReg.of (Database D DigestBits)) (A × QReg.of (Database D DigestBits)) ℂ}
    (positive : ρ.PosSemidef) :
    deferredProjectedRun D address S setup stop charge (fun _ _ _ _ _ => 0) x c h ρ ≤
      k * deferredProjectedRun D address S setup stop₁ charge₁ (fun _ _ _ _ _ => 0) x c h ρ +
        deferredProjectedRun D address S setup stop₂ charge₂ (fun _ _ _ _ _ => 0) x c h ρ := by
  induction x using QuantumComp.inductionOn generalizing c h with
  | pure A y => simp only [deferredProjectedRun_pure, mul_zero, add_zero, le_refl]
  | primBind A o k' ih =>
    simp only [deferredProjectedRun_primBind]
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    exact tsum_le_tsum fun b =>
      ih b c h (((LocalSig.Interp.instruments o).frame
        (Database D DigestBits)).posSemidef_branch_apply b positive)
  | queryBind A i W e k' ih =>
    simp only [deferredProjectedRun_queryBind]
    cases hstop : stop h
    · rw [live₁ h hstop, live₂ h hstop]
      simp only [Bool.false_eq_true, ite_false]
      rw [← withSigningNonce_mul_left, ← withSigningNonce_add]
      refine withSigningNonce_mono _ _ _ fun c' => ?_
      have hc := split c' h i _ (posSemidef_callInput e positive)
      have hn := tsum_le_tsum fun r => ih r c' (referenceLedger _ i r h)
        (((QuantumRuntime.mk (QReg.of (Database D DigestBits)) (SubState.basis Database.empty)
          (projectedSteps D address setup (installed c') h)).queryStep i W e
          ).posSemidef_branch_apply r positive)
      rw [tsum_add, ENNReal.tsum_mul_left] at hn
      calc
        _ ≤ (k * charge₁ c' h i (callInput e (QReg.of (Database D DigestBits)) ρ) +
              charge₂ c' h i (callInput e (QReg.of (Database D DigestBits)) ρ)) +
            (k * _ + _) := add_le_add hc hn
        _ = _ := by ring
    · simp

/-- The one-step comparisons that make `value` pay the charges of the deferred projected run with
direct-call cap `q` and ledger horizon `s`. The counter `t` is the number of direct calls already
made. A live direct call pays its charge out of the budget; a signing call carries no charge. -/
structure ProjectedChargeBudget {S : Finset Bytes}
    (scope : SigningScope D setup.pk S) (stop : List HashOutput → Bool) (q s : ℕ)
    (charge : NonceCache → ProjectedWeight B D) (value : ProjectedBound D) : Prop where
  /-- A direct call on the zero input carries no charge. -/
  direct_zero : ∀ c h, charge c h (.inl ()) 0 = 0
  /-- A signing call carries no charge. -/
  signing_zero : ∀ c h m σ, charge c h (.inr m) σ = 0
  /-- A local instrument does not raise the budget when summed over its outcomes. -/
  local_le : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) t c h
      (ρ : SubState (A × Database D DigestBits)),
    (∑' z, value _ t c h
      (((LocalSig.Interp.instruments o).frame (Database D DigestBits)).post ρ z)) ≤
        value A t c h ρ
  /-- A live direct call spends one direct call and pays the charge of its input. -/
  direct_le : ∀ {A : QReg} (W : QReg)
      (e : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × W) t c h
      (ρ : SubState (A × Database D DigestBits)),
    t + 1 ≤ q → h.length ≤ s → stop h = false →
    value _ (t + 1) c h (projectedPost D address setup c.installed h (.inl ()) W e ρ ()) +
        charge c h (.inl ()) (callInput e (Database D DigestBits) ρ.matrix) ≤ value A t c h ρ
  /-- A live repeated or invalid signing request relabels the workspace and extends the ledger
  without a new disclosure. -/
  relabel_le : ∀ {A : QReg} (W : QReg) (e : A ≃ Unit × W) t c h h'
      (ρ : SubState (A × Database D DigestBits)),
    stop h = false → h'.length ≤ s → servedDisclosures h' = servedDisclosures h →
    h.length ≤ h'.length →
    value (QReg.of (Unit × W)) t c h'
      (((SubInstrument.relabel e).frame (Database D DigestBits)).post ρ ()) ≤ value A t c h ρ
  /-- A live first request for a frame pays for its fresh nonce and its replies. -/
  fresh_le : ∀ {A : QReg} (m : Message) (W : QReg) (e : A ≃ Unit × W) t c h
      (ρ : SubState (A × Database D DigestBits)) (f : scope.frames),
    m.frame = some f.val → c f.val = none → h.length + 1 ≤ s → stop h = false →
    (withSigningNonce S c (some f.val) fun c' => ∑' z,
      value _ t c' (referenceLedger (QuantumGame.Address B) (.inr m) z h)
        (deferredPortPost inside setup (.inr m) W e c' h ρ z)) ≤ value A t c h ρ

/-- With a charge that vanishes on the zero input, the run from the zero joint state is zero. -/
theorem deferredProjectedRun_charge_zero (S : Finset Bytes) (stop : List HashOutput → Bool)
    (charge : NonceCache → ProjectedWeight B D) (zero : ∀ c h i, charge c h i 0 = 0)
    {Z : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A)
    (c : NonceCache) (h : List HashOutput) :
    deferredProjectedRun D address S setup stop charge (fun _ _ _ _ _ => 0) x c h 0 = 0 := by
  induction x using QuantumComp.inductionOn generalizing c h with
  | pure A y => rw [deferredProjectedRun_pure]
  | primBind A o k ih =>
    rw [deferredProjectedRun_primBind]
    simp only [map_zero, ih, tsum_zero]
  | queryBind A i W e k ih =>
    rw [deferredProjectedRun_queryBind]
    simp only [map_zero, ih, tsum_zero, add_zero, zero, withSigningNonce_const, ite_self]

/-- **Charge budget for the deferred projected run.** On a publicly separated setup, the run that
pays `charge` at the calls and no terminal payoff is at most the budget at the start. Here
`t + r ≤ q` reserves `r` direct calls for the program and `|h| + n ≤ s` reserves its signing
charge `n`. -/
theorem deferredProjectedRun_charge_le_of_budget
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {S : Finset Bytes} (scope : SigningScope D setup.pk S) (stop : List HashOutput → Bool)
    (q s : ℕ) (charge : NonceCache → ProjectedWeight B D) (value : ProjectedBound D)
    (budget : ProjectedChargeBudget D address inside setup scope stop q s charge value)
    {Z : QReg → Type} {A : QReg}
    {p : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A}
    (cover : SigningFrameSupport scope.frames p) {t r n : ℕ}
    (direct : p.IsQueryBoundAt (.inl ()) r) (signing : p.IsQueryChargeBound signingCharge n)
    (hr : t + r ≤ q) {c : NonceCache} {h : List HashOutput} (hs : h.length + n ≤ s)
    {records : SigningRecords} {ρ : SubState (A × Database D DigestBits)}
    (history : RecordedSigningHistory D setup records c h ρ.matrix) :
    deferredProjectedRun D address S setup stop charge (fun _ _ _ _ _ => 0) p c h ρ.matrix ≤
      value A t c h ρ := by
  have chargeZero : ∀ c h i, charge c h i 0 = 0 := by
    intro c h i
    cases i with
    | inl u => exact budget.direct_zero c h
    | inr m => exact budget.signing_zero c h m 0
  have zero {U : QReg} (x : QuantumComp LocalSig.instruments.{0}
      (referenceSpec (QuantumGame.Address B)) Z U) c' h' (σ : SubState (U × Database D DigestBits))
      (gone : σ.matrix = 0) :
      deferredProjectedRun D address S setup stop charge (fun _ _ _ _ _ => 0) x c' h' σ.matrix =
        0 := by
    rw [gone]
    exact deferredProjectedRun_charge_zero D address setup S stop charge chargeZero x c' h'
  induction cover generalizing t r n records c h with
  | pure y =>
    rw [deferredProjectedRun_pure]
    exact zero_le
  | primBind o k next ih =>
    rw [deferredProjectedRun_primBind]
    rw [isQueryBoundAt_primBind_iff] at direct
    rw [isQueryChargeBound_primBind_iff] at signing
    have each (b : LocalSig.instruments.Outcome o) :
        deferredProjectedRun D address S setup stop charge (fun _ _ _ _ _ => 0) (k b) c h
            (((LocalSig.Interp.instruments o).frame (Database D DigestBits)).post ρ b).matrix ≤
          value _ t c h
            (((LocalSig.Interp.instruments o).frame (Database D DigestBits)).post ρ b) := by
      let post := ((LocalSig.Interp.instruments o).frame (Database D DigestBits)).post ρ b
      by_cases gone : post.matrix = 0
      · exact (zero (k b) c h post gone).le.trans zero_le
      have allowed : (LocalSig.Interp.instruments o).branch b ≠ 0 := by
        intro absent
        exact gone (by rw [DSubInstrument.matrix_post, DSubInstrument.branch_frame_apply,
          absent, MatrixMap.amplify_zero, LinearMap.zero_apply])
      let op := LocalSig.Interp.instruments o
      let step : SubInstrument _ _ Unit := SubInstrument.ofMap (op.branch b)
        (op.isCP_branch b) (op.isCPTNIFamily.isTNI b)
      have preserved := history.localPost step ()
      have same : ((step.frame (compressedRuntime D DigestBits).D).post ρ ()).matrix =
          post.matrix := by
        rw [DSubInstrument.matrix_post, DSubInstrument.matrix_post,
          DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply,
          SubInstrument.branch_ofMap]
      rw [same] at preserved
      exact ih b allowed (direct b) (signing b) hr hs preserved
    simp only [DSubInstrument.matrix_post] at each
    exact (tsum_le_tsum each).trans (budget.local_le o t c h ρ)
  | queryBind i W e k permitted next ih =>
    rw [deferredProjectedRun_queryBind]
    cases hstop : stop h
    swap
    · simp
    simp only [Bool.false_eq_true, ite_false]
    simp only [← matrix_projectedPost D address]
    rw [isQueryBoundAt_queryBind_iff] at direct
    rw [isQueryChargeBound_queryBind_iff] at signing
    -- the continuation bound on one reply, given the history it reaches
    have descend (t' r' n' : ℕ) (c' : NonceCache)
        (hq : ∀ z, (k z).IsQueryBoundAt (.inl ()) r')
        (hn : ∀ z, (k z).IsQueryChargeBound signingCharge n') (ht : t' + r' ≤ q)
        (hl : ∀ z, (referenceLedger (QuantumGame.Address B) i z h).length + n' ≤ s) (z)
        (step : (projectedPost D address setup c'.installed h i W e ρ z).matrix ≠ 0 →
          cacheReplyAllowed setup i z c ∧ ∃ rec, RecordedSigningHistory D setup rec c'
            (referenceLedger (QuantumGame.Address B) i z h)
            (projectedPost D address setup c'.installed h i W e ρ z).matrix) :
        deferredProjectedRun D address S setup stop charge (fun _ _ _ _ _ => 0) (k z) c'
            (referenceLedger (QuantumGame.Address B) i z h)
            (projectedPost D address setup c'.installed h i W e ρ z).matrix ≤
          value _ t' c' (referenceLedger (QuantumGame.Address B) i z h)
            (projectedPost D address setup c'.installed h i W e ρ z) := by
      by_cases gone : (projectedPost D address setup c'.installed h i W e ρ z).matrix = 0
      · exact (zero _ _ _ _ gone).le.trans zero_le
      obtain ⟨allowed, rec, hist⟩ := step gone
      exact ih z (replyAllowed_of_cacheReplyAllowed setup i z c allowed) (hq z) (hn z) ht (hl z)
        hist
    cases i with
    | inl u =>
      obtain ⟨hpos, cont⟩ := direct.1 rfl
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      simp only [portFrame_inl, withSigningNonce_none]
      have single (f : (referenceSpec (QuantumGame.Address B)).Result (.inl u) → ℝ≥0∞) :
          ∑' z, f z = f () := tsum_eq_single _ fun z ne => (ne rfl).elim
      rw [single]
      have hL (z : (referenceSpec (QuantumGame.Address B)).Result (.inl u)) :
          referenceLedger (QuantumGame.Address B) (.inl u) z h = h := referenceLedger_inl _ u z h
      have hd := descend (t + 1) r' n c (by simpa using cont) (by simpa using signing.2)
        (by omega) (fun z => by rw [hL]; omega)
        () fun _ => ⟨cacheReplyAllowed_inl setup u _ c, records,
          by rw [hL ()]; exact history.projectedPost_inl D address separated⟩
      have hb := budget.direct_le W e t c h ρ (by omega) (by omega) hstop
      rw [hL ()] at hd ⊢
      calc
        _ ≤ charge c h (.inl ()) (callInput e (Database D DigestBits) ρ.matrix) +
            value _ (t + 1) c h (projectedPost D address setup c.installed h (.inl ()) W e ρ ()) :=
          add_le_add le_rfl hd
        _ ≤ _ := by rw [add_comm]; exact hb
    | inr request =>
      have hq := direct.2 (by simp)
      have hn : ∀ z, (k z).IsQueryChargeBound signingCharge (n - 1) := signing.2
      have spos : 1 ≤ n := signing.1
      have hl (z : (referenceSpec (QuantumGame.Address B)).Result (.inr request)) :
          (referenceLedger (QuantumGame.Address B) (.inr request) z h).length + (n - 1) ≤ s := by
        have := (length_referenceLedger_le (.inr request) z h).2
        omega
      have hpost (c' : NonceCache)
          (z : (referenceSpec (QuantumGame.Address B)).Result (.inr request)) :
          projectedPost D address setup c'.installed h (.inr request) W e ρ z =
            deferredPortPost inside setup (.inr request) W e c' h ρ z :=
        projectedPost_inr_eq_deferredPortPost D inside address setup c' h request W e ρ z
      simp only [hpost, budget.signing_zero, zero_add]
      -- a reply equal to a pure return after the relabelling, with no new disclosure
      have idle (z₀ : SigningResult)
          (same : ∀ z, (deferredPortPost inside setup (.inr request) W e c h ρ z).matrix =
            (SubInstrument.pure z₀ :
              SubInstrument ((Unit × W) × Database D DigestBits) _ SigningResult).branch z
              (((SubInstrument.relabel e).frame (compressedRuntime D DigestBits).D).branch ()
                ρ.matrix))
          (allow : cacheReplyAllowed setup (B := B) (.inr request) z₀ c)
          (disclosures : servedDisclosures
            (referenceLedger (QuantumGame.Address B) (.inr request) z₀ h) = servedDisclosures h)
          (preserve : RecordedSigningHistory D setup records c
            (referenceLedger (QuantumGame.Address B) (.inr request) z₀ h)
            (deferredPortPost inside setup (.inr request) W e c h ρ z₀).matrix) :
          (∑' z, deferredProjectedRun D address S setup stop charge (fun _ _ _ _ _ => 0) (k z) c
            (referenceLedger (QuantumGame.Address B) (.inr request) z h)
            (deferredPortPost inside setup (.inr request) W e c h ρ z).matrix) ≤
          value _ t c h ρ := by
        have single (f : (referenceSpec (QuantumGame.Address B)).Result (.inr request) → ℝ≥0∞)
            (hf : ∀ z, z ≠ z₀ → f z = 0) : ∑' z, f z = f z₀ :=
          tsum_eq_single (L := SummationFilter.unconditional SigningResult) z₀ hf
        rw [single (fun z => deferredProjectedRun D address S setup stop charge
          (fun _ _ _ _ _ => 0) (k z) c (referenceLedger (QuantumGame.Address B) (.inr request) z h)
          (deferredPortPost inside setup (.inr request) W e c h ρ z).matrix) fun z ne =>
            zero _ _ _ _ ((same z).trans (by rw [SubInstrument.branch_pure_of_ne ne]; rfl))]
        have bound := ih z₀ (replyAllowed_of_cacheReplyAllowed setup (.inr request) z₀ c allow)
          (hq z₀) (hn z₀) hr (hl z₀) preserve
        have eq : deferredPortPost inside setup (.inr request) W e c h ρ z₀ =
            ((SubInstrument.relabel e).frame (Database D DigestBits)).post ρ () := by
          apply SubState.ext
          rw [DSubInstrument.matrix_post, same z₀, SubInstrument.branch_pure_self]
          rfl
        have lengths := length_referenceLedger_le (B := B) (.inr request) z₀ h
        have relabel := budget.relabel_le W e t c h _ ρ hstop (by have := hl z₀; omega)
          disclosures lengths.1
        have relabel' : value _ t c (referenceLedger (QuantumGame.Address B) (.inr request) z₀ h)
            (deferredPortPost inside setup (.inr request) W e c h ρ z₀) ≤ value _ t c h ρ := by
          rw [eq]
          exact relabel
        exact bound.trans relabel'
      cases hv : request.frame with
      | none =>
        simp only [portFrame_inr, hv, withSigningNonce_none]
        obtain ⟨same, allow, -, ledger, kept⟩ := history.invalidPort inside request W e hv
        exact idle _ same allow (by rw [ledger]) (by rwa [ledger])
      | some f =>
        simp only [portFrame_inr, hv]
        cases hc : c f with
        | some nonce =>
          rw [withSigningNonce_repeat hc]
          obtain ⟨z₀, same, allow, -, disclosures, kept⟩ :=
            history.repeatPortStep inside request W e hv hc
          exact idle z₀ same allow disclosures kept
        | none =>
          let frame : scope.frames := ⟨f, permitted f hv⟩
          have upper := budget.fresh_le request W e t c h ρ frame hv hc (by omega) hstop
          have mem : f ∈ S := scope.tape frame.property
          rw [withSigningNonce_fresh mem hc] at upper
          rw [withSigningNonce_fresh mem hc]
          have each (v : Digest)
              (z : (referenceSpec (QuantumGame.Address B)).Result (.inr request)) :=
            descend t r (n - 1)
            (Function.update c f (some v)) hq hn hr hl z fun live => by
              simp only [hpost] at live ⊢
              obtain ⟨allow, -, hist⟩ := history.freshPortStep inside request W e hv hc v
                (scope.raw f frame.property v) z live
              exact ⟨allow, hist⟩
          simp only [hpost] at each
          exact (tsum_le_tsum fun v => mul_le_mul_right (tsum_le_tsum (each v)) _).trans upper

/-! ## The live FORS charge -/

/-- The live FORS charge of a direct call: the live ledger mean `liveMean (s - |h|) h` times the
row weight of the call input on the addresses that are message-digest eligible at the cache.
Signing calls are not charged. -/
noncomputable def projectedLiveCharge (s : ℕ) : NonceCache → ProjectedWeight B D :=
  fun c h i σ => ENNReal.ofReal (liveMean (s - h.length) h) *
    directRowWeight D (fun x => address x ∈ messageEligible D setup.pk c) h i σ

/-- The live charge is the live ledger mean times the eligible row weight. -/
theorem projectedLiveCharge_apply (s : ℕ) (c : NonceCache) (h : List HashOutput)
    (i : (referenceSpec (QuantumGame.Address B)).Port)
    (σ : Matrix ((referenceSpec (QuantumGame.Address B)).In i × Database D DigestBits)
      ((referenceSpec (QuantumGame.Address B)).In i × Database D DigestBits) ℂ) :
    projectedLiveCharge D address setup s c h i σ = ENNReal.ofReal (liveMean (s - h.length) h) *
      directRowWeight D (fun x => address x ∈ messageEligible D setup.pk c) h i σ := by
  unfold projectedLiveCharge
  rfl

/-- A direct call pays the live ledger mean times its eligible row weight. -/
@[simp]
theorem projectedLiveCharge_inl (s : ℕ) (c : NonceCache) (h : List HashOutput) (u : Unit)
    (σ : Matrix ((referenceSpec (QuantumGame.Address B)).In (.inl u) × Database D DigestBits)
      ((referenceSpec (QuantumGame.Address B)).In (.inl u) × Database D DigestBits) ℂ) :
    projectedLiveCharge D address setup s c h (.inl u) σ =
      ENNReal.ofReal (liveMean (s - h.length) h) *
        QuantumRuntime.rowWeight (fun x : QuantumGame.Address B × DigestBits =>
          address x.1 ∈ messageEligible D setup.pk c) σ := by
  unfold projectedLiveCharge
  rfl

/-- A signing call is not charged. -/
@[simp]
theorem projectedLiveCharge_inr (s : ℕ) (c : NonceCache) (h : List HashOutput) (m : Message)
    (σ : Matrix ((referenceSpec (QuantumGame.Address B)).In (.inr m) × Database D DigestBits)
      ((referenceSpec (QuantumGame.Address B)).In (.inr m) × Database D DigestBits) ℂ) :
    projectedLiveCharge D address setup s c h (.inr m) σ = 0 := by
  unfold projectedLiveCharge
  exact mul_zero _

end SLHDSA.SHAKE128s.CanonicalOverlay
