/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.ProjectedPost

/-!
# Linear budgets for the deferred projected run

`deferredProjectedRun_le_of_budget` bounds the terminal payoff of the deferred projected run by a
budget at the start plus `K` times the run that pays the call charges. The budget `value` of a
branch reads the number `t` of direct calls already made, the nonce cache, the ledger and the
joint state. `ProjectedBudget` lists the comparisons it must satisfy on one step: a local
instrument does not raise it, a direct call raises it by at most `K` times the call charge while
spending one direct call, a repeated or invalid signing request relabels the workspace without a
new disclosure, and a first request pays for its fresh nonce and its reply.

A ledger accepted by `stop` ends both runs at every later call, so the comparisons at calls are
required only on live ledgers, and the horizon `s` bounds the ledger length along every branch
whose signing charge fits. The terminal payoff is compared with the budget through the recorded
signing history, which a direct call keeps on a publicly separated setup
(`RecordedSigningHistory.projectedPost_inl`).
-/

public section

open Quantum Matrix OracleComp IPFunctor
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumComp QuantumRuntime QuantumGame ForsCoverage NonceCache

variable {B : ℕ} (D : Finset Bytes)

/-- A bound on the remaining payoff of a branch of the projected run, read from the number of
direct calls made, the nonce cache, the ledger and the joint state. -/
abbrev ProjectedBound (D : Finset Bytes) :=
  ∀ (A : QReg), ℕ → NonceCache → List HashOutput → SubState (A × Database D DigestBits) → ℝ≥0∞

variable (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (address : QuantumGame.Address B → D)

/-- The one-step comparisons that make `value` a linear budget for the deferred projected run
with direct-call cap `q`, ledger horizon `s` and charge rate `K`. The counter `t` is the number of
direct calls already made. -/
structure ProjectedBudget (setup : Setup) {S : Finset Bytes} (scope : SigningScope D setup.pk S)
    (stop : List HashOutput → Bool) (q s : ℕ) (K : ℝ≥0∞)
    (charge : NonceCache → ProjectedWeight B D) (value : ProjectedBound D) : Prop where
  /-- A local instrument does not raise the budget when summed over its outcomes. -/
  local_le : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) t c h
      (ρ : SubState (A × Database D DigestBits)),
    (∑' z, value _ t c h
      (((LocalSig.Interp.instruments o).frame (Database D DigestBits)).post ρ z)) ≤
        value A t c h ρ
  /-- A live direct call spends one direct call and raises the budget by at most `K` times the
  charge of its input. -/
  direct_le : ∀ {A : QReg} (W : QReg)
      (e : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × W) t c h
      (ρ : SubState (A × Database D DigestBits)),
    t + 1 ≤ q → h.length ≤ s → stop h = false →
    value _ (t + 1) c h (projectedPost D address setup c.installed h (.inl ()) W e ρ ()) ≤
      value A t c h ρ + K * charge c h (.inl ()) (callInput e (Database D DigestBits) ρ.matrix)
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

/-- With no call charge and a terminal payoff that vanishes on zero, the run from the zero joint
state is zero. -/
theorem deferredProjectedRun_zero_of_finish_zero (S : Finset Bytes) (setup : Setup)
    (stop : List HashOutput → Bool) {Z : QReg → Type}
    (finish : ∀ U, Z U → NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database D DigestBits)) (U × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞)
    (finishZero : ∀ U y c h, finish U y c h 0 = 0) {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A)
    (c : NonceCache) (h : List HashOutput) :
    deferredProjectedRun D address S setup stop (fun _ _ _ _ => 0) finish x c h 0 = 0 := by
  induction x using QuantumComp.inductionOn generalizing c h with
  | pure A y => rw [deferredProjectedRun_pure, finishZero]
  | primBind A o k ih =>
    rw [deferredProjectedRun_primBind]
    simp only [map_zero, ih, tsum_zero]
  | queryBind A i W e k ih =>
    rw [deferredProjectedRun_queryBind]
    simp only [map_zero, ih, tsum_zero, add_zero, withSigningNonce_const, ite_self]

/-- **Linear budget for the deferred projected run.** On a publicly separated setup, the run that
pays `finish` at the leaves and no call charge is at most the budget at the start plus `K` times
the run that pays `charge` at the calls and no terminal payoff. Here `t + r ≤ q` reserves `r`
direct calls for the program and `|h| + n ≤ s` reserves its signing charge `n`. The terminal
payoff must vanish on zero and be bounded by the budget along the recorded signing history. -/
theorem deferredProjectedRun_le_of_budget (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    {S : Finset Bytes} (scope : SigningScope D setup.pk S) (stop : List HashOutput → Bool)
    (q s : ℕ) (K : ℝ≥0∞) (charge : NonceCache → ProjectedWeight B D) (value : ProjectedBound D)
    (budget : ProjectedBudget D inside address setup scope stop q s K charge value)
    {Z : QReg → Type} (P : NonceCache → ∀ U, Z U → Prop)
    (finish : ∀ U, Z U → NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database D DigestBits)) (U × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞)
    (finishZero : ∀ U y c h, finish U y c h 0 = 0)
    (finishBound : ∀ (U : QReg) t c h (ρ : SubState (U × Database D DigestBits)) y records,
      t ≤ q → h.length ≤ s → P c U y → RecordedSigningHistory D setup records c h ρ.matrix →
      finish U y c h ρ.matrix ≤ value U t c h ρ)
    {A : QReg}
    {p : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A}
    (cover : SigningFrameSupport scope.frames p) {t r n : ℕ}
    (direct : p.IsQueryBoundAt (.inl ()) r) (signing : p.IsQueryChargeBound signingCharge n)
    (hr : t + r ≤ q) {c : NonceCache} {h : List HashOutput} (hs : h.length + n ≤ s)
    {records : SigningRecords} {ρ : SubState (A × Database D DigestBits)}
    (history : RecordedSigningHistory D setup records c h ρ.matrix)
    (valid : DeferredHistoryValid setup P p c) :
    deferredProjectedRun D address S setup stop (fun _ _ _ _ => 0) finish p c h ρ.matrix ≤
      value A t c h ρ +
        K * deferredProjectedRun D address S setup stop charge (fun _ _ _ _ _ => 0) p c h
          ρ.matrix := by
  have zero {U : QReg} (x : QuantumComp LocalSig.instruments.{0}
      (referenceSpec (QuantumGame.Address B)) Z U) c' h' (σ : SubState (U × Database D DigestBits))
      (gone : σ.matrix = 0) :
      deferredProjectedRun D address S setup stop (fun _ _ _ _ => 0) finish x c' h' σ.matrix =
        0 := by
    rw [gone]
    exact deferredProjectedRun_zero_of_finish_zero D address S setup stop finish finishZero x c' h'
  induction cover generalizing t r n records c h with
  | pure y =>
    rw [deferredProjectedRun_pure]
    exact (finishBound _ t c h ρ y records (by omega) (by omega) valid history).trans le_self_add
  | primBind o k next ih =>
    rw [deferredProjectedRun_primBind, deferredProjectedRun_primBind]
    rw [isQueryBoundAt_primBind_iff] at direct
    rw [isQueryChargeBound_primBind_iff] at signing
    have each (b : LocalSig.instruments.Outcome o) :
        deferredProjectedRun D address S setup stop (fun _ _ _ _ => 0) finish (k b) c h
            (((LocalSig.Interp.instruments o).frame (Database D DigestBits)).post ρ b).matrix ≤
          value _ t c h (((LocalSig.Interp.instruments o).frame (Database D DigestBits)).post ρ b) +
            K * deferredProjectedRun D address S setup stop charge (fun _ _ _ _ _ => 0) (k b) c h
              (((LocalSig.Interp.instruments o).frame (Database D DigestBits)).post ρ
                b).matrix := by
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
      exact ih b allowed (direct b) (signing b) hr hs preserved (valid b allowed)
    simp only [DSubInstrument.matrix_post] at each
    calc
      _ ≤ ∑' b, (value _ t c h
            (((LocalSig.Interp.instruments o).frame (Database D DigestBits)).post ρ b) +
          K * deferredProjectedRun D address S setup stop charge (fun _ _ _ _ _ => 0) (k b) c h
            (((LocalSig.Interp.instruments o).frame (Database D DigestBits)).branch b
              ρ.matrix)) := tsum_le_tsum each
      _ ≤ _ := by
        rw [tsum_add, ENNReal.tsum_mul_left]
        exact add_le_add (budget.local_le o t c h ρ) le_rfl
  | queryBind i W e k permitted next ih =>
    rw [deferredProjectedRun_queryBind, deferredProjectedRun_queryBind]
    cases hstop : stop h
    swap
    · simp
    simp only [Bool.false_eq_true, ite_false, zero_add]
    simp only [← matrix_projectedPost D address]
    rw [isQueryBoundAt_queryBind_iff] at direct
    rw [isQueryChargeBound_queryBind_iff] at signing
    -- the continuation bound on one reply, given the history it reaches
    have descend (t' r' n' : ℕ) (c' : NonceCache)
        (hq : ∀ z, (k z).IsQueryBoundAt (.inl ()) r')
        (hn : ∀ z, (k z).IsQueryChargeBound signingCharge n') (ht : t' + r' ≤ q)
        (hl : ∀ z, (referenceLedger (QuantumGame.Address B) i z h).length + n' ≤ s) (z)
        (step : (projectedPost D address setup c'.installed h i W e ρ z).matrix ≠ 0 →
          cacheReplyAllowed setup i z c ∧ cacheAfterReply i z c = c' ∧
          ∃ rec, RecordedSigningHistory D setup rec c'
            (referenceLedger (QuantumGame.Address B) i z h)
            (projectedPost D address setup c'.installed h i W e ρ z).matrix) :
        deferredProjectedRun D address S setup stop (fun _ _ _ _ => 0) finish (k z) c'
            (referenceLedger (QuantumGame.Address B) i z h)
            (projectedPost D address setup c'.installed h i W e ρ z).matrix ≤
          value _ t' c' (referenceLedger (QuantumGame.Address B) i z h)
              (projectedPost D address setup c'.installed h i W e ρ z) +
            K * deferredProjectedRun D address S setup stop charge (fun _ _ _ _ _ => 0) (k z) c'
              (referenceLedger (QuantumGame.Address B) i z h)
              (projectedPost D address setup c'.installed h i W e ρ z).matrix := by
      by_cases gone : (projectedPost D address setup c'.installed h i W e ρ z).matrix = 0
      · exact (zero _ _ _ _ gone).le.trans zero_le
      obtain ⟨allowed, cache, rec, hist⟩ := step gone
      have follows := valid z allowed
      rw [cache] at follows
      exact ih z (replyAllowed_of_cacheReplyAllowed setup i z c allowed) (hq z) (hn z) ht
        (hl z) hist follows
    cases i with
    | inl u =>
      obtain ⟨hpos, cont⟩ := direct.1 rfl
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      simp only [portFrame_inl, withSigningNonce_none]
      have single (f : (referenceSpec (QuantumGame.Address B)).Result (.inl u) → ℝ≥0∞) :
          ∑' z, f z = f () := tsum_eq_single _ fun z ne => (ne rfl).elim
      rw [single, single]
      have hL (z : (referenceSpec (QuantumGame.Address B)).Result (.inl u)) :
          referenceLedger (QuantumGame.Address B) (.inl u) z h = h := referenceLedger_inl _ u z h
      have hd := descend (t + 1) r' n c (by simpa using cont) (by simpa using signing.2)
        (by omega) (fun z => by rw [hL]; omega)
        () fun _ =>
          ⟨cacheReplyAllowed_inl setup u _ c, cacheAfterReply_inl u _ c, records,
            by rw [hL ()]; exact history.projectedPost_inl D address separated⟩
      have hb := budget.direct_le W e t c h ρ (by omega) (by omega) hstop
      rw [hL ()] at hd ⊢
      calc
        _ ≤ _ := hd
        _ ≤ value _ t c h ρ + K * charge c h (.inl ()) (callInput e (Database D DigestBits)
              ρ.matrix) + K * _ := add_le_add hb le_rfl
        _ = _ := by rw [add_assoc, ← mul_add]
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
      simp only [hpost]
      -- a reply equal to a pure return after the relabelling, with no new disclosure
      have idle (z₀ : SigningResult)
          (same : ∀ z, (deferredPortPost inside setup (.inr request) W e c h ρ z).matrix =
            (SubInstrument.pure z₀ :
              SubInstrument ((Unit × W) × Database D DigestBits) _ SigningResult).branch z
              (((SubInstrument.relabel e).frame (compressedRuntime D DigestBits).D).branch ()
                ρ.matrix))
          (allow : cacheReplyAllowed setup (B := B) (.inr request) z₀ c)
          (cache : cacheAfterReply (B := B) (.inr request) z₀ c = c)
          (disclosures : servedDisclosures
            (referenceLedger (QuantumGame.Address B) (.inr request) z₀ h) = servedDisclosures h)
          (preserve : RecordedSigningHistory D setup records c
            (referenceLedger (QuantumGame.Address B) (.inr request) z₀ h)
            (deferredPortPost inside setup (.inr request) W e c h ρ z₀).matrix) :
          (∑' z, deferredProjectedRun D address S setup stop (fun _ _ _ _ => 0) finish (k z) c
            (referenceLedger (QuantumGame.Address B) (.inr request) z h)
            (deferredPortPost inside setup (.inr request) W e c h ρ z).matrix) ≤
          value _ t c h ρ + K * (charge c h (.inr request)
            (callInput e (Database D DigestBits) ρ.matrix) +
            ∑' z, deferredProjectedRun D address S setup stop charge (fun _ _ _ _ _ => 0) (k z) c
              (referenceLedger (QuantumGame.Address B) (.inr request) z h)
              (deferredPortPost inside setup (.inr request) W e c h ρ z).matrix) := by
        have single (f : (referenceSpec (QuantumGame.Address B)).Result (.inr request) → ℝ≥0∞)
            (hf : ∀ z, z ≠ z₀ → f z = 0) : ∑' z, f z = f z₀ :=
          tsum_eq_single (L := SummationFilter.unconditional SigningResult) z₀ hf
        rw [single (fun z => deferredProjectedRun D address S setup stop (fun _ _ _ _ => 0) finish
          (k z) c (referenceLedger (QuantumGame.Address B) (.inr request) z h)
          (deferredPortPost inside setup (.inr request) W e c h ρ z).matrix) fun z ne =>
            zero _ _ _ _ ((same z).trans (by rw [SubInstrument.branch_pure_of_ne ne]; rfl))]
        have hv := valid z₀ allow
        rw [cache] at hv
        have bound := ih z₀ (replyAllowed_of_cacheReplyAllowed setup (.inr request) z₀ c allow)
          (hq z₀) (hn z₀) hr (hl z₀) preserve hv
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
        exact bound.trans (add_le_add relabel'
          (mul_le_mul_right ((le_tsum
            (fun z : (referenceSpec (QuantumGame.Address B)).Result (.inr request) =>
              deferredProjectedRun D address S setup stop charge (fun _ _ _ _ _ => 0) (k z) c
                (referenceLedger (QuantumGame.Address B) (.inr request) z h)
                (deferredPortPost inside setup (.inr request) W e c h ρ z).matrix) z₀).trans
              le_add_self) K))
      cases hv : request.frame with
      | none =>
        simp only [portFrame_inr, hv, withSigningNonce_none]
        obtain ⟨same, allow, cache, ledger, kept⟩ :=
          history.invalidPort inside request W e hv
        exact idle _ same allow cache (by rw [ledger]) (by rwa [ledger])
      | some f =>
        simp only [portFrame_inr, hv]
        cases hc : c f with
        | some nonce =>
          rw [withSigningNonce_repeat hc, withSigningNonce_repeat hc]
          obtain ⟨z₀, same, allow, cache, disclosures, kept⟩ :=
            history.repeatPortStep inside request W e hv hc
          exact idle z₀ same allow cache disclosures kept
        | none =>
          let frame : scope.frames := ⟨f, permitted f hv⟩
          have upper := budget.fresh_le request W e t c h ρ frame hv hc
            (by omega) hstop
          have mem : f ∈ S := scope.tape frame.property
          rw [withSigningNonce_fresh mem hc] at upper
          rw [withSigningNonce_fresh mem hc, withSigningNonce_fresh mem hc]
          have each (v : Digest)
              (z : (referenceSpec (QuantumGame.Address B)).Result (.inr request)) :=
            descend t r (n - 1)
            (Function.update c f (some v)) hq hn hr hl z fun live => by
              simp only [hpost] at live ⊢
              exact history.freshPortStep inside request W e hv hc v
                (scope.raw f frame.property v) z live
          simp only [hpost] at each
          calc
            _ ≤ ∑' v, Pr{let y ← ($ᵗ Digest : ProbComp _)}[y = v] *
                  ((∑' z, value _ t (Function.update c f (some v))
                    (referenceLedger (QuantumGame.Address B) (.inr request) z h)
                    (deferredPortPost inside setup (.inr request) W e
                      (Function.update c f (some v)) h ρ z)) +
                  K * ∑' z, deferredProjectedRun D address S setup stop charge
                    (fun _ _ _ _ _ => 0) (k z) (Function.update c f (some v))
                    (referenceLedger (QuantumGame.Address B) (.inr request) z h)
                    (deferredPortPost inside setup (.inr request) W e
                      (Function.update c f (some v)) h ρ z).matrix) := by
              refine tsum_le_tsum fun v => mul_le_mul_right ?_ _
              rw [← ENNReal.tsum_mul_left, ← tsum_add]
              exact tsum_le_tsum (each v)
            _ ≤ _ := by
              have split (w a b : Digest → ℝ≥0∞) :
                  ∑' v, w v * (a v + K * b v) = ∑' v, w v * a v + K * ∑' v, w v * b v := by
                rw [← ENNReal.tsum_mul_left, ← tsum_add]
                congr 1
                funext v
                ring
              rw [split]
              exact add_le_add upper (mul_le_mul_right (tsum_le_tsum fun v =>
                mul_le_mul_right le_add_self _) K)

end SLHDSA.SHAKE128s.CanonicalOverlay
