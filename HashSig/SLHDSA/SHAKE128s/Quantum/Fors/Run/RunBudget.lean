/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunState
public import VCVio.Quantum.Comp.HistoryInvariant
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunState
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.History
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Wire
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.SigningFrameDomain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls

/-!
# Continuation budgets for the stopped deferred signing run

Local bounds apply to actual instrument posts. The induction reserves one
direct unit for a direct call and one disclosure for a frame's first request.
It carries the recorded signing history and a terminal postcondition through
each surviving outcome.
-/

public section

open Quantum OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay
open QuantumComp QuantumGame ForsCoverage

variable {B : ℕ} {D : Finset Bytes}

/-- The database and workspace after one source port, on its actual reply. -/
noncomputable def deferredPortPost (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port)
    (W : QReg) (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × W)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × Database D DigestBits))
    (z : (referenceSpec (QuantumGame.Address B)).Result i) :
    SubState (QReg.of ((referenceSpec (QuantumGame.Address B)).Out i × W) ×
      Database D DigestBits) :=
  ((compressedRuntime D DigestBits).run₂ .instruments
    (coveragePort D inside setup c.installed i W e h)).post ρ z

/-- A budget on a branch with a remaining direct-query cap and disclosure horizon. -/
abbrev DeferredBound (D : Finset Bytes) :=
  ∀ (A : QReg), ℕ → ℕ → NonceCache → List HashOutput →
    SubState (A × Database D DigestBits) → ℝ≥0∞

/-- The local comparisons needed to sum a continuation bound over the stopped run. -/
structure DeferredBudget (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) {S : Finset Bytes} (scope : SigningScope D setup.pk S) where
  /-- The upper bound on the remaining payoff. -/
  value : DeferredBound D
  /-- Local operations contract the bound when summed over their outcomes. -/
  local_le : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) r n c h
      (ρ : SubState (A × Database D DigestBits)),
    (∑' z, value _ r n c h
      (((LocalSig.Interp.instruments o).frame (Database D DigestBits)).post ρ z)) ≤
        value A r n c h ρ
  /-- A direct query uses one unit of the direct-query cap. -/
  direct_le : ∀ {A : QReg} (W : QReg) (e : A ≃
      (referenceSpec (QuantumGame.Address B)).In (.inl ()) × W)
      r n c h (ρ : SubState (A × Database D DigestBits)),
    n ≤ 2 ^ 64 → servedLoadGuard h = false →
    value _ r n c h (deferredPortPost inside setup (.inl ()) W e c h ρ ()) ≤
      value A (r + 1) n c h ρ
  /-- An invalid or repeated request relabels the workspace without a new disclosure. -/
  relabel_le : ∀ {A : QReg} (W : QReg) (e : A ≃ Unit × W)
      r n c h h' (ρ : SubState (A × Database D DigestBits)),
    servedDisclosures h' = servedDisclosures h →
    value (QReg.of (Unit × W)) r n c h'
      (((SubInstrument.relabel e).frame (Database D DigestBits)).post ρ ()) ≤
        value A r n c h ρ
  /-- A fresh request spends one disclosure. Sum over its fresh nonce and actual replies. -/
  fresh_le : ∀ {A : QReg} (m : Message) (W : QReg) (e : A ≃ Unit × W)
      r n c h (ρ : SubState (A × Database D DigestBits)) (f : scope.frames),
    m.frame = some f.val → c f.val = none → n + 1 ≤ 2 ^ 64 → servedLoadGuard h = false →
    (withSigningNonce S c (some f.val) fun c' => ∑' z,
      value _ r n c' (referenceLedger (QuantumGame.Address B) (.inr m) z h)
        (deferredPortPost inside setup (.inr m) W e c' h ρ z)) ≤
      value A r (n + 1) c h ρ

/-- A terminal predicate holds along the replies and cache updates of the
deferred run. -/
abbrev DeferredHistoryValid {Z : QReg → Type} {A : QReg} (setup : Setup)
    (P : NonceCache → ∀ U, Z U → Prop)
    (p : QuantumComp LocalSig.instruments (referenceSpec (QuantumGame.Address B)) Z A)
    (c : NonceCache) : Prop :=
  QuantumComp.HistoryValid (fun _ _ h => h) cacheAfterReply
    (fun o b _ => (LocalSig.Interp.instruments o).branch b ≠ 0)
    (cacheReplyAllowed setup) P p c

/-- The stopped run is bounded by any continuation budget with the specified
local comparisons and terminal estimates. The source signing cap bounds the
number of disclosures even when repeat and invalid requests leave the horizon unchanged. -/
theorem stoppedDeferredMemoRun_le_of_budget
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup) {S : Finset Bytes}
    (scope : SigningScope D setup.pk S) (budget : DeferredBudget inside setup scope)
    {Z : QReg → Type} {A : QReg}
    (P : NonceCache → ∀ U, Z U → Prop)
    (atStop : ∀ U : QReg, SubState (U × Database D DigestBits) → ℝ≥0∞)
    (finish : CoveragePayoff D Z)
    (stopTrace : ∀ U ρ, atStop U ρ ≤ ENNReal.ofReal ρ.matrix.trace.re)
    (finishTrace : ∀ U y h ρ, finish U y h ρ ≤ ENNReal.ofReal ρ.matrix.trace.re)
    (stopBound : ∀ U r n c h ρ, servedLoadGuard h = true →
      atStop U ρ ≤ budget.value U r n c h ρ)
    (finishBound : ∀ U r n c h ρ y records, n ≤ 2 ^ 64 → servedLoadGuard h = false →
      P c U y → RecordedSigningHistory D setup records c h ρ.matrix →
      finish U y h ρ ≤ budget.value U r n c h ρ)
    {p : QuantumComp LocalSig.instruments (referenceSpec (QuantumGame.Address B)) Z A}
    (cover : SigningFrameSupport scope.frames p) {r s n : ℕ}
    (direct : p.IsQueryBoundAt (.inl ()) r) (signing : p.IsQueryChargeBound signingCharge s)
    (horizon : s ≤ n) (cap : n ≤ 2 ^ 64)
    {c : NonceCache} {h : List HashOutput} {records : SigningRecords}
    {ρ : SubState (A × Database D DigestBits)}
    (history : RecordedSigningHistory D setup records c h ρ.matrix)
    (valid : DeferredHistoryValid setup P p c) :
    stoppedDeferredMemoRun D inside setup (compressedRuntime D DigestBits) S servedLoadGuard
      atStop finish p c h ρ ≤ budget.value A r n c h ρ := by
  classical
  let R := compressedRuntime D DigestBits
  let run {A : QReg} (p : QuantumComp LocalSig.instruments
      (referenceSpec (QuantumGame.Address B)) Z A) c h ρ :=
    stoppedDeferredMemoRun D inside setup R S servedLoadGuard atStop finish p c h ρ
  have zero {U : QReg} (x : QuantumComp LocalSig.instruments
      (referenceSpec (QuantumGame.Address B)) Z U) c h
      (σ : SubState (U × Database D DigestBits)) (gone : σ.matrix = 0) : run x c h σ = 0 := by
    apply le_antisymm _ zero_le
    exact (stoppedDeferredMemoRun_le_trace D inside setup R S servedLoadGuard atStop finish
      stopTrace finishTrace x c h σ).trans_eq (by rw [gone, Matrix.trace_zero,
        Complex.zero_re, ENNReal.ofReal_zero])
  change run p c h ρ ≤ _
  induction cover generalizing r s n records c h with
  | pure y =>
    dsimp only [run]
    rw [stoppedDeferredMemoRun_pure]
    cases guard : servedLoadGuard h
    · simpa only [guard, Bool.false_eq_true, ite_false] using
        finishBound _ r n c h ρ y records cap guard valid history
    · simpa only [guard, ite_true] using stopBound _ r n c h ρ guard
  | primBind o k next ih =>
    dsimp only [run]
    rw [stoppedDeferredMemoRun_primBind]
    cases guard : servedLoadGuard h
    · simp only [Bool.false_eq_true, ite_false]
      rw [isQueryBoundAt_primBind_iff] at direct
      rw [isQueryChargeBound_primBind_iff] at signing
      refine (tsum_le_tsum fun b => ?_).trans (budget.local_le o r n c h ρ)
      let post := ((LocalSig.Interp.instruments o).frame R.D).post ρ b
      by_cases gone : post.matrix = 0
      · exact (zero (k b) c h post gone).le.trans zero_le
      · have allowed : (LocalSig.Interp.instruments o).branch b ≠ 0 := by
          intro absent
          exact gone (by rw [DSubInstrument.matrix_post, DSubInstrument.branch_frame_apply,
            absent, MatrixMap.amplify_zero, LinearMap.zero_apply])
        let op := LocalSig.Interp.instruments o
        let step : SubInstrument _ _ Unit := SubInstrument.ofMap (op.branch b)
          (op.isCP_branch b) (op.isCPTNIFamily.isTNI b)
        have preserved := history.localPost step ()
        have same : ((step.frame R.D).post ρ ()).matrix = post.matrix := by
          rw [DSubInstrument.matrix_post, DSubInstrument.matrix_post,
            DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply,
            SubInstrument.branch_ofMap]
        rw [same] at preserved
        exact ih b allowed (direct b) (signing b) horizon cap preserved (valid b allowed)
    · simpa only [guard, ite_true] using stopBound _ r n c h ρ guard
  | queryBind i W e k permitted next ih =>
    dsimp only [run]
    rw [stoppedDeferredMemoRun_queryBind]
    cases guard : servedLoadGuard h
    · simp only [Bool.false_eq_true, ite_false]
      rw [isQueryBoundAt_queryBind_iff] at direct
      rw [isQueryChargeBound_queryBind_iff] at signing
      let post c' z := deferredPortPost inside setup i W e c' h ρ z
      have descend (r' s' n' : ℕ) (c' : NonceCache)
          (hq : ∀ z, (k z).IsQueryBoundAt (.inl ()) r')
          (hs : ∀ z, (k z).IsQueryChargeBound signingCharge s')
          (hn : s' ≤ n') (hn' : n' ≤ 2 ^ 64)
          (step : ∀ z, (post c' z).matrix ≠ 0 →
            cacheReplyAllowed setup i z c ∧ cacheAfterReply i z c = c' ∧
            ∃ rec, RecordedSigningHistory D setup rec c'
              (referenceLedger (QuantumGame.Address B) i z h) (post c' z).matrix) :
          (∑' z, run (k z) c' (referenceLedger (QuantumGame.Address B) i z h) (post c' z)) ≤
            ∑' z, budget.value _ r' n' c' (referenceLedger (QuantumGame.Address B) i z h)
              (post c' z) := by
        apply tsum_le_tsum
        intro z
        by_cases gone : (post c' z).matrix = 0
        · exact (zero _ _ _ _ gone).le.trans zero_le
        · obtain ⟨allowed, cache, rec, hist⟩ := step z gone
          have reply := replyAllowed_of_cacheReplyAllowed setup i z c allowed
          have follows := valid z allowed
          rw [cache] at follows
          exact ih z reply (hq z) (hs z) hn hn' hist follows
      cases i with
      | inl u =>
        cases u
        obtain ⟨hr, cont⟩ := direct.1 rfl
        obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
        simp only [portFrame, withSigningNonce]
        have hcont := descend q s n c (by simpa using cont) (by simpa using signing.2)
          horizon cap (fun z _ => ⟨trivial, rfl, records, history.run₂ _ z⟩)
        have bound := budget.direct_le W e q n c h ρ cap guard
        exact hcont.trans (by simpa [tsum_fintype, referenceLedger, post] using bound)
      | inr request =>
        have hq := direct.2 (by simp)
        have hs : ∀ z, (k z).IsQueryChargeBound signingCharge (s - 1) := signing.2
        have spos : 1 ≤ s := signing.1
        have idle (c' : NonceCache) (z₀ : SigningResult)
            (same : ∀ z, (post c' z).matrix =
              (SubInstrument.pure z₀ : SubInstrument _ _ _).branch z
                (((SubInstrument.relabel e).frame R.D).branch () ρ.matrix))
            (step : cacheReplyAllowed setup (B := B) (.inr request) z₀ c)
            (cache : cacheAfterReply (B := B) (.inr request) z₀ c = c')
            (disclosures :
              servedDisclosures (referenceLedger (QuantumGame.Address B) (.inr request) z₀ h) =
                servedDisclosures h) (keep : c' = c)
            (preserve : RecordedSigningHistory D setup records c'
              (referenceLedger (QuantumGame.Address B) (.inr request) z₀ h) (post c' z₀).matrix) :
            (∑' z, run (k z) c' (referenceLedger (QuantumGame.Address B) (.inr request) z h)
              (post c' z)) ≤ budget.value _ r n c h ρ := by
          change (∑' z : SigningResult, run (k z) c'
            (referenceLedger (QuantumGame.Address B) (.inr request) z h) (post c' z)) ≤ _
          rw [tsum_eq_single z₀]
          · have allow := replyAllowed_of_cacheReplyAllowed setup (.inr request) z₀ c step
            have hv := valid z₀ step
            rw [cache] at hv
            refine (ih z₀ allow (hq z₀) (hs z₀) (by omega) cap preserve hv).trans ?_
            have eq : post c' z₀ = ((SubInstrument.relabel e).frame R.D).post ρ () := by
              apply SubState.ext
              calc
                _ = _ := same z₀
                _ = _ := by rw [SubInstrument.branch_pure_self, LinearMap.id_apply,
                  DSubInstrument.matrix_post]
            rw [eq, keep]
            exact budget.relabel_le W e r n c h _ ρ disclosures
          · intro z ne
            apply zero
            exact (same z).trans (by rw [SubInstrument.branch_pure_of_ne ne,
              LinearMap.zero_apply])
        cases hv : request.frame with
        | none =>
          simp only [portFrame, hv, withSigningNonce]
          apply idle c (none, none) _ (by simp [cacheReplyAllowed, hv])
            (by simp [cacheAfterReply, hv]) rfl rfl (history.run₂ _ _)
          intro z
          erw [DSubInstrument.matrix_post, run₂_coveragePort_sign_branch]
          rw [coverageSign, hv, QuantumRuntime.run₂_pure]
          rfl
        | some f =>
          simp only [portFrame, hv]
          cases hc : c f with
          | none =>
            obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            let frame : scope.frames := ⟨f, permitted f hv⟩
            have upper := budget.fresh_le request W e r n' c h ρ frame hv hc cap guard
            have mem : f ∈ S := scope.tape frame.property
            rw [withSigningNonce_fresh mem hc] at upper ⊢
            refine (tsum_le_tsum fun nonce => mul_le_mul_of_nonneg_left (descend r (s - 1) n'
              (Function.update c f (some nonce)) hq hs (by omega) (by omega) ?_)
              zero_le).trans upper
            intro z live
            obtain ⟨word, eq, updated⟩ := history.freshPort inside request W e hv hc
              nonce (scope.raw f frame.property nonce) z live
            subst z
            exact ⟨by simp only [cacheReplyAllowed, hv]; exact ⟨nonce, word, rfl, Or.inl hc⟩,
              by simp [cacheAfterReply, hv], _, updated⟩
          | some nonce =>
            rw [withSigningNonce_repeat hc]
            obtain ⟨word, _, old, repeatBranch⟩ := history.repeatPort inside request W e hv hc
            let z := signingReply setup nonce word
            have cacheEq : cacheAfterReply (B := B) (.inr request) z c = c := by
              simp [cacheAfterReply, hv, z, signingReply, hc]
            apply idle c z (fun b => by
              dsimp only [post, deferredPortPost]
              erw [DSubInstrument.matrix_post, repeatBranch]
              rfl)
              (by simp only [cacheReplyAllowed, hv]; exact ⟨nonce, word, rfl, Or.inr hc⟩)
              cacheEq (servedDisclosures_append_of_mem h word old) rfl
              ((history.run₂ _ z).appendKnown old)
    · simpa only [guard, ite_true] using stopBound _ r n c h ρ guard

end SLHDSA.SHAKE128s.CanonicalOverlay
