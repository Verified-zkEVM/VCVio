/-
Copyright (c) 2026 Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oleksandr Vovkotrub
-/

module

public import Examples.PRFTagReader.DirectCoupling
public import Examples.PRFTagReader.DirectCoupling.StepLemmas
public import Examples.PRFTagReader.MultipleToHybrid.EagerSetup
public import VCVio.EvalDist.Monad.Disagreement.Measure

/-!
# PRF Tag/Reader Protocol — Direct Coupling, Slot-Zero Tag Step

The slot-zero tag (`Sum.inl tag` with `s.sessionsUsed tag = 0`) induction step of the direct
M_ideal/S_ideal coupling aux `multipleBadEager_le_singleEager_DC_aux`. At a slot-zero state both
worlds read the same reference cell `((tag, 0), n)` of the shared `gS`, so the `Sum.inl tag` branch
of `multipleBadTableHandlerFine` is byte-identical to the coarse handler and does not consume the
fine table `gFine`.

The head step coincides with the single-table tag step
(`multipleTableHandler_tag_run_eq_singleTableHandler_tag_run_of_sessionsUsed_zero`), so the shared
nonce is drawn first on both sides and the two worlds are compared at each nonce. The induction
hypothesis applies on the post-step state, at the extended cache on a cache miss or the unchanged
cache on a cache hit.

## Main results

* `dcAux_tag_slotZero` — the slot-zero tag induction step of the direct-coupling aux, taking the
  induction hypothesis as an explicit premise.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace PRFTagReader

section DirectCouplingCompose

variable {TagId Nonce Digest : Type} {sessionsPerTag : ℕ}
  [DecidableEq TagId] [Fintype TagId] [DecidableEq Nonce] [SampleableType Nonce]
  [DecidableEq Digest] [SampleableType Digest] [NeZero sessionsPerTag]

namespace UnlinkReduction

/-- The slot-zero tag (`Sum.inl tag`, `s.sessionsUsed tag = 0`) induction step of the direct
M_ideal/S_ideal coupling aux. The induction hypothesis is supplied as the explicit premise `ih`;
the conclusion is the aux bound specialized to the adversary `query (Sum.inl tag) >>= k` at a
slot-zero state. -/
lemma dcAux_tag_slotZero [Fintype Nonce] [Fintype Digest] (out : Bool)
    (qRInit qR qT : ℕ)
    (s : UnlinkState TagId)
    (c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache)
    (sB : UnlinkBadState TagId Nonce Digest)
    (R : Finset Nonce)
    (hqRle : qR + R.card ≤ qRInit)
    (hcInv : ∀ tag : TagId, ∀ sid : Fin sessionsPerTag, sid ≠ 0 →
        ∀ n : Nonce, c ((tag, sid), n) = none)
    (hRespInv : ∀ tag : TagId, ∀ n : Nonce, n ∉ R →
        c ((tag, (0 : Fin sessionsPerTag)), n) ≠ none →
        sB.responses (tag, n) ≠ none)
    (tag : TagId)
    (k : (UnlinkOracleSpec TagId Nonce Digest).Range (Sum.inl tag) →
      OracleComp (UnlinkOracleSpec TagId Nonce Digest) Bool)
    (ih : ∀ (u : (UnlinkOracleSpec TagId Nonce Digest).Range (Sum.inl tag))
        (qR qT : ℕ) (s : UnlinkState TagId)
        (c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache)
        (sB : UnlinkBadState TagId Nonce Digest) (R : Finset Nonce),
        OracleComp.IsQueryBoundP (k u) (·.isRight) qR →
        OracleComp.IsQueryBoundP (k u) (·.isLeft) qT →
        qR + R.card ≤ qRInit →
        (∀ tag : TagId, ∀ sid : Fin sessionsPerTag, sid ≠ 0 →
          ∀ n : Nonce, c ((tag, sid), n) = none) →
        (∀ tag : TagId, ∀ n : Nonce, n ∉ R →
          c ((tag, (0 : Fin sessionsPerTag)), n) ≠ none →
          sB.responses (tag, n) ≠ none) →
        Pr{let b ← (do
            let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
            let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
            (fun z : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) => z.1) <$>
              (simulateQ (multipleBadTableHandlerFine
                (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
                  (OracleComp.tableExtending c gS)) gFine) (k u)).run (s, sB))}[b = out] ≤
          Pr{let b ← (do
            let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
            (simulateQ (singleTableHandler (OracleComp.tableExtending c gS))
              (k u)).run' s)}[b = out] +
          Pr{let z ← (do
            let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
            let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
            (fun z : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) =>
                (z.1, z.2.2)) <$>
              (simulateQ (multipleBadTableHandlerFine
                (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
                  (OracleComp.tableExtending c gS)) gFine) (k u)).run (s, sB))}[z.2.bad] +
          ((qR * Fintype.card TagId : ℕ) : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) +
          ((qRInit * qT : ℕ) : ℝ≥0∞) / (Fintype.card Nonce : ℝ≥0∞) +
          ((qR * Fintype.card TagId * sessionsPerTag : ℕ) : ℝ≥0∞) /
            (Fintype.card Digest : ℝ≥0∞))
    (hqR : OracleComp.IsQueryBoundP (liftM (OracleSpec.query (Sum.inl tag)) >>= k)
      (·.isRight) qR)
    (hqT : OracleComp.IsQueryBoundP (liftM (OracleSpec.query (Sum.inl tag)) >>= k)
      (·.isLeft) qT)
    (hslot : s.sessionsUsed tag < sessionsPerTag)
    (hzero : s.sessionsUsed tag = 0) :
    Pr{let b ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (fun z : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) => z.1) <$>
          (simulateQ (multipleBadTableHandlerFine
            (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
              (OracleComp.tableExtending c gS)) gFine)
            (liftM (OracleSpec.query (Sum.inl tag)) >>= k)).run (s, sB))}[b = out] ≤
      Pr{let b ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (simulateQ (singleTableHandler (OracleComp.tableExtending c gS))
          (liftM (OracleSpec.query (Sum.inl tag)) >>= k)).run' s)}[b = out] +
      Pr{let z ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (fun z : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) =>
            (z.1, z.2.2)) <$>
          (simulateQ (multipleBadTableHandlerFine
            (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
              (OracleComp.tableExtending c gS)) gFine)
            (liftM (OracleSpec.query (Sum.inl tag)) >>= k)).run (s, sB))}[z.2.bad] +
      ((qR * Fintype.card TagId : ℕ) : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) +
      ((qRInit * qT : ℕ) : ℝ≥0∞) / (Fintype.card Nonce : ℝ≥0∞) +
      ((qR * Fintype.card TagId * sessionsPerTag : ℕ) : ℝ≥0∞) /
        (Fintype.card Digest : ℝ≥0∞) := by
  -- Slot-zero tag case: both sides read the cell `((tag, 0), n)`. Draw the shared nonce `n` first,
  -- compare at each `n`, and apply the IH on the post-step state: at the extended cache when the
  -- cell is uncached (Case B), at the unchanged cache when it is cached (Case A).
  have hqRk := isQueryBoundP_of_query_bind_of_not (by simp) hqR
  obtain ⟨qT', rfl, hqTk⟩ := exists_eq_succ_of_isQueryBoundP_query_bind (by simp) hqT
  -- Draw the shared nonce first on both sides. The slot read by the S side is slot 0 under `hzero`.
  have hM_eq {α : Type}
      (observe : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) → α) :=
    evalDistEq_multipleBadTableHandlerFine_run_tag_query_bind observe c tag k s sB hslot
  have hsid : (⟨s.sessionsUsed tag, hslot⟩ : Fin sessionsPerTag) =
      (0 : Fin sessionsPerTag) := Fin.ext hzero
  rw [(hM_eq (fun z => z.1)).prEvent_eq,
    (evalDistEq_singleTableHandler_run'_tag_query_bind c tag k s hslot).prEvent_eq,
    (hM_eq (fun z => (z.1, z.2.2))).prEvent_eq, hsid]
  -- Post-step state (shared between M and S under hzero).
  set advM : UnlinkState TagId :=
    { s with sessionsUsed :=
        Function.update s.sessionsUsed tag (s.sessionsUsed tag + 1) }
  -- Split `qRInit * (qT' + 1) / |Nonce|` into `qRInit / |Nonce| + qRInit * qT' / |Nonce|`
  -- and reassociate. Apply the disagree lemma with empty `D` on the shared `$ᵗ Nonce` (since under
  -- hzero, M and S do the same step — there is no per-step disagreement to charge, and no tag-side
  -- slack is incurred).
  rw [add_natCast_mul_succ_div_add]
  refine prEvent_bind_le_add_bad_disagree (D := fun _ : Nonce => False) ?_ ?_
  · simp
  intro n _ _hnD
  -- Per-`n` bound. Case-split on `c ((tag, 0), n)`.
  rcases hc : c ((tag, (0 : Fin sessionsPerTag)), n) with _ | u₀
  · -- Case B: cache miss. Draw the cell first on both sides, then apply IH at the extended cache
    -- `c.cacheQuery ((tag, 0), n) u`.
    rw [(evalDistEq_uniformSample_bind_tableExtending_of_none c hc fun u T =>
      (simulateQ (singleTableHandler T)
        (k (some (⟨n, u⟩ : TagTranscript Nonce Digest)))).run' advM).prEvent_eq]
    refine prEvent_multipleBadTableHandlerFine_run_le_of_slotZero_eq_none out _ c tag n hc k
      advM sB fun u => ?_
    have hihB := ih (some (⟨n, u⟩ : TagTranscript Nonce Digest)) qR qT'
      advM (c.cacheQuery ((tag, (0 : Fin sessionsPerTag)), n) u)
      (multipleBadAdvance tag sB (some (⟨n, u⟩ : TagTranscript Nonce Digest))) R
      (hqRk _) (hqTk _) hqRle (cacheQuery_slotZero_eq_none hcInv tag n u)
      (multipleBadAdvance_responses_ne_none_of_cacheQuery hRespInv tag n u)
    rw [← add_assoc, ← add_assoc]
    exact hihB
  · -- Case A: cache hit `u₀`. Cell read is `u₀` regardless of `gS`. Apply IH at unchanged
    -- cache `c`.
    simp_rw [tableExtending_of_eq_some hc]
    have hihA := ih (some (⟨n, u₀⟩ : TagTranscript Nonce Digest)) qR qT'
      advM c
      (multipleBadAdvance tag sB (some (⟨n, u₀⟩ : TagTranscript Nonce Digest))) R
      (hqRk _) (hqTk _) hqRle hcInv fun tag' n' hn'R hne =>
        multipleBadAdvance_responses_ne_none u₀ fun _ => hRespInv tag' n' hn'R hne
    rw [← add_assoc, ← add_assoc]
    exact hihA

end UnlinkReduction

end DirectCouplingCompose

end PRFTagReader
