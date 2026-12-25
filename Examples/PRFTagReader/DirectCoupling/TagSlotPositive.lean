/-
Copyright (c) 2026 Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oleksandr Vovkotrub
-/

module

public import Examples.PRFTagReader.DirectCoupling
public import Examples.PRFTagReader.DirectCoupling.StepLemmas
public import Examples.PRFTagReader.DirectCoupling.Swap
public import Examples.PRFTagReader.MultipleToHybrid.EagerSetup
public import VCVio.EvalDist.Monad.Disagreement.Measure

/-!
# PRF Tag/Reader Protocol — Direct Coupling, Slot-Positive Tag Step

The slot-positive tag (`Sum.inl tag` with `1 ≤ s.sessionsUsed tag < sessionsPerTag`) induction
step of the direct M_ideal/S_ideal coupling aux `multipleBadEager_le_singleEager_DC_aux`. At a
slot-positive state the M side reads the slot-0 cell of `gS` (via `slotZeroSubTable`) while the S
side reads the realized slot-`K` cell, with `K = ⟨s.sessionsUsed tag, hslot⟩` non-zero.

Each side draws its own cell first via `evalDistEq_uniformSample_bind_tableExtending_of_none`,
giving the induction hypothesis a fresh slot-0 draw on the M side; the resulting slot-0 → slot-`K`
cache extension is then bridged on the S side by the permutation lemma
`evalDist_singleTableHandler_cache_swap_eq`. Cell-pair independence gives
per-nonce equality off the multiple-bad flag, so the tag step charges no tag-side slack: the
per-step nonce-aliasing unit `qRInit / |Nonce|` carved out of the `qRInit·qT / |Nonce|` slack
absorbs the reader-touched-set mass `R.card / |Nonce|`, and no
`|TagId| · sessionsPerTag / |Digest|` charge is incurred.

## Main results

* `dcAux_tag_slotPositive` — the slot-positive tag induction step of the direct-coupling aux,
  taking the induction hypothesis as an explicit premise.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PRFTagReader

section DirectCouplingCompose

variable {TagId Nonce Digest : Type} {sessionsPerTag : ℕ}
  [DecidableEq TagId] [Fintype TagId] [DecidableEq Nonce] [SampleableType Nonce]
  [DecidableEq Digest] [SampleableType Digest] [NeZero sessionsPerTag]

namespace UnlinkReduction

/-- **S side at an uncached slot-0 cell.** Let `slotK` be a non-zero slot that `tag` has already
used, and let the slot-0 cell of `tag` at `n` be uncached. Running `k` on the transcript carrying
the `slotK` cell at `n` is equal in distribution to drawing its digest `u` and running `k` with `u`
cached at slot 0. -/
private lemma evalDistEq_singleTableHandler_run'_slotZero_cacheQuery [Fintype Nonce]
    (c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache)
    (hcInv : ∀ tag : TagId, ∀ sid : Fin sessionsPerTag, sid ≠ 0 →
        ∀ n : Nonce, c ((tag, sid), n) = none)
    (tag : TagId) (slotK : Fin sessionsPerTag) (hslotK_ne : slotK ≠ 0) (n : Nonce)
    (hc0 : c ((tag, (0 : Fin sessionsPerTag)), n) = none)
    (k : Option (TagTranscript Nonce Digest) →
      OracleComp (UnlinkOracleSpec TagId Nonce Digest) Bool)
    (s : UnlinkState TagId) (hAdv : slotK.val < s.sessionsUsed tag) :
    (do let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (simulateQ (singleTableHandler (OracleComp.tableExtending c gS))
          (k (some ⟨n, OracleComp.tableExtending c gS ((tag, slotK), n)⟩))).run' s) =ᵈ
      (do let u ← $ᵗ Digest
          let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
          (simulateQ (singleTableHandler (OracleComp.tableExtending
            (c.cacheQuery ((tag, (0 : Fin sessionsPerTag)), n) u) gS))
            (k (some ⟨n, u⟩))).run' s) := by
  let : MeasurableSpace Digest := ⊤
  refine (evalDistEq_uniformSample_bind_tableExtending_of_none c (hcInv tag slotK hslotK_ne n)
    fun u T => (simulateQ (singleTableHandler T) (k (some ⟨n, u⟩))).run' s).trans ?_
  refine .bind_right _ fun u => ?_
  exact (EvalDistEq.of_evalDist_eq (evalDist_singleTableHandler_cache_swap_eq
    SampleableType.evalDist_uniformSample s c tag slotK hslotK_ne n u hcInv hc0 hAdv
    (k (some ⟨n, u⟩)))).symm

/-- **Output mass after a collision.** From a state whose `bad` flag is set, the probability that
the M-Fine run outputs `out` is at most the probability that it ends with `bad` set. -/
private lemma prEvent_multipleBadTableHandlerFine_run_output_le_bad [Fintype Nonce] (out : Bool)
    (c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache)
    (oa : OracleComp (UnlinkOracleSpec TagId Nonce Digest) Bool)
    (s : UnlinkState TagId) (sB : UnlinkBadState TagId Nonce Digest) (hbad : sB.bad = true) :
    Pr{let b ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (fun z : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) => z.1) <$>
          (simulateQ (multipleBadTableHandlerFine
            (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
              (OracleComp.tableExtending c gS)) gFine) oa).run (s, sB))}[b = out] ≤
      Pr{let z ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (fun z : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) =>
            (z.1, z.2.2)) <$>
          (simulateQ (multipleBadTableHandlerFine
            (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
              (OracleComp.tableExtending c gS)) gFine) oa).run (s, sB))}[z.2.bad = true] := by
  -- Both events come from the same underlying run via different `<$>` projections: push the
  -- two table draws through `lintegral_mono`, then the projections through `prEvent_map`, and
  -- compare on the support, where bad monotonicity makes the implication unconditional.
  let : MeasurableSpace ((TagId × Fin sessionsPerTag) × Nonce → Digest) := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_mono fun gS => ?_
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_mono fun gFine => ?_
  rw [prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz_mem _ => ?_
  exact multipleBadTableHandlerFine_run_preserves_bad
    (slotZeroSubTable (sessionsPerTag := sessionsPerTag) (OracleComp.tableExtending c gS))
    gFine _ (s, sB) hbad z hz_mem

/-- The slot-positive tag (`Sum.inl tag`, `1 ≤ s.sessionsUsed tag < sessionsPerTag`) induction
step of the direct M_ideal/S_ideal coupling aux. The induction hypothesis is supplied as the
explicit premise `ih`; the conclusion is the aux bound specialized to the adversary
`query (Sum.inl tag) >>= k` at a slot-positive state. -/
lemma dcAux_tag_slotPositive [Fintype Nonce] [Fintype Digest] (out : Bool)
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
    (hzero : ¬ s.sessionsUsed tag = 0) :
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
  -- Slot-positive tag case (1 ≤ k < sp). M reads slot-0 cell, S reads slot-K cell (K ≠ 0).
  -- **Cell-pair independence strategy.** Draw the shared nonce `n` first and compare at each `n`.
  -- When the slot-0 cell is uncached, both cells are fresh, so either side can draw its own digest
  -- and cache it at slot 0, where the IH applies. When it is cached, the M side repeats a nonce of
  -- `tag` and `bad` fires, unless a reader query touched `n`.
  -- No per-step `cacheBadReader` charge is needed at this site: cell-pair independence gives
  -- per-`n` equality off the bad flag, so the tag step incurs no `|TagId| · sp / |Digest|` charge
  -- (the headline carries no tag-side slack).
  have hqRk := isQueryBoundP_of_query_bind_of_not (by simp) hqR
  obtain ⟨qT', rfl, hqTk⟩ := exists_eq_succ_of_isQueryBoundP_query_bind (by simp) hqT
  -- Draw the shared nonce first. M reads the slot-0 cell of `gS` (via `slotZeroSubTable`)
  -- regardless of `hzero`; S reads the slot-K cell.
  have hM_eq {α : Type}
      (observe : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) → α) :=
    evalDistEq_multipleBadTableHandlerFine_run_tag_query_bind observe c tag k s sB hslot
  rw [(hM_eq (fun z => z.1)).prEvent_eq,
    (evalDistEq_singleTableHandler_run'_tag_query_bind c tag k s hslot).prEvent_eq,
    (hM_eq (fun z => (z.1, z.2.2))).prEvent_eq]
  -- Post-step state (shared between M and S — both increment `sessionsUsed tag`).
  set advM : UnlinkState TagId :=
    { s with sessionsUsed :=
        Function.update s.sessionsUsed tag (s.sessionsUsed tag + 1) }
  -- Realized slot-K (non-zero by `hzero`).
  set slotK : Fin sessionsPerTag := ⟨s.sessionsUsed tag, hslot⟩
  have hslotK_ne : slotK ≠ 0 := slotPositive_slotK_ne_zero (sessionsPerTag' := sessionsPerTag)
    hslot hzero
  -- Split `qRInit * (qT' + 1) / |Nonce|` into `qRInit / |Nonce| + qRInit * qT' / |Nonce|`
  -- and reassociate so the per-`n` obligation carries the reader-cell, nonce-remainder, and
  -- reader-slot slacks. No tag-side slack is charged here: cell-pair independence provides per-`n`
  -- equality off the bad flag.
  rw [add_natCast_mul_succ_div_add]
  refine prEvent_bind_le_add_bad_disagree (D := fun n : Nonce => n ∈ R) ?_ ?_
  · -- The reader-touched set `R` has uniform-sample probability `R.card / |Nonce|`, which
    -- is at most the `qRInit / |Nonce|` headroom carved out of slack₂.
    rw [SampleableType.prEvent_uniformSample]
    have hcard : (Finset.univ.filter (· ∈ R)).card ≤ qRInit := by
      rw [Finset.filter_univ_mem]
      exact le_trans (Nat.le_add_left _ _) hqRle
    gcongr
  intro n _ hnD
  -- `hnD : ¬ (n ∈ R)`, i.e. `n ∉ R`: off the reader-touched set, `hRespInv` applies.
  replace hnD : n ∉ R := hnD
  -- Per-`n` bound. Case-split on `c ((tag, 0), n)`.
  rcases hc0 : c ((tag, (0 : Fin sessionsPerTag)), n) with _ | u₀
  · -- Case M-miss: c slot-0 = none. Draw the digest first on both sides, cached at slot 0: on the
    -- S side this moves the fresh slot-K cell to slot 0, which the advanced session counter of
    -- `advM` allows. Then apply the IH at the extended cache.
    have hAdv_advM : slotK.val < advM.sessionsUsed tag := by
      change slotK.val <
        (Function.update s.sessionsUsed tag (s.sessionsUsed tag + 1)) tag
      rw [Function.update_self]
      change s.sessionsUsed tag < s.sessionsUsed tag + 1
      omega
    rw [(evalDistEq_singleTableHandler_run'_slotZero_cacheQuery c hcInv tag slotK hslotK_ne n hc0
      k advM hAdv_advM).prEvent_eq]
    refine prEvent_multipleBadTableHandlerFine_run_le_of_slotZero_eq_none out _ c tag n hc0 k
      advM sB fun u => ?_
    have hihB := ih (some (⟨n, u⟩ : TagTranscript Nonce Digest)) qR qT'
      advM (c.cacheQuery ((tag, (0 : Fin sessionsPerTag)), n) u)
      (multipleBadAdvance tag sB (some (⟨n, u⟩ : TagTranscript Nonce Digest))) R
      (hqRk _) (hqTk _) hqRle (cacheQuery_slotZero_eq_none hcInv tag n u)
      (multipleBadAdvance_responses_ne_none_of_cacheQuery hRespInv tag n u)
    rw [← add_assoc, ← add_assoc]
    exact hihB
  · -- Case M-hit: c slot-0 = some u₀, so M's transcript is the constant ⟨n, u₀⟩.
    simp_rw [tableExtending_of_eq_some hc0]
    -- hRespInv → responses (tag, n) ≠ none → multipleBadAdvance flips bad := true.
    have hresp_some : sB.responses (tag, n) ≠ none :=
      hRespInv tag n hnD (by rw [hc0]; exact Option.some_ne_none _)
    have hbad_init : (multipleBadAdvance tag sB
        (some (⟨n, u₀⟩ : TagTranscript Nonce Digest))).bad = true := by
      change (sB.bad || (sB.responses (tag, n)).isSome) = true
      rw [Option.isSome_iff_ne_none.mpr hresp_some]
      simp
    -- So the LHS-output event is dominated by the BAD event, and BAD ≤ (S + BAD) + slacks.
    refine (prEvent_multipleBadTableHandlerFine_run_output_le_bad out c _ advM _ hbad_init).trans ?_
    exact le_add_self.trans le_self_add

end UnlinkReduction

end DirectCouplingCompose

end PRFTagReader
