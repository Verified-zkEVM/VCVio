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
public import VCVio.EvalDist.Monad.Discard

/-!
# PRF Tag/Reader Protocol — Direct Coupling, Reader Step

The reader (`Sum.inr transcript`) induction step of the direct M_ideal/S_ideal coupling aux
`multipleBadEager_le_singleEager_DC_aux`. Only the slot-0 column at the queried nonce is lazified
on both sides (via `idealCacheMapM` over the cells `{((T, 0), nonce) : T}`), so the M reader bit
collapses to a deterministic bit `m` of the extended cache while slot-positive cells stay uncached.

When `m = true` the S reader also accepts (the slot-0 witness lifts via
`mReader_accepts_imp_sReader_accepts`), both sides continue with the same reply, and the induction
hypothesis closes the step. When `m = false`, M rejects; since only `mAcc ⟹ sAcc` holds, over
`ℝ≥0∞` the S-side's slot-positive collision branch is *discarded*: the actual S reader bit equals
`cacheBadReader gS`, and replacing it by the constant `false` reply costs exactly the collision
event's uniform mass `≤ |TagId| · sessionsPerTag / |Digest|`, charged to a single slack unit. The
discard bounds the mass of any output event, so the step holds for either output bit `out`.

## Main results

* `dcAux_reader_step` — the reader induction step of the direct-coupling aux, taking the induction
  hypothesis as an explicit premise.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PRFTagReader

section DirectCouplingReaderBit

variable {TagId Nonce Digest : Type} {sessionsPerTag : ℕ} [Fintype TagId] [NeZero sessionsPerTag]

namespace UnlinkReduction

/-! ### The slot-0 column

The cells `((T, 0), nonce)` are the ones that the M-side reader inspects on `slotZeroSubTable`.
Caching them fixes the M reader bit and leaves every other cell as it was. -/

/-- The slot-0 cells `((T, 0), nonce)` of the single-session table at a fixed nonce. -/
private noncomputable def slotZeroColumn (nonce : Nonce) :
    List ((TagId × Fin sessionsPerTag) × Nonce) :=
  (Finset.univ.toList).map (fun T : TagId => ((T, (0 : Fin sessionsPerTag)), nonce))

/-- Membership in the slot-0 column: session slot `0` and the column's nonce. -/
private lemma mem_slotZeroColumn_iff {tag : TagId} {sid : Fin sessionsPerTag} {n nonce : Nonce} :
    ((tag, sid), n) ∈ slotZeroColumn nonce ↔ sid = 0 ∧ n = nonce := by
  simp [slotZeroColumn, eq_comm]

variable [DecidableEq Digest]

/-- Once the slot-0 column at the transcript's nonce is cached, the M reader bit does not depend
on the table completing the cache. -/
private lemma unlinkReaderAccepts_slotZeroSubTable_tableExtending_congr
    {c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache}
    {transcript : TagTranscript Nonce Digest}
    (hcached : ∀ tag : TagId, (c ((tag, (0 : Fin sessionsPerTag)), transcript.nonce)).isSome)
    (gS gS' : (TagId × Fin sessionsPerTag) × Nonce → Digest) :
    unlinkReaderAccepts (Slot := TagId)
      (fun tag nonce => slotZeroSubTable (sessionsPerTag := sessionsPerTag)
        (OracleComp.tableExtending c gS) (tag, nonce))
      (multiplePattern (TagId := TagId) sessionsPerTag) transcript =
    unlinkReaderAccepts (Slot := TagId)
      (fun tag nonce => slotZeroSubTable (sessionsPerTag := sessionsPerTag)
        (OracleComp.tableExtending c gS') (tag, nonce))
      (multiplePattern (TagId := TagId) sessionsPerTag) transcript := by
  unfold unlinkReaderAccepts tagAccepts multiplePattern
  simp only [decide_eq_decide]
  refine exists_congr fun tag => ?_
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hcached tag)
  simp only [slotZeroSubTable_apply, tableExtending_of_eq_some hu]

/-- When the slot-positive cells at the transcript's nonce are uncached and the M reader rejects,
the S reader accepts exactly when some slot-positive cell of the raw table `gS` holds the
transcript's authenticator. -/
private lemma unlinkReaderAccepts_tableExtending_eq_cacheBadReader
    {c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache}
    {transcript : TagTranscript Nonce Digest}
    (hcInv : ∀ tag : TagId, ∀ sid : Fin sessionsPerTag, sid ≠ 0 →
      c ((tag, sid), transcript.nonce) = none)
    (gS : (TagId × Fin sessionsPerTag) × Nonce → Digest)
    (hM : unlinkReaderAccepts (Slot := TagId)
      (fun tag nonce => slotZeroSubTable (sessionsPerTag := sessionsPerTag)
        (OracleComp.tableExtending c gS) (tag, nonce))
      (multiplePattern (TagId := TagId) sessionsPerTag) transcript = false) :
    unlinkReaderAccepts (Slot := TagId × Fin sessionsPerTag)
      (fun slot nonce => OracleComp.tableExtending c gS (slot, nonce))
      (singlePattern (TagId := TagId) sessionsPerTag) transcript =
    cacheBadReader (sessionsPerTag := sessionsPerTag) gS transcript := by
  -- Reading an uncached slot-positive cell of `tableExtending c gS` returns the raw `gS`.
  have htE : ∀ (tag : TagId) (sid : Fin sessionsPerTag), sid ≠ 0 →
      OracleComp.tableExtending c gS ((tag, sid), transcript.nonce) =
        gS ((tag, sid), transcript.nonce) := fun tag sid hsid => by
    change (c ((tag, sid), transcript.nonce)).getD _ = _
    rw [hcInv tag sid hsid]; rfl
  -- The S reader bit unfolds to a slot-existential over the completed table.
  have hsAccIff : (unlinkReaderAccepts (Slot := TagId × Fin sessionsPerTag)
        (fun slot nonce => OracleComp.tableExtending c gS (slot, nonce))
        (singlePattern (TagId := TagId) sessionsPerTag) transcript = true)
      ↔ ∃ tag sid,
        OracleComp.tableExtending c gS ((tag, sid), transcript.nonce) = transcript.auth := by
    unfold unlinkReaderAccepts tagAccepts singlePattern
    simp only [decide_eq_true_eq]
  rw [Bool.eq_iff_iff, hsAccIff, cacheBadReader_eq_true_iff]
  constructor
  · rintro ⟨tag, sid, hcell⟩
    by_cases hsid0 : sid = 0
    · -- A slot-0 witness would make the M reader accept.
      subst hsid0
      refine absurd ?_ (Bool.eq_false_iff.mp hM)
      unfold unlinkReaderAccepts tagAccepts multiplePattern
      simp only [decide_eq_true_eq]
      exact ⟨tag, 0, hcell⟩
    · exact ⟨tag, sid, hsid0, by rw [← htE tag sid hsid0]; exact hcell⟩
  · rintro ⟨tag, sid, hsid, hcell⟩
    exact ⟨tag, sid, by rw [htE tag sid hsid]; exact hcell⟩

/-! ### Discarding the S-side collision branch -/

/-- **Asymmetric discard.** Replying `false` to the S side instead of its collision bit
`cacheBadReader gS transcript` raises the probability of any output by at most
`|TagId| · sessionsPerTag / |Digest|`, the uniform-table bound on the collision event. -/
private lemma prEvent_singleTableHandler_run'_reject_le_cacheBadReader_add
    [DecidableEq TagId] [Fintype Nonce] [SampleableType Nonce] [Fintype Digest]
    [SampleableType Digest] (out : Bool)
    (c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache)
    (transcript : TagTranscript Nonce Digest)
    (k : ReaderReply → OracleComp (UnlinkOracleSpec TagId Nonce Digest) Bool)
    (s : UnlinkState TagId) :
    Pr{let b ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (simulateQ (singleTableHandler (OracleComp.tableExtending c gS))
          (k (ReaderReply.ofBool false))).run' s)}[b = out] ≤
      Pr{let b ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (simulateQ (singleTableHandler (OracleComp.tableExtending c gS))
          (k (ReaderReply.ofBool
            (cacheBadReader (sessionsPerTag := sessionsPerTag) gS transcript)))).run' s)}[
        b = out] +
      ((Fintype.card TagId * sessionsPerTag : ℕ) : ℝ≥0∞) /
        (Fintype.card Digest : ℝ≥0∞) := by
  -- For every `gS` with `cacheBadReader gS = false` the two S-runs coincide; for the rest, drop the
  -- `false`-run summand (≤ 1) and charge its uniform mass to the collision event.
  have hEmass := prEvent_cacheBadReader_uniformSample_le (TagId := TagId) (Nonce := Nonce)
    (Digest := Digest) (sessionsPerTag := sessionsPerTag) transcript
  let : MeasurableSpace ((TagId × Fin sessionsPerTag) × Nonce → Digest) := ⊤
  rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton]
  refine (evalDist_bind_apply_le_of_discard _ _
    (fun gS => (simulateQ (singleTableHandler (OracleComp.tableExtending c gS))
      (k (ReaderReply.ofBool (cacheBadReader
        (sessionsPerTag := sessionsPerTag) gS transcript)))).run' s) measurable_from_top
    measurable_from_top (bad := {gS | cacheBadReader
      (sessionsPerTag := sessionsPerTag) gS transcript = true})
    MeasurableSet.of_discrete ?_ (measurableSet_singleton out)).trans ?_
  · exact Filter.Eventually.of_forall fun gS hg => by
      have hcb : cacheBadReader (sessionsPerTag := sessionsPerTag) gS transcript = false :=
        by simpa only [Set.mem_ofPred_eq, Bool.not_eq_true] using hg
      rw [hcb]
  · apply add_le_add le_rfl
    rwa [prEvent_eq_evalDist_of_discrete] at hEmass

/-- If `x` exceeds `y` by at most `T * σ / D`, then the slacks of `q + 1` reader queries absorb the
difference: each carries a unit `T / D` and a unit `T * σ / D`. -/
private lemma add_readerSlack_le_of_le_add {x y : ℝ≥0∞} (b e : ℝ≥0∞) (q T σ D : ℕ)
    (h : x ≤ y + ((T * σ : ℕ) : ℝ≥0∞) / (D : ℝ≥0∞)) :
    x + b + ((q * T : ℕ) : ℝ≥0∞) / (D : ℝ≥0∞) + e +
        ((q * T * σ : ℕ) : ℝ≥0∞) / (D : ℝ≥0∞) ≤
      y + b + ((((q + 1) * T : ℕ) : ℝ≥0∞) / (D : ℝ≥0∞) + e +
        (((q + 1) * T * σ : ℕ) : ℝ≥0∞) / (D : ℝ≥0∞)) := by
  have hsplitR : ((q + 1) * T : ℕ) = (q * T : ℕ) + T := by ring
  have hsplitC : ((q + 1) * T * σ : ℕ) = (q * T * σ : ℕ) + T * σ := by ring
  rw [hsplitC, hsplitR, Nat.cast_add, Nat.cast_add, ENNReal.add_div, ENNReal.add_div]
  -- The `T * σ / D` charge pairs with the extra unit on the `q * T * σ / D` slack; the extra
  -- `T / D` unit is pure (≥ 0) headroom.
  set Tσ : ℝ≥0∞ := ((T * σ : ℕ) : ℝ≥0∞) / (D : ℝ≥0∞)
  set A : ℝ≥0∞ := ((q * T : ℕ) : ℝ≥0∞) / (D : ℝ≥0∞)
  set Td : ℝ≥0∞ := (T : ℝ≥0∞) / (D : ℝ≥0∞)
  set C : ℝ≥0∞ := ((q * T * σ : ℕ) : ℝ≥0∞) / (D : ℝ≥0∞)
  calc x + b + A + e + C
      ≤ (y + Tσ) + b + A + e + C := by gcongr
    _ ≤ (y + Tσ) + b + A + e + C + Td := le_self_add
    _ = y + b + (A + Td + e + (C + Tσ)) := by ring

end UnlinkReduction

end DirectCouplingReaderBit

section DirectCouplingCompose

variable {TagId Nonce Digest : Type} {sessionsPerTag : ℕ}
  [DecidableEq TagId] [Fintype TagId] [DecidableEq Nonce] [SampleableType Nonce]
  [DecidableEq Digest] [SampleableType Digest] [NeZero sessionsPerTag]

namespace UnlinkReduction

/-! ### Reader query over a uniform table -/

/-- **M-Fine reader query, slot-0 column first.** Any observation of the M-Fine run of a reader
query followed by `k` over a uniform table is equal in distribution to looking up the slot-0 column
at the queried nonce, which extends the cache to `rs.2`, then drawing the tables and observing the
run of `k` on the M reader bit. -/
private lemma evalDistEq_multipleBadTableHandlerFine_run_reader_query_bind [Fintype Nonce]
    {α : Type} (observe : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) → α)
    (c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache)
    (transcript : TagTranscript Nonce Digest)
    (k : (UnlinkOracleSpec TagId Nonce Digest).Range (Sum.inr transcript) →
      OracleComp (UnlinkOracleSpec TagId Nonce Digest) Bool)
    (s : UnlinkState TagId) (sB : UnlinkBadState TagId Nonce Digest) :
    (do let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        observe <$>
          (simulateQ (multipleBadTableHandlerFine
            (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
              (OracleComp.tableExtending c gS)) gFine)
            (liftM (OracleSpec.query (Sum.inr transcript)) >>= k)).run (s, sB)) =ᵈ
      (do let rs ← idealCacheMapM (Digest := Digest) (slotZeroColumn transcript.nonce) c
          let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
          let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
          observe <$>
            (simulateQ (multipleBadTableHandlerFine
              (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
                (OracleComp.tableExtending rs.2 gS)) gFine)
              (k (ReaderReply.ofBool (unlinkReaderAccepts (Slot := TagId)
                (fun tag nonce => slotZeroSubTable (sessionsPerTag := sessionsPerTag)
                  (OracleComp.tableExtending rs.2 gS) (tag, nonce))
                (multiplePattern (TagId := TagId) sessionsPerTag) transcript)))).run
              (s, multipleBadReaderAdvance (sessionsPerTag := sessionsPerTag)
                gFine transcript sB)) := by
  let : MeasurableSpace Digest := ⊤
  let : MeasurableSpace α := ⊤
  refine .of_evalDist_eq (Eq.trans (congrArg evalDist ?_)
    (evalDist_idealCacheMapM_bind_uniformTable_comp
      SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample
      (slotZeroColumn transcript.nonce) c
      (fun T => do
        let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        observe <$>
          (simulateQ (multipleBadTableHandlerFine
            (slotZeroSubTable (sessionsPerTag := sessionsPerTag) T) gFine)
            (k (ReaderReply.ofBool (unlinkReaderAccepts (Slot := TagId)
              (fun tag nonce => slotZeroSubTable (sessionsPerTag := sessionsPerTag)
                T (tag, nonce))
              (multiplePattern (TagId := TagId) sessionsPerTag) transcript)))).run
            (s, multipleBadReaderAdvance (sessionsPerTag := sessionsPerTag)
              gFine transcript sB))).symm)
  simp only [multipleBadTableFine_run_query_bind', map_bind]
  refine bind_congr fun gS => ?_
  refine bind_congr fun gFine => ?_
  -- M-Fine reader head step: pure reply, state untouched, `cacheBad` advances by `gFine`.
  change ((multipleTableHandler (TagId := TagId) (Nonce := Nonce) (Digest := Digest)
      (sessionsPerTag := sessionsPerTag)
      (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
        (OracleComp.tableExtending c gS)) (Sum.inr transcript)) s
      >>= (fun r => pure (r.1, r.2,
        multipleBadReaderAdvance (sessionsPerTag := sessionsPerTag) gFine transcript sB)))
      >>= _ = _
  rw [multipleTableHandler_reader_run_slotZeroSubTable]
  rfl

/-- **S reader query, slot-0 column first.** The single-session run of a reader query followed by
`k` over a uniform table is equal in distribution to looking up the slot-0 column at the queried
nonce, which extends the cache to `rs.2`, then drawing the table and running `k` on the S reader
bit. -/
private lemma evalDistEq_singleTableHandler_run'_reader_query_bind [Fintype Nonce]
    (c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache)
    (transcript : TagTranscript Nonce Digest)
    (k : (UnlinkOracleSpec TagId Nonce Digest).Range (Sum.inr transcript) →
      OracleComp (UnlinkOracleSpec TagId Nonce Digest) Bool)
    (s : UnlinkState TagId) :
    (do let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (simulateQ (singleTableHandler (OracleComp.tableExtending c gS))
          (liftM (OracleSpec.query (Sum.inr transcript)) >>= k)).run' s) =ᵈ
      (do let rs ← idealCacheMapM (Digest := Digest)
            (slotZeroColumn (sessionsPerTag := sessionsPerTag) transcript.nonce) c
          let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
          (simulateQ (singleTableHandler (OracleComp.tableExtending rs.2 gS))
            (k (ReaderReply.ofBool (unlinkReaderAccepts (Slot := TagId × Fin sessionsPerTag)
              (fun slot nonce => OracleComp.tableExtending rs.2 gS (slot, nonce))
              (singlePattern (TagId := TagId) sessionsPerTag) transcript)))).run' s) := by
  let : MeasurableSpace Digest := ⊤
  refine .of_evalDist_eq (Eq.trans (congrArg evalDist ?_)
    (evalDist_idealCacheMapM_bind_uniformTable_comp
      SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample
      (slotZeroColumn transcript.nonce) c
      (fun T => (simulateQ (singleTableHandler T)
        (k (ReaderReply.ofBool (unlinkReaderAccepts (Slot := TagId × Fin sessionsPerTag)
          (fun slot nonce => T (slot, nonce))
          (singlePattern (TagId := TagId) sessionsPerTag) transcript)))).run' s)).symm)
  simp only [singleTable_run'_query_bind']
  refine bind_congr fun gS => ?_
  rw [singleTableHandler_reader_run (OracleComp.tableExtending c gS) transcript s]
  rfl

/-- **The reader's bad-state advance is invisible off `cacheBad`.** An event `p` of an observation
of the M-Fine run over uniform tables that ignores the final `cacheBad` flag has the same
probability from the bad state advanced by a reader query as from the state before it. -/
private lemma prEvent_multipleBadTableHandlerFine_run_multipleBadReaderAdvance [Fintype Nonce]
    {α : Type} (observe : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) → α)
    (p : α → Prop)
    (hp : ∀ (z : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest)) (cb : Bool),
      p (observe (z.1, z.2.1, { z.2.2 with cacheBad := cb })) ↔ p (observe z))
    (c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache)
    (transcript : TagTranscript Nonce Digest)
    (oa : OracleComp (UnlinkOracleSpec TagId Nonce Digest) Bool)
    (s : UnlinkState TagId) (sB : UnlinkBadState TagId Nonce Digest) :
    Pr{let a ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        observe <$>
          (simulateQ (multipleBadTableHandlerFine
            (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
              (OracleComp.tableExtending c gS)) gFine) oa).run
            (s, multipleBadReaderAdvance (sessionsPerTag := sessionsPerTag)
              gFine transcript sB))}[p a] =
      Pr{let a ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        observe <$>
          (simulateQ (multipleBadTableHandlerFine
            (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
              (OracleComp.tableExtending c gS)) gFine) oa).run (s, sB))}[p a] := by
  refine prEvent_bind_congr _ _ _ _ _ fun gS => ?_
  refine prEvent_bind_congr _ _ _ _ _ fun gFine => ?_
  have hirr := simulateQ_multipleBadTableHandlerFine_cacheBad_irrelevant
    (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
      (OracleComp.tableExtending c gS)) gFine oa s
    (multipleBadReaderAdvance (sessionsPerTag := sessionsPerTag) gFine transcript sB) sB
    sB.cacheBad rfl rfl rfl
  have h := congrArg (fun X => Pr{let z ← X}[p (observe z)]) hirr
  simp only [prEvent_map, hp] at h
  rw [prEvent_map, prEvent_map]
  exact h

/-! ### The reader induction step -/

/-- The reader (`Sum.inr transcript`) induction step of the direct M_ideal/S_ideal coupling aux.
The induction hypothesis is supplied as the explicit premise `ih`; the conclusion is the aux bound
specialized to the adversary `query (Sum.inr transcript) >>= k`. -/
lemma dcAux_reader_step [Fintype Nonce] [Fintype Digest] (out : Bool)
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
    (transcript : TagTranscript Nonce Digest)
    (k : (UnlinkOracleSpec TagId Nonce Digest).Range (Sum.inr transcript) →
      OracleComp (UnlinkOracleSpec TagId Nonce Digest) Bool)
    (ih : ∀ (u : (UnlinkOracleSpec TagId Nonce Digest).Range (Sum.inr transcript))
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
    (hqR : OracleComp.IsQueryBoundP (liftM (OracleSpec.query (Sum.inr transcript)) >>= k)
      (·.isRight) qR)
    (hqT : OracleComp.IsQueryBoundP (liftM (OracleSpec.query (Sum.inr transcript)) >>= k)
      (·.isLeft) qT) :
    Pr{let b ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (fun z : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) => z.1) <$>
          (simulateQ (multipleBadTableHandlerFine
            (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
              (OracleComp.tableExtending c gS)) gFine)
            (liftM (OracleSpec.query (Sum.inr transcript)) >>= k)).run (s, sB))}[b = out] ≤
      Pr{let b ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (simulateQ (singleTableHandler (OracleComp.tableExtending c gS))
          (liftM (OracleSpec.query (Sum.inr transcript)) >>= k)).run' s)}[b = out] +
      Pr{let z ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (fun z : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) =>
            (z.1, z.2.2)) <$>
          (simulateQ (multipleBadTableHandlerFine
            (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
              (OracleComp.tableExtending c gS)) gFine)
            (liftM (OracleSpec.query (Sum.inr transcript)) >>= k)).run (s, sB))}[z.2.bad] +
      ((qR * Fintype.card TagId : ℕ) : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) +
      ((qRInit * qT : ℕ) : ℝ≥0∞) / (Fintype.card Nonce : ℝ≥0∞) +
      ((qR * Fintype.card TagId * sessionsPerTag : ℕ) : ℝ≥0∞) /
        (Fintype.card Digest : ℝ≥0∞) := by
  -- Reader case: the asymmetric-discard argument. Looking up the slot-0 column first on both sides
  -- makes M's reader bit a constant `m` of the extended cache `c₀`; on `m = true` the IH closes
  -- directly, on `m = false` the slot-positive acceptance event is the whole gap and is charged to
  -- one slack₃ unit via `cacheBadReader`.
  -- **Budget splits.** The head reader query is right-not-left, so `qR = qR' + 1` and `qT`
  -- is unchanged. `R` grows to `insert transcript.nonce R`.
  have hqTk := isQueryBoundP_of_query_bind_of_not (by simp) hqT
  obtain ⟨qR', rfl, hqRk⟩ := exists_eq_succ_of_isQueryBoundP_query_bind (by simp) hqR
  -- Look up the slot-0 column of the queried nonce first in all three terms.
  have hM_eq {α : Type}
      (observe : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) → α) :=
    evalDistEq_multipleBadTableHandlerFine_run_reader_query_bind observe c transcript k s sB
  rw [(hM_eq (fun z => z.1)).prEvent_eq,
    (evalDistEq_singleTableHandler_run'_reader_query_bind c transcript k s).prEvent_eq,
    (hM_eq (fun z => (z.1, z.2.2))).prEvent_eq]
  -- **Per-rs coupling.** All three terms now share the column lookup; couple them via the empty-`D`
  -- disagreement bound (mirroring the tag cases' `$ᵗ Nonce` coupling). The slacks are charged
  -- entirely in the per-rs obligation, so regroup them as a single trailing `ε₂`, with `ε₁ = 0`.
  rw [show ∀ a b c d e : ℝ≥0∞, a + b + c + d + e = a + b + 0 + (c + d + e) from
        fun a b c d e => by ring]
  refine prEvent_bind_le_add_bad_disagree
    (mx := idealCacheMapM (Digest := Digest) (slotZeroColumn transcript.nonce) c)
    (D := fun _ => False) (by simp) ?_
  intro rs hrs _
  -- **Per-rs facts.** Set `c₀ := rs.2`, the cache with the slot-0 column cached.
  set c₀ := rs.2 with hc₀
  -- (a) hcInv for `c₀`: slot-positive cells are never in the column, so unchanged from `c`.
  have hc₀Inv : ∀ tag : TagId, ∀ sid : Fin sessionsPerTag, sid ≠ 0 →
      ∀ n : Nonce, c₀ ((tag, sid), n) = none := by
    intro tag sid hsid n
    rw [hc₀, idealCacheMapM_cache_not_mem _ c rs hrs ((tag, sid), n)
      fun h => hsid (mem_slotZeroColumn_iff.mp h).1]
    exact hcInv tag sid hsid n
  -- (b) The whole column is cached in `c₀`, so the M reader bit is a constant `m`.
  have hc₀cached : ∀ tag : TagId,
      (c₀ ((tag, (0 : Fin sessionsPerTag)), transcript.nonce)).isSome := fun tag =>
    idealCacheMapM_cache_isSome_of_mem _ c rs hrs _ (mem_slotZeroColumn_iff.mpr ⟨rfl, rfl⟩)
  have hmConst := fun gS => unlinkReaderAccepts_slotZeroSubTable_tableExtending_congr hc₀cached gS
    (fun _ => transcript.auth)
  set m : Bool := unlinkReaderAccepts (Slot := TagId)
    (fun tag nonce => slotZeroSubTable (sessionsPerTag := sessionsPerTag)
      (OracleComp.tableExtending c₀ fun _ => transcript.auth) (tag, nonce))
    (multiplePattern (TagId := TagId) sessionsPerTag) transcript
  -- (c) Per-rs bookkeeping: `R′ := insert transcript.nonce R`.
  set R' : Finset Nonce := insert transcript.nonce R with hR'
  have hqRle' : qR' + R'.card ≤ qRInit := by
    calc qR' + R'.card ≤ qR' + (R.card + 1) :=
          Nat.add_le_add_left (Finset.card_insert_le _ _) _
      _ = qR' + 1 + R.card := by ring
      _ ≤ qRInit := hqRle
  -- (d) hRespInv for `c₀` at `R'`: off `R'` we have `n' ≠ transcript.nonce`, so the cell is
  -- not in the column, hence `c₀` agrees with `c` there and `sB` is unchanged by the reader step.
  have hRespInv' : ∀ tag' : TagId, ∀ n' : Nonce, n' ∉ R' →
      c₀ ((tag', (0 : Fin sessionsPerTag)), n') ≠ none →
      sB.responses (tag', n') ≠ none := by
    intro tag' n' hn'R' hne
    rw [hR', Finset.mem_insert, not_or] at hn'R'
    obtain ⟨hn'ne, hn'R⟩ := hn'R'
    rw [hc₀, idealCacheMapM_cache_not_mem _ c rs hrs _
      fun h => hn'ne (mem_slotZeroColumn_iff.mp h).2] at hne
    exact hRespInv tag' n' hn'R hne
  -- Rewrite the M reader bit (in LHS and BAD) to the constant `m`, and discard the
  -- `multipleBadReaderAdvance` perturbation of the initial state: the output bool and the bad flag
  -- both ignore `cacheBad`.
  simp only [hmConst]
  rw [prEvent_multipleBadTableHandlerFine_run_multipleBadReaderAdvance (fun z => z.1)
      (fun b => b = out) (fun _ _ => Iff.rfl),
    prEvent_multipleBadTableHandlerFine_run_multipleBadReaderAdvance (fun z => (z.1, z.2.2))
      (fun z => z.2.bad = true) (fun _ _ => Iff.rfl)]
  -- The IH at `(c₀, qR', R')` bounds the common reply `m`.
  refine (ih (ReaderReply.ofBool m) qR' qT s c₀ sB R'
    (hqRk _) (hqTk _) hqRle' hc₀Inv hRespInv').trans ?_
  refine add_readerSlack_le_of_le_add _ _ _ _ _ _ ?_
  -- It remains to compare the S-side replies: `m` against the actual S reader bit.
  cases hmb : m with
  | true =>
    -- M accepts, so the S reader also accepts (slot-0 witness lifts): the replies agree.
    have hsTrue : ∀ gS : (TagId × Fin sessionsPerTag) × Nonce → Digest,
        unlinkReaderAccepts (Slot := TagId × Fin sessionsPerTag)
          (fun slot nonce => OracleComp.tableExtending c₀ gS (slot, nonce))
          (singlePattern (TagId := TagId) sessionsPerTag) transcript = true := fun gS =>
      mReader_accepts_imp_sReader_accepts (sessionsPerTag := sessionsPerTag)
        (OracleComp.tableExtending c₀ gS) transcript ((hmConst gS).trans hmb)
    simp only [hsTrue]
    exact le_self_add
  | false =>
    -- M rejects (slot-0 miss), so the S reader bit is the slot-positive collision indicator
    -- `cacheBadReader gS transcript`. Its uniform-sample mass is the charged slack₃ unit.
    simp only [fun gS => unlinkReaderAccepts_tableExtending_eq_cacheBadReader
      (fun tag sid hsid => hc₀Inv tag sid hsid transcript.nonce) gS ((hmConst gS).trans hmb)]
    exact prEvent_singleTableHandler_run'_reject_le_cacheBadReader_add out c₀ transcript k s

end UnlinkReduction

end DirectCouplingCompose

end PRFTagReader
