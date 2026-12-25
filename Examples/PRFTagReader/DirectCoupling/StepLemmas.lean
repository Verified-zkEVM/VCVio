/-
Copyright (c) 2026 Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oleksandr Vovkotrub
-/

module

public import Examples.PRFTagReader.DirectCoupling
public import Examples.PRFTagReader.MultipleToHybrid.EagerSetup
import VCVio.EvalDist.Monad.Disagreement.Measure

/-!
# PRF Tag/Reader Protocol — Direct-Coupling Handler Step Lemmas

Per-query step shapes of the instrumented Fine handler and the single-table handler at
slot-positive states, the Fine handler's `cacheBad`-irrelevance bridge, and the steps that the
per-query cases of the direct coupling share.

The step lemmas unfold one tag query of each side of the direct M/S coupling at the
slot-positive case (`s.sessionsUsed tag ≠ 0`): the M-side `multipleBadTableHandlerFine` on the
`slotZeroSubTable` of an extended table reads slot `0`, while the S-side `singleTableHandler`
reads the realized slot `⟨s.sessionsUsed tag, hslot⟩`, which is non-zero there
(`slotPositive_slotK_ne_zero`).

Over a uniform table completing a cache, a tag query of either side can draw its nonce first. When
the slot-0 cell read by the M side is uncached, its digest can be drawn next and joins the cache.

## Main results

* `slotPositive_MFine_tag_step` — the M-Fine tag-step shape at slot-positive states.
* `slotPositive_S_tag_step` — the S tag-step shape at slot-positive states.
* `simulateQ_multipleBadTableHandlerFine_cacheBad_irrelevant` — Fine runs after a `cacheBad`
  projection do not depend on the initial state's `cacheBad` field.
* `evalDistEq_multipleBadTableHandlerFine_run_tag_query_bind` and
  `evalDistEq_singleTableHandler_run'_tag_query_bind` — a tag query over a uniform table, with the
  nonce drawn first.
* `evalDistEq_uniformSample_bind_tableExtending_of_none` — an uncached cell of a uniform table drawn
  on its own and cached.
* `prEvent_multipleBadTableHandlerFine_run_le_of_slotZero_eq_none` — the M/S bound at a nonce whose
  slot-0 cell is uncached, from the bounds at each digest.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace PRFTagReader

section DirectCouplingStepLemmas

variable {TagId Nonce Digest : Type} {sessionsPerTag : ℕ}
  [DecidableEq TagId] [Fintype TagId] [SampleableType Nonce] [DecidableEq Digest]

namespace UnlinkReduction

/-! ### Slot-positive handler step characterizations

The next two lemmas explicitly unfold the M-Fine and S handler tag-step shapes at the
slot-positive case. They form the structural foundation of the slot-positive tag case:

* `slotPositive_MFine_tag_step` — the `Sum.inl tag` branch of `multipleBadTableHandlerFine` on
  the sub-table `slotZeroSubTable (tableExtending c gS)`, under `hslot ∧ ¬hzero`, samples a nonce
  and emits the transcript `⟨n, gS((tag, 0), n)⟩` (M reads cell `(tag, 0)` of `gS` because the
  sub-table embedding fixes slot 0), threading `multipleBadAdvance` through the bad state. Note
  the M-Fine tag branch does NOT depend on `gFine`.
* `slotPositive_S_tag_step` — the same shape on the single-session side: samples a nonce and emits
  `⟨n, gS((tag, slotK), n)⟩` where `slotK = ⟨s.sessionsUsed tag, hslot⟩`. Under `¬hzero`,
  `slotK ≠ 0`, so M and S read genuinely different cells.

Both step lemmas are direct corollaries of `multipleTableHandler_tag_run_of_lt` and
`singleTableHandler_tag_run_of_lt`, specialized to the slot-positive case where the
zero-slot rewrite `Fin.ext hzero` of the slot-zero tag case no longer applies. -/

/-- **S tag step at slot-positive.** Under `hslot : s.sessionsUsed tag < sessionsPerTag`,
the `singleTableHandler` `Sum.inl tag` branch on `tableExtending c gS` samples a fresh nonce and
emits the S-transcript `⟨n, tableExtending c gS ((tag, slotK), n)⟩` where
`slotK = ⟨s.sessionsUsed tag, hslot⟩`. Under `¬ s.sessionsUsed tag = 0`, this slot is non-zero, so
M and S read different cells of `gS`. -/
lemma slotPositive_S_tag_step
    (c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache)
    (gS : ((TagId × Fin sessionsPerTag) × Nonce) → Digest)
    (tag : TagId) (s : UnlinkState TagId)
    (hslot : s.sessionsUsed tag < sessionsPerTag) :
    singleTableHandler (OracleComp.tableExtending c gS) (Sum.inl tag) s
    = ($ᵗ Nonce) >>= fun n =>
        pure (some (⟨n, OracleComp.tableExtending c gS
            ((tag, ⟨s.sessionsUsed tag, hslot⟩), n)⟩ : TagTranscript Nonce Digest),
          { s with sessionsUsed :=
              Function.update s.sessionsUsed tag (s.sessionsUsed tag + 1) }) :=
  singleTableHandler_tag_run_of_lt (OracleComp.tableExtending c gS) tag s hslot

variable [DecidableEq Nonce] [NeZero sessionsPerTag]

/-- **M-Fine tag step at slot-positive.** Under `hslot : s.sessionsUsed tag < sessionsPerTag`,
the `multipleBadTableHandlerFine` `Sum.inl tag` branch on the sub-table
`slotZeroSubTable (tableExtending c gS)` samples a fresh nonce and emits the M-transcript
`⟨n, tableExtending c gS ((tag, 0), n)⟩` (M reads SLOT 0 of `gS` regardless of how many sessions
this tag has used), threading `multipleBadAdvance tag sB` through the bad state. The handler does
NOT depend on `gFine` on the tag branch. -/
lemma slotPositive_MFine_tag_step
    (c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache)
    (gS gFine : ((TagId × Fin sessionsPerTag) × Nonce) → Digest)
    (tag : TagId) (s : UnlinkState TagId) (sB : UnlinkBadState TagId Nonce Digest)
    (hslot : s.sessionsUsed tag < sessionsPerTag) :
    multipleBadTableHandlerFine (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
        (OracleComp.tableExtending c gS)) gFine (Sum.inl tag) (s, sB)
    = ($ᵗ Nonce) >>= fun n =>
        pure (some (⟨n, OracleComp.tableExtending c gS
            ((tag, (0 : Fin sessionsPerTag)), n)⟩ : TagTranscript Nonce Digest),
          { s with sessionsUsed :=
              Function.update s.sessionsUsed tag (s.sessionsUsed tag + 1) },
          multipleBadAdvance tag sB
            (some (⟨n, OracleComp.tableExtending c gS
              ((tag, (0 : Fin sessionsPerTag)), n)⟩ : TagTranscript Nonce Digest))) := by
  change (multipleTableHandler (TagId := TagId) (Nonce := Nonce) (Digest := Digest)
      (sessionsPerTag := sessionsPerTag)
      (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
        (OracleComp.tableExtending c gS)) (Sum.inl tag)) s
      >>= (fun r => pure (r.1, r.2, multipleBadAdvance tag sB r.1))
      = _
  rw [multipleTableHandler_tag_run_of_lt _ tag s hslot]
  exact bind_assoc ..

/-- **Slot-positive slotK is non-zero.** At the slot-positive case
`¬ s.sessionsUsed tag = 0`, the realized session index `⟨s.sessionsUsed tag, hslot⟩` is
non-zero in `Fin sessionsPerTag`. -/
lemma slotPositive_slotK_ne_zero {TagId' : Type} {sessionsPerTag' : ℕ}
    [NeZero sessionsPerTag'] {tag : TagId'} {s : UnlinkState TagId'}
    (hslot : s.sessionsUsed tag < sessionsPerTag')
    (hzero : ¬ s.sessionsUsed tag = 0) :
    (⟨s.sessionsUsed tag, hslot⟩ : Fin sessionsPerTag') ≠ 0 := by
  intro h
  apply hzero
  have : (⟨s.sessionsUsed tag, hslot⟩ : Fin sessionsPerTag').val = (0 : Fin sessionsPerTag').val :=
    congrArg Fin.val h
  simpa using this

/-! ### Fine `cacheBad`-irrelevance bridge -/

/-- **Fine handler is `cacheBad`-irrelevant.** Two initial bad states agreeing off `cacheBad`
produce identical Fine runs after the projection `with cacheBad := cb`. Composes the
pointwise Fine→original bridge (`…_forget_cacheBad_pointwise_eq`) with the original-handler
irrelevance (`…_multipleBadTableHandler_cacheBad_irrelevant`). Used in the reader case to discard
the per-step `multipleBadReaderAdvance` perturbation of the initial state before applying the IH. -/
lemma simulateQ_multipleBadTableHandlerFine_cacheBad_irrelevant
    {α : Type} (g : TagId × Nonce → Digest)
    (gFine : ((TagId × Fin sessionsPerTag) × Nonce) → Digest)
    (oa : OracleComp (UnlinkOracleSpec TagId Nonce Digest) α)
    (s : UnlinkState TagId) (sB sB' : UnlinkBadState TagId Nonce Digest) (cb : Bool)
    (hSU : sB.sessionsUsed = sB'.sessionsUsed)
    (hR : sB.responses = sB'.responses) (hB : sB.bad = sB'.bad) :
    (fun z => (z.1, z.2.1, {z.2.2 with cacheBad := cb})) <$>
        (simulateQ (multipleBadTableHandlerFine g gFine) oa).run (s, sB)
      = (fun z => (z.1, z.2.1, {z.2.2 with cacheBad := cb})) <$>
        (simulateQ (multipleBadTableHandlerFine g gFine) oa).run (s, sB') := by
  rw [simulateQ_multipleBadTableHandlerFine_forget_cacheBad_pointwise_eq g gFine oa (s, sB),
    simulateQ_multipleBadTableHandlerFine_forget_cacheBad_pointwise_eq g gFine oa (s, sB')]
  exact simulateQ_multipleBadTableHandler_cacheBad_irrelevant g oa s sB sB' cb hSU hR hB

end UnlinkReduction

end DirectCouplingStepLemmas

section DirectCouplingTagQuery

variable {TagId Nonce Digest : Type} {sessionsPerTag : ℕ}

namespace UnlinkReduction

/-! ### Query budgets, slack and invariants

What one query does to the quantities that the direct coupling tracks. It uses one unit of its own
query budget and leaves the other budget unchanged; a tag query also uses one unit
`qRInit / |Nonce|` of the nonce slack. Caching a slot-0 cell keeps slot-positive cells uncached, and
advancing the bad state keeps a response recorded for every cached slot-0 cell. -/

/-- One unit `q / N` of the slack `q * (t + 1) / N`, split off in front of the other slacks. -/
lemma add_natCast_mul_succ_div_add (a b c d : ℝ≥0∞) (q t N : ℕ) :
    a + b + c + ((q * (t + 1) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) + d =
      a + b + (q : ℝ≥0∞) / (N : ℝ≥0∞) +
        (c + ((q * t : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) + d) := by
  rw [show q * (t + 1) = q + q * t from by ring, Nat.cast_add, ENNReal.add_div]
  ring

/-- A query `t` that `p` does not count leaves the budget `q` of `p`-queries to its continuation
`k` unchanged. -/
lemma isQueryBoundP_of_query_bind_of_not {ι α : Type} {spec : OracleSpec ι} {p : ι → Prop}
    [DecidablePred p] {t : ι} {k : spec.Range t → OracleComp spec α} {q : ℕ} (ht : ¬ p t)
    (h : OracleComp.IsQueryBoundP (liftM (OracleSpec.query t) >>= k) p q) (u : spec.Range t) :
    OracleComp.IsQueryBoundP (k u) p q := by
  rw [OracleComp.isQueryBoundP_query_bind_iff] at h
  simpa [ht] using h.2 u

/-- A query `t` that `p` counts uses one unit of the budget `q` of `p`-queries: `q` is a successor
`q' + 1`, and the continuation `k` has budget `q'`. -/
lemma exists_eq_succ_of_isQueryBoundP_query_bind {ι α : Type} {spec : OracleSpec ι} {p : ι → Prop}
    [DecidablePred p] {t : ι} {k : spec.Range t → OracleComp spec α} {q : ℕ} (ht : p t)
    (h : OracleComp.IsQueryBoundP (liftM (OracleSpec.query t) >>= k) p q) :
    ∃ q', q = q' + 1 ∧ ∀ u, OracleComp.IsQueryBoundP (k u) p q' := by
  rw [OracleComp.isQueryBoundP_query_bind_iff] at h
  have hpos : 0 < q := h.1.resolve_left (fun hn => hn ht)
  exact ⟨q - 1, by omega, fun u => by simpa [ht] using h.2 u⟩

/-- A cached cell of the completed table holds its cached value. -/
lemma tableExtending_of_eq_some {D : Type} {c : (D →ₒ Digest).QueryCache} {x : D} {u : Digest}
    (hc : c x = some u) (g : D → Digest) : OracleComp.tableExtending c g x = u := by
  simp [OracleComp.tableExtending, hc]

variable [DecidableEq TagId] [DecidableEq Nonce]

/-- Advancing the bad state by a transcript of `tag` at nonce `n` records a response for `(tag, n)`
and keeps every other recorded response. -/
lemma multipleBadAdvance_responses_ne_none
    {sB : UnlinkBadState TagId Nonce Digest} {tag tag' : TagId} {n n' : Nonce} (u : Digest)
    (h : (tag', n') ≠ (tag, n) → sB.responses (tag', n') ≠ none) :
    (multipleBadAdvance tag sB
      (some (⟨n, u⟩ : TagTranscript Nonce Digest))).responses (tag', n') ≠ none := by
  change (sB.responses.cacheQuery (tag, n)
    (u :: Option.getD (sB.responses (tag, n)) [])) (tag', n') ≠ none
  by_cases htagn : (tag', n') = (tag, n)
  · rw [htagn, OracleSpec.QueryCache.cacheQuery_self]
    exact Option.some_ne_none _
  · rw [OracleSpec.QueryCache.cacheQuery_of_ne _ _ htagn]
    exact h htagn

variable [NeZero sessionsPerTag]

/-- Caching a slot-0 cell leaves every slot-positive cell uncached. -/
lemma cacheQuery_slotZero_eq_none
    {c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache}
    (hcInv : ∀ tag : TagId, ∀ sid : Fin sessionsPerTag, sid ≠ 0 →
      ∀ n : Nonce, c ((tag, sid), n) = none)
    (tag : TagId) (n : Nonce) (u : Digest) :
    ∀ tag' : TagId, ∀ sid' : Fin sessionsPerTag, sid' ≠ 0 → ∀ n' : Nonce,
      (c.cacheQuery ((tag, (0 : Fin sessionsPerTag)), n) u) ((tag', sid'), n') = none := by
  intro tag' sid' hsid' n'
  have hne : ((tag', sid'), n') ≠ ((tag, (0 : Fin sessionsPerTag)), n) := by
    intro h
    exact hsid' (congrArg (fun p => p.1.2) h)
  simp [OracleSpec.QueryCache.cacheQuery_of_ne, hne, hcInv tag' sid' hsid' n']

/-- If every slot-0 cell cached in `c` off the nonces `R` has a recorded response, then this still
holds after caching a digest at `((tag, 0), n)` and advancing the bad state by the transcript
carrying it. -/
lemma multipleBadAdvance_responses_ne_none_of_cacheQuery
    {c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache}
    {sB : UnlinkBadState TagId Nonce Digest} {R : Finset Nonce}
    (hRespInv : ∀ tag : TagId, ∀ n : Nonce, n ∉ R →
      c ((tag, (0 : Fin sessionsPerTag)), n) ≠ none → sB.responses (tag, n) ≠ none)
    (tag : TagId) (n : Nonce) (u : Digest) :
    ∀ tag' : TagId, ∀ n' : Nonce, n' ∉ R →
      (c.cacheQuery ((tag, (0 : Fin sessionsPerTag)), n) u)
        ((tag', (0 : Fin sessionsPerTag)), n') ≠ none →
      (multipleBadAdvance tag sB
        (some (⟨n, u⟩ : TagTranscript Nonce Digest))).responses (tag', n') ≠ none := by
  intro tag' n' hn'R hne
  refine multipleBadAdvance_responses_ne_none u fun htagn => hRespInv tag' n' hn'R ?_
  have hne_cell : ((tag', (0 : Fin sessionsPerTag)), n') ≠
      ((tag, (0 : Fin sessionsPerTag)), n) := by
    intro h
    exact htagn (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2) h))
  rwa [OracleSpec.QueryCache.cacheQuery_of_ne _ _ hne_cell] at hne

end UnlinkReduction

end DirectCouplingTagQuery

section DirectCouplingUniformTable

variable {TagId Nonce Digest : Type} {sessionsPerTag : ℕ}

namespace UnlinkReduction

/-! ### Tag query over a uniform table

A tag query with a free session slot, as a step of the two coupled experiments that draw the table
`gS` uniformly and complete the cache `c` with it. The nonce is drawn first
(`evalDistEq_multipleBadTableHandlerFine_run_tag_query_bind`,
`evalDistEq_singleTableHandler_run'_tag_query_bind`). When the slot-0 cell read by M is uncached,
its digest is drawn next and joins the cache
(`evalDistEq_uniformSample_bind_tableExtending_of_none`), so that a bound at every digest gives the
bound at the nonce (`prEvent_multipleBadTableHandlerFine_run_le_of_slotZero_eq_none`). -/

/-- An uncached cell `x` of the uniform table completing a cache `c` can be drawn on its own:
continuing with the value at `x` and the completed table is equal in distribution to drawing `u`,
caching it at `x`, and continuing with `u` and the table completing the larger cache. -/
lemma evalDistEq_uniformSample_bind_tableExtending_of_none {D α : Type} [DecidableEq D] [Finite D]
    [SampleableType Digest] [SampleableType (D → Digest)]
    (c : (D →ₒ Digest).QueryCache) {x : D} (hc : c x = none)
    (f : Digest → (D → Digest) → ProbComp α) :
    (do let g ← $ᵗ (D → Digest)
        f (OracleComp.tableExtending c g x) (OracleComp.tableExtending c g)) =ᵈ
      (do let u ← $ᵗ Digest
          let g ← $ᵗ (D → Digest)
          f u (OracleComp.tableExtending (c.cacheQuery x u) g)) := by
  let : MeasurableSpace Digest := ⊤
  let : MeasurableSpace α := ⊤
  refine .of_evalDist_eq ((evalDist_bind_bind_update ($ᵗ Digest) ($ᵗ (D → Digest))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample x
    (fun g => f (OracleComp.tableExtending c g x) (OracleComp.tableExtending c g))).symm.trans ?_)
  congr 1
  refine bind_congr fun u => ?_
  refine bind_congr fun g => ?_
  rw [← OracleComp.tableExtending_update_of_none c g hc u, OracleComp.tableExtending_cacheQuery,
    Function.update_self]

variable [DecidableEq TagId] [Fintype TagId] [Fintype Nonce] [SampleableType Nonce]
  [DecidableEq Digest] [SampleableType Digest]

/-- **S tag query, nonce first.** At a state with a free slot `⟨s.sessionsUsed tag, hslot⟩`, the
single-session run of a tag query followed by `k` over a uniform table is equal in distribution to
drawing the nonce `n`, then the table, and running `k` on the transcript whose digest is the cell
of that slot at `n`. -/
lemma evalDistEq_singleTableHandler_run'_tag_query_bind
    (c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache) (tag : TagId)
    (k : (UnlinkOracleSpec TagId Nonce Digest).Range (Sum.inl tag) →
      OracleComp (UnlinkOracleSpec TagId Nonce Digest) Bool)
    (s : UnlinkState TagId) (hslot : s.sessionsUsed tag < sessionsPerTag) :
    (do let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (simulateQ (singleTableHandler (OracleComp.tableExtending c gS))
          (liftM (OracleSpec.query (Sum.inl tag)) >>= k)).run' s) =ᵈ
      (do let n ← $ᵗ Nonce
          let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
          (simulateQ (singleTableHandler (OracleComp.tableExtending c gS))
            (k (some (⟨n, OracleComp.tableExtending c gS
                ((tag, ⟨s.sessionsUsed tag, hslot⟩), n)⟩ :
              TagTranscript Nonce Digest)))).run'
            { s with sessionsUsed :=
                Function.update s.sessionsUsed tag (s.sessionsUsed tag + 1) }) := by
  refine .of_evalDist_eq (Eq.trans (congrArg evalDist ?_) (OracleComp.evalDist_bind_bind_swap
    ($ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)) ($ᵗ Nonce) _))
  simp only [singleTable_run'_query_bind']
  refine bind_congr fun gS => ?_
  rw [slotPositive_S_tag_step c gS tag s hslot]
  exact bind_assoc ..

variable [DecidableEq Nonce] [NeZero sessionsPerTag]

/-- **M-Fine tag query, nonce first.** At a state with a free slot, any observation of the M-Fine
run of a tag query followed by `k` over a uniform table is equal in distribution to drawing the
nonce `n`, then the tables, and observing the run of `k` on the transcript whose digest is the
slot-0 cell at `n`, from the state advanced by that transcript. -/
lemma evalDistEq_multipleBadTableHandlerFine_run_tag_query_bind {α : Type}
    (observe : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) → α)
    (c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache) (tag : TagId)
    (k : (UnlinkOracleSpec TagId Nonce Digest).Range (Sum.inl tag) →
      OracleComp (UnlinkOracleSpec TagId Nonce Digest) Bool)
    (s : UnlinkState TagId) (sB : UnlinkBadState TagId Nonce Digest)
    (hslot : s.sessionsUsed tag < sessionsPerTag) :
    (do let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        observe <$>
          (simulateQ (multipleBadTableHandlerFine
            (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
              (OracleComp.tableExtending c gS)) gFine)
            (liftM (OracleSpec.query (Sum.inl tag)) >>= k)).run (s, sB)) =ᵈ
      (do let n ← $ᵗ Nonce
          let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
          let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
          observe <$>
            (simulateQ (multipleBadTableHandlerFine
              (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
                (OracleComp.tableExtending c gS)) gFine)
              (k (some (⟨n, OracleComp.tableExtending c gS
                  ((tag, (0 : Fin sessionsPerTag)), n)⟩ :
                TagTranscript Nonce Digest)))).run
              ({ s with sessionsUsed :=
                  Function.update s.sessionsUsed tag (s.sessionsUsed tag + 1) },
                multipleBadAdvance tag sB
                  (some (⟨n, OracleComp.tableExtending c gS
                    ((tag, (0 : Fin sessionsPerTag)), n)⟩ :
                    TagTranscript Nonce Digest)))) := by
  let : MeasurableSpace Digest := ⊤
  let : MeasurableSpace Nonce := ⊤
  let : MeasurableSpace α := ⊤
  refine .of_evalDist_eq (Eq.trans (congrArg evalDist ?_)
    (evalDist_bind_bind_bind_rotate _ _ ($ᵗ Nonce) _ .of_discrete))
  simp only [multipleBadTableFine_run_query_bind', map_bind]
  refine bind_congr fun gS => ?_
  refine bind_congr fun gFine => ?_
  rw [slotPositive_MFine_tag_step c gS gFine tag s sB hslot]
  exact bind_assoc ..

/-- **Uncached slot-0 cell.** Suppose the cell `((tag, 0), n)` read by the M side is uncached and,
for every digest `u`, the M-side output probability with `u` cached there is at most the S-side
output probability plus the bad probability plus `ε`. Then the same bound holds over a uniform
digest: on the M side it is the table's own cell, on the S side a fresh draw cached at slot 0. -/
lemma prEvent_multipleBadTableHandlerFine_run_le_of_slotZero_eq_none (out : Bool) (ε : ℝ≥0∞)
    (c : (((TagId × Fin sessionsPerTag) × Nonce) →ₒ Digest).QueryCache) (tag : TagId) (n : Nonce)
    (hc : c ((tag, (0 : Fin sessionsPerTag)), n) = none)
    (k : Option (TagTranscript Nonce Digest) →
      OracleComp (UnlinkOracleSpec TagId Nonce Digest) Bool)
    (s : UnlinkState TagId) (sB : UnlinkBadState TagId Nonce Digest)
    (h : ∀ u : Digest,
      Pr{let b ← (do
          let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
          let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
          (fun z : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) => z.1) <$>
            (simulateQ (multipleBadTableHandlerFine
              (slotZeroSubTable (sessionsPerTag := sessionsPerTag) (OracleComp.tableExtending
                (c.cacheQuery ((tag, (0 : Fin sessionsPerTag)), n) u) gS)) gFine)
              (k (some ⟨n, u⟩))).run (s, multipleBadAdvance tag sB (some ⟨n, u⟩)))}[b = out] ≤
        Pr{let b ← (do
          let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
          (simulateQ (singleTableHandler (OracleComp.tableExtending
            (c.cacheQuery ((tag, (0 : Fin sessionsPerTag)), n) u) gS))
            (k (some ⟨n, u⟩))).run' s)}[b = out] +
        Pr{let z ← (do
          let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
          let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
          (fun z : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) =>
              (z.1, z.2.2)) <$>
            (simulateQ (multipleBadTableHandlerFine
              (slotZeroSubTable (sessionsPerTag := sessionsPerTag) (OracleComp.tableExtending
                (c.cacheQuery ((tag, (0 : Fin sessionsPerTag)), n) u) gS)) gFine)
              (k (some ⟨n, u⟩))).run
              (s, multipleBadAdvance tag sB (some ⟨n, u⟩)))}[z.2.bad = true] + ε) :
    Pr{let b ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (fun z : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) => z.1) <$>
          (simulateQ (multipleBadTableHandlerFine
            (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
              (OracleComp.tableExtending c gS)) gFine)
            (k (some ⟨n, OracleComp.tableExtending c gS
              ((tag, (0 : Fin sessionsPerTag)), n)⟩))).run
            (s, multipleBadAdvance tag sB (some ⟨n, OracleComp.tableExtending c gS
              ((tag, (0 : Fin sessionsPerTag)), n)⟩)))}[b = out] ≤
      Pr{let b ← (do
        let u ← $ᵗ Digest
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (simulateQ (singleTableHandler (OracleComp.tableExtending
          (c.cacheQuery ((tag, (0 : Fin sessionsPerTag)), n) u) gS))
          (k (some ⟨n, u⟩))).run' s)}[b = out] +
      Pr{let z ← (do
        let gS ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
        (fun z : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) =>
            (z.1, z.2.2)) <$>
          (simulateQ (multipleBadTableHandlerFine
            (slotZeroSubTable (sessionsPerTag := sessionsPerTag)
              (OracleComp.tableExtending c gS)) gFine)
            (k (some ⟨n, OracleComp.tableExtending c gS
              ((tag, (0 : Fin sessionsPerTag)), n)⟩))).run
            (s, multipleBadAdvance tag sB (some ⟨n, OracleComp.tableExtending c gS
              ((tag, (0 : Fin sessionsPerTag)), n)⟩)))}[z.2.bad = true] + ε := by
  have hM_marg {α : Type}
      (observe : Bool × (UnlinkState TagId × UnlinkBadState TagId Nonce Digest) → α) :=
    evalDistEq_uniformSample_bind_tableExtending_of_none c hc fun u T => do
      let gFine ← $ᵗ ((TagId × Fin sessionsPerTag) × Nonce → Digest)
      observe <$>
        (simulateQ (multipleBadTableHandlerFine
          (slotZeroSubTable (sessionsPerTag := sessionsPerTag) T) gFine) (k (some ⟨n, u⟩))).run
          (s, multipleBadAdvance tag sB (some ⟨n, u⟩))
  rw [(hM_marg (fun z => z.1)).prEvent_eq, (hM_marg (fun z => (z.1, z.2.2))).prEvent_eq]
  rw [show ∀ a b c : ℝ≥0∞, a + b + c = a + b + 0 + c from
        fun a b c => by ring]
  exact prEvent_bind_le_add_bad_disagree (mx := ($ᵗ Digest : ProbComp Digest))
    (D := fun _ : Digest => False) (by simp) fun u _ _ => h u

end UnlinkReduction

end DirectCouplingUniformTable

end PRFTagReader
