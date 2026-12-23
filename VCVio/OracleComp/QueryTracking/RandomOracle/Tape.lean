/-
Copyright (c) 2026 Alexander Hicks, Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Tom Wambsgans
-/

module

public import VCVio.OracleComp.ProbComp.IndepProductEvents
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Sum
import ToMathlib.Probability.TailSums

/-!
# The answer tape of a lazy random oracle

`tapeCachingImpl D R` answers like the lazy random oracle `OracleSpec.randomOracle`, except that
its fresh answers are taken in order off a list supplied ahead of time, falling back to fresh
uniform sampling once the list runs out. Averaged over a list of `m` independent uniform values
it *is* the lazy random oracle, jointly in the output and the final cache
(`evalDist_run_randomOracle_eq_tapeList`). Unlike the full-table identification of
`EagerTable.lean`, which pre-samples an answer for every point of the domain, the tape exposes
the *order* in which fresh answers were produced, and so has one independent coordinate per
fresh answer rather than one per domain point. That is what turns a statement about the tuple of
fresh answers — a product bound of `IndepProductEvents.lean` — into a statement about a
random-oracle run (`evalDist_run_randomOracle_setOf_le_of_transport`, and
`prEvent_run_randomOracle_le_of_transport` for an event observed in `Prop`, which needs no
measurable space on `R`).

Transporting an event of the final cache back to an event of the tape needs to know which tape
position each cache entry came from. `positionAux` instruments the tape state with that
bookkeeping: a position map `D → Option ℕ` and a count of the tape entries consumed.
`PositionInv` is the invariant its run maintains, and
`exists_pos_of_mem_support_run_tapeCachingImpl` is the consequence a caller wants: if the final
cache has at most `q` entries — the query bound, in the `QueryCache.enncard ≤ q` shape — then
every cache entry of a run on a length-`q` tape carries the tape value at its own position, and
distinct cache entries sit at distinct positions. The cache bound is what rules out the
fallback answers, which are not tape values: an off-tape answer requires the tape to have run
out first, hence `q + 1` cache entries.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace AnswerTape

variable {D R : Type}

section TapeDraw

variable [SampleableType R]

/-! ## The tape draw, as a list -/

/-- `m` independent uniform draws from `R`, collected as a list. -/
noncomputable def tapeList (R : Type) [SampleableType R] (m : ℕ) : ProbComp (List R) :=
  OracleComp.replicate m ($ᵗ R)

/-- Reading the uniform tuple as a list gives the list sampler. -/
theorem tapeList_eq_map_answerTape (R : Type) [SampleableType R] (m : ℕ) :
    tapeList R m = List.ofFn <$> answerTape R m := by
  rw [tapeList, answerTape_eq_sampleIID, ProbComp.sampleIID, map_ofFn_mOfFn_const]

@[simp] theorem tapeList_zero : tapeList R 0 = pure [] := by
  simp [tapeList]

theorem tapeList_succ (m : ℕ) :
    tapeList R (m + 1) =
      (do let u ← ($ᵗ R : ProbComp R)
          let l ← tapeList R m
          return u :: l) :=
  replicate_succ_bind _ _

end TapeDraw

/-! ## Independent blocks and causal selected counts

`blockRunOf` samples an arbitrary left block and an independent right IID block, retaining both
complete blocks beside the entire run result.
A cell-selection event whose probability is unchanged by overwriting that cell can be charged
at a supplied fresh-hit rate. Summing the per-cell selections bounds the union by the expected
full selected count, without imposing a deterministic cap on that count.
-/

/-- Repeated independent runs of a fixed draw, collected as a list. -/
def iidTapeList {B : Type} (rightDraw : ProbComp B) (length : Nat) :
    ProbComp (List B) :=
  OracleComp.replicate length rightDraw

/-- The IID list runs the standard replication program. -/
theorem iidTapeList_eq_replicate {B : Type} (draw : ProbComp B) (n : ℕ) :
    iidTapeList draw n = OracleComp.replicate n draw := by rw [iidTapeList]

/-- Zero independent draws form the empty list. -/
theorem iidTapeList_zero {B : Type} (rightDraw : ProbComp B) :
    iidTapeList rightDraw 0 = pure [] :=
  replicate_zero _

/-- A successor IID tape consists of one draw followed by the remaining draws. -/
theorem iidTapeList_succ {B : Type} (rightDraw : ProbComp B) (length : Nat) :
    iidTapeList rightDraw (length + 1) =
      (do let value ← rightDraw
          let rest ← iidTapeList rightDraw length
          return value :: rest) :=
  replicate_succ_bind _ _

/-- One independent left block and a right IID tape, retained beside the complete run result. -/
@[expose] noncomputable def blockRunOf {A B ρ : Type}
    (leftBlock : ProbComp (List A)) (rightDraw : ProbComp B)
    (run : List A → List B → ProbComp ρ) (rightLength : Nat) :
    ProbComp ((List A × List B) × ρ) := do
  let leftTape ← leftBlock
  let rightTape ← iidTapeList rightDraw rightLength
  (fun result => ((leftTape, rightTape), result)) <$> run leftTape rightTape

/-- Supported blocked results are supported runs at their own supported sampled blocks. -/
theorem mem_support_blockRunOf {A B ρ : Type}
    (leftBlock : ProbComp (List A)) (rightDraw : ProbComp B)
    (run : List A → List B → ProbComp ρ) (rightLength : Nat)
    (outcome : (List A × List B) × ρ)
    (hmem : outcome ∈ support (blockRunOf leftBlock rightDraw run rightLength)) :
    outcome.1.1 ∈ support leftBlock ∧
      outcome.1.2 ∈ support (iidTapeList rightDraw rightLength) ∧
        outcome.2 ∈ support (run outcome.1.1 outcome.1.2) := by
  simp only [blockRunOf, mem_support_bind_iff, support_map] at hmem
  obtain ⟨leftTape, hleft, rightTape, hright, result, hresult, rfl⟩ := hmem
  exact ⟨hleft, hright, hresult⟩

/-- Redrawing one cell from its fixed law preserves the right IID tape's distribution. -/
theorem evalDist_iidTapeList_set {B γ : Type} (rightDraw : ProbComp B) :
    ∀ (length index : Nat), index < length →
      ∀ (continuation : List B → ProbComp γ),
        iidTapeList rightDraw length >>= continuation =ᵈ
          (iidTapeList rightDraw length >>= fun tape =>
            rightDraw >>= fun value => continuation (tape.set index value)) := by
  intro length
  induction length with
  | zero => exact fun _ hindex => absurd hindex (Nat.not_lt_zero _)
  | succ remaining ih =>
    intro index hindex continuation
    cases index with
    | zero =>
      simp only [iidTapeList_succ, bind_assoc, pure_bind, List.set_cons_zero]
      exact (OracleComp.EvalDistEq.bind_bind_swap _ (iidTapeList rightDraw remaining)
        fun value rest => continuation (value :: rest)).trans
          (OracleComp.EvalDistEq.bind_const rightDraw _).symm
    | succ smaller =>
      simp only [iidTapeList_succ, bind_assoc, pure_bind, List.set_cons_succ]
      exact EvalDistEq.bind_right _ fun head =>
        ih smaller (Nat.lt_of_succ_lt_succ hindex) fun rest => continuation (head :: rest)

/-- Uniform IID draws agree exactly with the canonical uniform answer tape program. -/
theorem iidTapeList_uniform_eq_tapeList {B : Type} [SampleableType B] (length : Nat) :
    iidTapeList ($ᵗ B : ProbComp B) length = tapeList B length := by
  rw [iidTapeList, tapeList]

/-- A cell read back after it was overwritten is the value it was overwritten with. -/
private theorem eq_of_getElem?_set {B : Type} (tape : List B) (index : Nat) (value other : B)
    (hread : (tape.set index value)[index]? = some other) : other = value := by
  grind

open scoped Classical in
/-- A causal selected count charges one target cell at its fresh-hit rate. -/
theorem prob_selected_hit_le_of_causal {A B ρ : Type}
    (leftBlock : ProbComp (List A)) (rightDraw : ProbComp B)
    (run : List A → List B → ProbComp ρ)
    (len : ρ → Nat)
    (rightLength index : Nat) (hindex : index < rightLength)
    (goodBlock : List A → Prop) (hit : List A → B → Prop)
    (rate : ℝ≥0∞)
    (hrate : ∀ leftTape, goodBlock leftTape →
      Pr{let value ← rightDraw}[hit leftTape value] ≤ rate)
    (hcausal : ∀ (leftTape : List A) (rightTape : List B) (value : B),
      Pr{let z ← run leftTape (rightTape.set index value)}[index < len z] =
        Pr{let z ← run leftTape rightTape}[index < len z]) :
    Pr{let outcome ← blockRunOf leftBlock rightDraw run rightLength}[
          index < len outcome.2 ∧ goodBlock outcome.1.1 ∧
          ∃ value, outcome.1.2[index]? = some value ∧ hit outcome.1.1 value] ≤
      Pr{let outcome ← blockRunOf leftBlock rightDraw run rightLength}[
          index < len outcome.2] * rate := by
  classical
  set target : List A → List B → ℝ≥0∞ := fun leftTape rightTape =>
    Pr{let result ← run leftTape rightTape}[index < len result] with htarget
  -- The selection alone, with the blocks forgotten.
  have hright : Pr{let outcome ← blockRunOf leftBlock rightDraw run rightLength}[
        index < len outcome.2] =
      ∑' leftTape, Pr{let x ← leftBlock}[x = leftTape] *
        ∑' rightTape, Pr{let x ← iidTapeList rightDraw rightLength}[x = rightTape] *
          target leftTape rightTape := by
    rw [blockRunOf, OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun leftTape => congrArg _ ?_
    rw [OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun rightTape => congrArg _ ?_
    rw [prEvent_map]
  -- The charged event, after one cell of the target block is redrawn.
  have hleft : Pr{let outcome ← blockRunOf leftBlock rightDraw run rightLength}[
        index < len outcome.2 ∧ goodBlock outcome.1.1 ∧
          ∃ value, outcome.1.2[index]? = some value ∧ hit outcome.1.1 value] =
      ∑' leftTape, Pr{let x ← leftBlock}[x = leftTape] *
        ∑' rightTape, Pr{let x ← iidTapeList rightDraw rightLength}[x = rightTape] *
          Pr{let value ← rightDraw; let result ← run leftTape (rightTape.set index value)}[
            index < len result ∧ goodBlock leftTape ∧
              ∃ other, (rightTape.set index value)[index]? = some other ∧
                hit leftTape other] := by
    rw [blockRunOf]
    refine ((EvalDistEq.bind_right leftBlock fun leftTape =>
      evalDist_iidTapeList_set rightDraw rightLength index hindex
        fun rightTape => (fun result => ((leftTape, rightTape), result)) <$>
          run leftTape rightTape).prEvent_eq _).trans ?_
    rw [OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun leftTape => congrArg _ ?_
    rw [OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun rightTape => congrArg _ ?_
    simp only [prEvent_norm]
  rw [hleft, hright, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun leftTape => ?_
  rw [mul_assoc, ← ENNReal.tsum_mul_right]
  refine mul_le_mul' le_rfl (tsum_le_tsum fun rightTape => ?_)
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  have hfactor := prEvent_bind_and_eq_mul rightDraw
    (fun value => run leftTape (rightTape.set index value)) (fun z => index < len z)
    (fun value => goodBlock leftTape ∧ hit leftTape value) (hcausal leftTape rightTape)
  refine le_trans ?_ (hfactor.trans_le (mul_le_mul' le_rfl ?_))
  · refine OracleComp.prEvent_bind_mono_of_support _ _ _ fun value _ => ?_
    apply prEvent_mono
    rintro z ⟨hselected, hgood, other, hread, hhit⟩
    exact ⟨hselected, hgood, (eq_of_getElem?_set rightTape index value other hread) ▸ hhit⟩
  · by_cases hg : goodBlock leftTape
    · simpa only [hg, true_and] using hrate leftTape hg
    · simp [hg]

/-- The sum of per-cell selection probabilities is bounded by the expected count. -/
theorem sum_prob_selected_le_expected_of {A B ρ : Type}
    (leftBlock : ProbComp (List A)) (rightDraw : ProbComp B)
    (run : List A → List B → ProbComp ρ)
    (len : ρ → Nat)
    (rightLength : Nat) :
    (∑ index : Fin rightLength,
        Pr{let outcome ← blockRunOf leftBlock rightDraw run rightLength}[
          index.val < len outcome.2]) ≤
      ∑' outcome, Pr{let x ← blockRunOf leftBlock rightDraw run rightLength}[x = outcome] *
        ((len outcome.2 : Nat) : ℝ≥0∞) := by
  let draw := blockRunOf leftBlock rightDraw run rightLength
  let : MeasurableSpace ((List A × List B) × ρ) := ⊤
  rw [← lintegral_evalDist_eq_tsum,
    lintegral_coe_nat_eq_tsum (f := fun z : (List A × List B) × ρ => len z.2)
      Measurable.of_discrete,
    Fin.sum_univ_eq_sum_range (fun i => Pr{let z ← draw}[i < len z.2])]
  simp_rw [prEvent_eq_evalDist_of_discrete]
  exact sum_le_tsum _

open scoped Classical in
/-- The union of selected target hits is bounded by the expected count times the fresh-hit rate. -/
theorem prob_exists_hit_le_expected_of_causal {A B ρ : Type}
    (leftBlock : ProbComp (List A)) (rightDraw : ProbComp B)
    (run : List A → List B → ProbComp ρ)
    (len : ρ → Nat)
    (rightLength : Nat)
    (goodBlock : List A → Prop) (hit : List A → B → Prop)
    (rate : ℝ≥0∞)
    (hrate : ∀ leftTape, goodBlock leftTape →
      Pr{let value ← rightDraw}[hit leftTape value] ≤ rate)
    (hcausal : ∀ (index : Nat) (leftTape : List A) (rightTape : List B)
        (value : B),
      Pr{let z ← run leftTape (rightTape.set index value)}[index < len z] =
        Pr{let z ← run leftTape rightTape}[index < len z]) :
    Pr{let outcome ← blockRunOf leftBlock rightDraw run rightLength}[
            ∃ index : Fin rightLength, index.val < len outcome.2 ∧
            goodBlock outcome.1.1 ∧
            ∃ value, outcome.1.2[index.val]? = some value ∧ hit outcome.1.1 value] ≤
      (∑' outcome, Pr{let x ← blockRunOf leftBlock rightDraw run rightLength}[x = outcome] *
        ((len outcome.2 : Nat) : ℝ≥0∞)) * rate := by
  classical
  refine (prEvent_exists_le _ _).trans ((Finset.sum_le_sum fun index _ =>
    prob_selected_hit_le_of_causal leftBlock rightDraw run len rightLength index.val
      index.isLt goodBlock hit rate hrate (hcausal index.val)).trans ?_)
  rw [← Finset.sum_mul]
  gcongr
  exact sum_prob_selected_le_expected_of leftBlock rightDraw run len rightLength

section TapeOracle

variable [DecidableEq D] [SampleableType R]

/-! ## The tape-consuming lazy oracle -/

/-- The lazy random oracle with its fresh answers taken in order from a supplied list, sampling
uniformly once the list is exhausted. Its state is the answer cache together with the
unconsumed tape. -/
def tapeCachingImpl (D R : Type) [DecidableEq D] [SampleableType R] :
    QueryImpl (D →ₒ R) (StateT ((D →ₒ R).QueryCache × List R) ProbComp) where
  toFun t := StateT.mk fun s =>
    match s.1 t with
    | some u => pure (u, s)
    | none => match s.2 with
        | u :: l => pure (u, (s.1.cacheQuery t u, l))
        | [] => (fun u => (u, (s.1.cacheQuery t u, []))) <$> ($ᵗ R : ProbComp R)

theorem tapeCachingImpl_run_some {t : D} {c : (D →ₒ R).QueryCache} {l : List R} {u : R}
    (h : c t = some u) :
    ((tapeCachingImpl D R) t).run (c, l) = pure (u, (c, l)) := by
  simp [tapeCachingImpl, h]

theorem tapeCachingImpl_run_cons {t : D} {c : (D →ₒ R).QueryCache} {u : R} {l : List R}
    (h : c t = none) :
    ((tapeCachingImpl D R) t).run (c, u :: l) = pure (u, (c.cacheQuery t u, l)) := by
  simp [tapeCachingImpl, h]

theorem tapeCachingImpl_run_nil {t : D} {c : (D →ₒ R).QueryCache} (h : c t = none) :
    ((tapeCachingImpl D R) t).run (c, []) =
      (fun u => (u, (c.cacheQuery t u, ([] : List R)))) <$> ($ᵗ R : ProbComp R) := by
  simp [tapeCachingImpl, h]

/-! ## The identification -/

/-- **The lazy random oracle is the tape-consuming oracle averaged over an iid tape.** For every
tape length `m`, running `oa` under the lazy random oracle from cache `c` has the same joint
distribution of output and final cache as drawing `m` independent uniform answers, running `oa`
under `tapeCachingImpl` from `c` with that tape, and forgetting the unconsumed tape. -/
theorem evalDist_run_randomOracle_eq_tapeList {α : Type}
    (oa : OracleComp (D →ₒ R) α) (c : (D →ₒ R).QueryCache) (m : ℕ) :
    letI : MeasurableSpace (α × (D →ₒ R).QueryCache) := ⊤
    𝒟[(simulateQ (OracleSpec.randomOracle (spec := (D →ₒ R))) oa).run c] =
      𝒟[(do let l ← tapeList R m
            let z ← (simulateQ (tapeCachingImpl D R) oa).run (c, l)
            return (z.1, z.2.1))] := by
  let _ : MeasurableSpace (α × (D →ₒ R).QueryCache) := ⊤
  let _ : MeasurableSpace (List R) := ⊤
  induction oa using OracleComp.inductionOn generalizing c m with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    rw [_root_.evalDist_bind_const, measure_univ, one_smul]
  | query_bind t k ih =>
    simp only [run_simulateQ_query_bind]
    rcases hc : c t with _ | u
    · rw [QueryImpl.withCaching_run_none _ hc, bind_map_left]
      cases m with
      | zero =>
        simp only [tapeList_zero, pure_bind, tapeCachingImpl_run_nil hc, bind_map_left, bind_assoc]
        exact _root_.evalDist_bind_congr _ _ _ fun u => by
          simpa only [tapeList_zero, pure_bind] using ih u (c.cacheQuery t u) 0
      | succ m' =>
        simp only [tapeList_succ, bind_assoc, pure_bind, tapeCachingImpl_run_cons hc]
        exact _root_.evalDist_bind_congr _ _ _ fun u => ih u (c.cacheQuery t u) m'
    · rw [QueryImpl.withCaching_run_some _ hc, pure_bind]
      simp only [tapeCachingImpl_run_some hc, pure_bind]
      exact ih u c m

end TapeOracle

/-! ## The position instrumentation -/

/-- The position bookkeeping of one `tapeCachingImpl` step, as an auxiliary state
`(D → Option ℕ) × ℕ`: a query answered off the tape records the position it consumed and
advances the counter, while a cache hit and an answer sampled after the tape ran out record
nothing. -/
def positionAux (D R : Type) [DecidableEq D] :
    (t : D) → ((D →ₒ R).QueryCache × List R) → R → ((D →ₒ R).QueryCache × List R) →
      ((D → Option ℕ) × ℕ) → (D → Option ℕ) × ℕ :=
  fun t s _ _ p =>
    match s.1 t, s.2 with
    | none, _ :: _ => (Function.update p.1 t (some p.2), p.2 + 1)
    | _, _ => p

/-- The invariant maintained by the position instrumentation of a `tapeCachingImpl` run on the
tape `L`, relating the answer cache `c`, the unconsumed tape `l`, the position map `pm` and the
number `next` of tape entries consumed. -/
structure PositionInv (L : List R) (c : (D →ₒ R).QueryCache) (l : List R)
    (pm : D → Option ℕ) (next : ℕ) : Prop where
  /-- A recorded position has been consumed, and its cache entry is the tape value there. -/
  pos_spec : ∀ t n, pm t = some n → n < next ∧ c t = L[n]?
  /-- Distinct cached queries record distinct positions. -/
  pos_inj : ∀ t t' n, pm t = some n → pm t' = some n → t = t'
  /-- The consumed and unconsumed parts exhaust the tape. -/
  length_add : l.length + next = L.length
  /-- The unconsumed tape is the tail of `L` from the current position. -/
  getElem?_eq : ∀ i, l[i]? = L[next + i]?
  /-- No more positions have been consumed than there are cache entries. -/
  le_enncard : (next : ℝ≥0∞) ≤ c.enncard
  /-- A cache entry without a position was answered after the tape ran out. -/
  eq_nil_of_none : ∀ t, c t ≠ none → pm t = none → l = []
  /-- A cache entry without a position is one entry beyond the consumed positions. -/
  enncard_of_none : ∀ t, c t ≠ none → pm t = none → (next : ℝ≥0∞) + 1 ≤ c.enncard

namespace PositionInv

/-- The empty cache with the full tape unconsumed satisfies the invariant. -/
theorem empty (L : List R) :
    PositionInv L (∅ : (D →ₒ R).QueryCache) L (fun _ => none) 0 where
  pos_spec _ _ h := absurd h (by simp)
  pos_inj _ _ _ h := absurd h (by simp)
  length_add := by simp
  getElem?_eq i := by simp
  le_enncard := by simp
  eq_nil_of_none t h := absurd (QueryCache.empty_apply t) h
  enncard_of_none t h := absurd (QueryCache.empty_apply t) h

end PositionInv

variable [DecidableEq D]

private theorem positionAux_of_some {t : D} {c : (D →ₒ R).QueryCache} {l : List R} {u : R}
    (h : c t = some u) (x : R) (s' : (D →ₒ R).QueryCache × List R) (p : (D → Option ℕ) × ℕ) :
    positionAux D R t (c, l) x s' p = p := by simp [positionAux, h]

private theorem positionAux_of_nil {t : D} {c : (D →ₒ R).QueryCache} (h : c t = none)
    (x : R) (s' : (D →ₒ R).QueryCache × List R) (p : (D → Option ℕ) × ℕ) :
    positionAux D R t (c, []) x s' p = p := by simp [positionAux, h]

private theorem positionAux_of_cons {t : D} {c : (D →ₒ R).QueryCache} {u : R} {l : List R}
    (h : c t = none) (x : R) (s' : (D →ₒ R).QueryCache × List R) (p : (D → Option ℕ) × ℕ) :
    positionAux D R t (c, u :: l) x s' p =
      (Function.update p.1 t (some p.2), p.2 + 1) := by simp [positionAux, h]

variable [SampleableType R]

/-- Every step of the instrumented tape oracle preserves `PositionInv`. -/
private theorem positionInv_step (L : List R) (t : D)
    (s : ((D →ₒ R).QueryCache × List R) × (D → Option ℕ) × ℕ)
    (hs : PositionInv L s.1.1 s.1.2 s.2.1 s.2.2)
    (y : R × ((D →ₒ R).QueryCache × List R) × (D → Option ℕ) × ℕ)
    (hy : y ∈ support
      ((QueryImpl.extendState (tapeCachingImpl D R) (positionAux D R) t).run s)) :
    PositionInv L y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2 := by
  obtain ⟨⟨c, l⟩, pm, nx⟩ := s
  replace hs : PositionInv L c l pm nx := hs
  rw [QueryImpl.extendState_apply, mem_support_bind_iff] at hy
  obtain ⟨p, hp, hy⟩ := hy
  rw [support_pure, Set.mem_singleton_iff] at hy
  subst hy
  rcases hc : c t with _ | u₀
  · rcases l with _ | ⟨u, l'⟩
    · rw [tapeCachingImpl_run_nil hc, support_map, support_uniformSample, Set.image_univ] at hp
      obtain ⟨u, hu⟩ := hp
      subst hu
      rw [positionAux_of_nil hc]
      change PositionInv L (c.cacheQuery t u) [] pm nx
      have hpmt : pm t = none := by
        rcases hpm : pm t with _ | n
        · rfl
        · obtain ⟨hlt, hval⟩ := hs.pos_spec t n hpm
          have hnx : nx = L.length := by simpa using hs.length_add
          rw [hc, List.getElem?_eq_getElem (by omega)] at hval
          exact absurd hval (by simp)
      have hen : (c.cacheQuery t u).enncard = c.enncard + 1 :=
        QueryCache.enncard_cacheQuery c t u hc
      refine ⟨fun t' n hn => ?_, hs.pos_inj, hs.length_add, hs.getElem?_eq, ?_,
        fun _ _ _ => rfl, fun _ _ _ => ?_⟩
      · have hne : t' ≠ t := fun h => by rw [h, hpmt] at hn; exact absurd hn (by simp)
        exact ⟨(hs.pos_spec t' n hn).1,
          (QueryCache.cacheQuery_of_ne c u hne).trans (hs.pos_spec t' n hn).2⟩
      · exact hen ▸ le_add_right hs.le_enncard
      · exact hen ▸ add_le_add hs.le_enncard le_rfl
    · rw [tapeCachingImpl_run_cons hc, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      rw [positionAux_of_cons hc]
      change PositionInv L (c.cacheQuery t u) l' (Function.update pm t (some nx)) (nx + 1)
      have hen : (c.cacheQuery t u).enncard = c.enncard + 1 :=
        QueryCache.enncard_cacheQuery c t u hc
      have hu : c.cacheQuery t u t = L[nx]? := by
        rw [QueryCache.cacheQuery_self]
        simpa using hs.getElem?_eq 0
      have hvac : ∀ t', (c.cacheQuery t u) t' ≠ none →
          Function.update pm t (some nx) t' = none → False := by
        intro t' h₁ h₂
        rcases eq_or_ne t' t with rfl | hne
        · rw [Function.update_self] at h₂; exact absurd h₂ (by simp)
        · rw [Function.update_of_ne hne] at h₂
          rw [QueryCache.cacheQuery_of_ne c u hne] at h₁
          exact absurd (hs.eq_nil_of_none t' h₁ h₂) (by simp)
      refine ⟨fun t' n hn => ?_, fun t₁ t₂ n h₁ h₂ => ?_, ?_, fun i => ?_, ?_,
        fun t' h₁ h₂ => (hvac t' h₁ h₂).elim, fun t' h₁ h₂ => (hvac t' h₁ h₂).elim⟩
      · rcases eq_or_ne t' t with rfl | hne
        · rw [Function.update_self, Option.some_inj] at hn
          exact hn ▸ ⟨Nat.lt_succ_self _, hu⟩
        · rw [Function.update_of_ne hne] at hn
          exact ⟨(hs.pos_spec t' n hn).1.trans (Nat.lt_succ_self _),
            (QueryCache.cacheQuery_of_ne c u hne).trans (hs.pos_spec t' n hn).2⟩
      · rcases eq_or_ne t₁ t with rfl | hne₁
        · rcases eq_or_ne t₂ t₁ with rfl | hne₂
          · rfl
          · rw [Function.update_self, Option.some_inj] at h₁
            rw [Function.update_of_ne hne₂] at h₂
            exact absurd (hs.pos_spec t₂ n h₂).1 (by omega)
        · rw [Function.update_of_ne hne₁] at h₁
          rcases eq_or_ne t₂ t with rfl | hne₂
          · rw [Function.update_self, Option.some_inj] at h₂
            exact absurd (hs.pos_spec t₁ n h₁).1 (by omega)
          · rw [Function.update_of_ne hne₂] at h₂
            exact hs.pos_inj t₁ t₂ n h₁ h₂
      · have h := hs.length_add
        rw [List.length_cons] at h
        omega
      · have h := hs.getElem?_eq (i + 1)
        rw [List.getElem?_cons_succ] at h
        rw [h, show nx + (i + 1) = nx + 1 + i from by omega]
      · rw [hen, Nat.cast_add, Nat.cast_one]
        exact add_le_add hs.le_enncard le_rfl
  · rw [tapeCachingImpl_run_some hc, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    rw [positionAux_of_some hc]
    exact hs

/-- **Every cache entry of a tape-consuming run sits at its own tape position.** In a run of
`oa` under `tapeCachingImpl` from the empty cache on the length-`q` tape `v`, if the final cache
has at most `q` entries then each of its entries is the tape value at a position of the tape,
and distinct cached queries have distinct positions.

The cache bound is what excludes the fallback answers sampled after the tape runs out: such an
answer requires the tape to be exhausted first, so the cache would already hold `q` entries. -/
theorem exists_pos_of_mem_support_run_tapeCachingImpl {α : Type} {q : ℕ} (v : Fin q → R)
    (oa : OracleComp (D →ₒ R) α) {z : α × (D →ₒ R).QueryCache × List R}
    (hz : z ∈ support ((simulateQ (tapeCachingImpl D R) oa).run (∅, List.ofFn v)))
    (hq : z.2.1.enncard ≤ (q : ℝ≥0∞)) :
    ∃ pos : D → Option (Fin q),
      (∀ t u, z.2.1 t = some u → ∃ i, pos t = some i ∧ u = v i) ∧
      (∀ t t' i, pos t = some i → pos t' = some i → t = t') := by
  rw [← extendState_run_proj_eq (tapeCachingImpl D R) (positionAux D R) oa
    (∅, List.ofFn v) ((fun _ => none), 0), support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have hinv := simulateQ_run_preserves_inv_of_query
    (QueryImpl.extendState (tapeCachingImpl D R) (positionAux D R))
    (fun s => PositionInv (List.ofFn v) s.1.1 s.1.2 s.2.1 s.2.2)
    (fun t s hs => positionInv_step (List.ofFn v) t s hs) oa _
    (PositionInv.empty (List.ofFn v)) y hy
  have hlen : y.2.1.2.length + y.2.2.2 = q := by simpa using hinv.length_add
  have hsome (t) (ht : y.2.1.1 t ≠ none) : ∃ n, y.2.2.1 t = some n := by
    refine Option.ne_none_iff_exists'.1 fun hpm => ?_
    have h := (hinv.enncard_of_none t ht hpm).trans hq
    rw [hinv.eq_nil_of_none t ht hpm, List.length_nil, zero_add] at hlen
    exact h.not_gt (hlen ▸ ENNReal.lt_add_right (ENNReal.natCast_ne_top _) one_ne_zero)
  let pos : D → Option (Fin q) :=
    fun t => (y.2.2.1 t).bind fun n => if h : n < q then some ⟨n, h⟩ else none
  have hpos (t) (i : Fin q) (hi : pos t = some i) : y.2.2.1 t = some (i : ℕ) := by
    simp only [pos, Option.bind_eq_some_iff, Option.dite_none_right_eq_some] at hi
    obtain ⟨n, hn, h, hi⟩ := hi
    grind
  refine ⟨pos, fun t u hu => ?_, fun t t' i h h' => hinv.pos_inj t t' i (hpos t i h) (hpos t' i h')⟩
  replace hu : y.2.1.1 t = some u := hu
  obtain ⟨n, hn⟩ := hsome t (by simp [hu])
  obtain ⟨hlt, hval⟩ := hinv.pos_spec t n hn
  have hnq : n < q := by omega
  exact ⟨⟨n, hnq⟩, by simp [pos, hn, hnq], by simpa [hu, hnq] using hval⟩

/-! ## Transporting a tape bound -/

/-- **Transporting a tape bound to a lazy random-oracle run, as an event probability.** If the
tape event `E` has probability at most `b`, and off `E` no run of `oa` under `tapeCachingImpl`
on that tape can leave a final cache satisfying `P`, then the lazy random-oracle run leaves a
cache satisfying `P` with probability at most `b`. -/
theorem prEvent_run_randomOracle_le_of_transport {α : Type} (q : ℕ)
    (oa : OracleComp (D →ₒ R) α) (P : (D →ₒ R).QueryCache → Prop) (E : (Fin q → R) → Prop)
    (b : ℝ≥0∞) (hE : Pr{let v ← answerTape R q}[E v] ≤ b)
    (htransport : ∀ v : Fin q → R, ¬ E v →
      ∀ z ∈ support ((simulateQ (tapeCachingImpl D R) oa).run (∅, List.ofFn v)), ¬ P z.2.1) :
    Pr{let z ← (simulateQ (OracleSpec.randomOracle (spec := (D →ₒ R))) oa).run ∅}[P z.2] ≤
      b := by
  rw [(evalDistEq_iff_evalDist_eq.mpr (evalDist_run_randomOracle_eq_tapeList oa ∅ q)).prEvent_eq]
  refine le_trans (le_of_eq ?_) ((prEvent_bind_le_prEvent_of_forall_eq_zero (answerTape R q)
    (fun v => (simulateQ (tapeCachingImpl D R) oa).run (∅, List.ofFn v)) E (fun z => P z.2.1)
    fun v hv => ?_).trans hE)
  · simp only [tapeList_eq_map_answerTape, bind_map_left, prEvent_norm]
  · exact prEvent_eq_zero_of_forall_mem_support _ _ (htransport v hv)

variable [MeasurableSpace R] [DiscreteMeasurableSpace R]

/-- **Transporting a tape bound to a lazy random-oracle run.** If the tape event `E` has mass at
most `b`, and off `E` no run of `oa` under `tapeCachingImpl` on that tape can leave a final cache
satisfying `P`, then the lazy random-oracle run leaves a cache satisfying `P` with mass at most
`b`. -/
theorem evalDist_run_randomOracle_setOf_le_of_transport {α : Type} (q : ℕ)
    (oa : OracleComp (D →ₒ R) α) (P : (D →ₒ R).QueryCache → Prop) (E : Set (Fin q → R))
    (b : ℝ≥0∞) (hE : 𝒟[answerTape R q] E ≤ b)
    (htransport : ∀ v : Fin q → R, v ∉ E →
      ∀ z ∈ support ((simulateQ (tapeCachingImpl D R) oa).run (∅, List.ofFn v)), ¬ P z.2.1) :
    letI : MeasurableSpace (α × (D →ₒ R).QueryCache) := ⊤
    𝒟[(simulateQ (OracleSpec.randomOracle (spec := (D →ₒ R))) oa).run ∅] {z | P z.2} ≤ b := by
  let _ : MeasurableSpace (α × (D →ₒ R).QueryCache) := ⊤
  rw [← prEvent_eq_evalDist_of_discrete]
  exact prEvent_run_randomOracle_le_of_transport q oa P (· ∈ E) b
    ((prEvent_eq_evalDist_of_discrete _ _).trans_le hE) htransport

end AnswerTape
