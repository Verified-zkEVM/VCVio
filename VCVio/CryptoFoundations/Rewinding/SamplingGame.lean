/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.Rewinding.Threshold
public import VCVio.CryptoFoundations.Rewinding.ThresholdStep
import VCVio.CryptoFoundations.Rewinding.ThresholdAnalysis
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.Monad.DependentTable

/-!
# The abstract sampling game

A table `j : R → C` is drawn uniformly, and `M j` gives a verdict and an index `i : R`. If the
verdict holds, the game resamples the entry at `i` without replacement, keeping the rest of `j`,
until it has found `k` tables with verdict `true` and index `i`, or the column is exhausted
(`Rewinding.samplingGame`). It returns the tables found, the first included, and the number of
entries evaluated. The column search is the threshold step's `Rewinding.collectChildren`; it is
sampling without replacement (`ProbComp.drawUntil`) in the column
(`Rewinding.samplingGame_eq_drawUntil`). The tables found are pairwise distinct, have one index
and agree off it (`Rewinding.samplingGame_sound`).

With `aᵢ(j)` the number of entries in the column of `j` at `i` with verdict `true` and index `i`
(`Rewinding.columnHits`), `P = ∑ᵢ Pr[aᵢ(J) > 0]` (`Rewinding.hitMass`), `N = |C|` and
`κ = (k − 1)/N`, the game evaluates at most `1 + (k − 1)·P` entries in expectation
(`Rewinding.samplingGame_expectedCalls_le`), and for `1 ≤ k`
`Pr[verdict] ≤ Pr[k tables found] + κ·∑ᵢ Pr[0 < aᵢ(J) < k]`
(`Rewinding.samplingGame_success_le`), hence the affine form
`Pr[verdict] ≤ P·κ + (1 − κ)·Pr[k tables found]` (`Rewinding.samplingGame_success`). At `k = 0`
the game still returns its first table, and the success bounds fail. If the index depends only on
at most `Q` entries of the table, then `P ≤ Q + 1` (`Rewinding.hitMass_le`): an index `i` other
than the table's own with `aᵢ > 0` lies among those entries (`Rewinding.mem_of_columnHits_pos`).

Charging the first table `Γ` of it, and every further entry evaluated `Γ` of it if its index is
the first table's and `γ` otherwise (`Rewinding.samplingGameCost`), the expected cost is at most
`k·E[Γ(J)] + (k − 1)·T·γ` for `1 ≤ k`, with `T = ∑ᵢ Pr[idx(J) ≠ i ∧ aᵢ(J) > 0]`
(`Rewinding.samplingGameCost_le`). If the index depends only on at most `Q` entries of the table,
then `T ≤ Q` (`Rewinding.missMass_le`) and the cost is at most `k·E[Γ(J)] + (k − 1)·Q·γ`
(`Rewinding.samplingGameCost_le_of_local`; AFK, Lemmas 5 and 6).

The game draws a whole table and enumerates the column through `Rewinding.challengePool`; it is the
object of the analysis, not an algorithm to run at cryptographic sizes. Its bounds count
evaluations of `M`.

## References

* T. Attema, S. Fehr, M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive Proofs*,
  TCC 2022, ePrint 2021/1377, Sections 3 and 5.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Rewinding

variable {R C : Type}

section

variable [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [SampleableType C]
  [SampleableType (R → C)]

/-- The number of entries in the column of `j` at `i` with verdict `true` and index `i`. -/
@[expose] def columnHits (M : (R → C) → Bool × R) (j : R → C) (i : R) : ℕ :=
  (Finset.univ.filter fun c => M (Function.update j i c) = (true, i)).card

/-- The sum over indices `i` of the probability that a uniform table has an entry with verdict
`true` and index `i` in its column at `i`. -/
@[expose] noncomputable def hitMass (M : (R → C) → Bool × R) : ℝ≥0∞ :=
  ∑ i, Pr{let j ← $ᵗ (R → C)}[0 < columnHits M j i]

/-- Evaluate the entry of the column of `j` at `i` with value `c`, charging one evaluation, and
keep `c` if that entry has verdict `true` and index `i`. -/
@[expose] def columnEntry (M : (R → C) → Bool × R) (j : R → C) (i : R) (c : C) :
    StateT ℕ ProbComp (Option C) := do
  modify (· + 1)
  pure (if M (Function.update j i c) = (true, i) then some c else none)

/-- The abstract sampling game. It returns the tables found with verdict `true` and the first
table's index (the first table, then the tables updated at that index with the entries found),
and the number of entries evaluated. -/
@[expose] def samplingGame (M : (R → C) → Bool × R) (k : ℕ) :
    ProbComp (List (R → C) × ℕ) := do
  let j ← $ᵗ (R → C)
  match M j with
  | (true, i) => do
      let z ← (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
        (columnEntry M j i) (k - 1) ((challengePool C).erase (j i))).run 1
      pure (j :: z.1.map (Function.update j i), z.2)
  | (false, _) => pure ([], 1)

end

/-! ### Proofs of the game's bounds -/

/-- An event of a uniform table is the integral of its indicator. -/
private theorem prEvent_eq_lintegral [SampleableType (R → C)]
    [MeasurableSpace (R → C)] [DiscreteMeasurableSpace (R → C)] (E : (R → C) → Prop)
    [DecidablePred E] :
    Pr{let j ← $ᵗ (R → C)}[E j] = ∫⁻ j, (if E j then 1 else 0) ∂𝒟[$ᵗ (R → C)] := by
  have h := prEvent_bind_eq_lintegral_of_discrete ($ᵗ (R → C)) pure E
  simpa [prEvent_pure] using h

section

variable [DecidableEq R]

/-- Whether the entry `c` of the column of `j` at `i` has verdict `true` and index `i`. -/
private def colHit (M : (R → C) → Bool × R) (j : R → C) (i : R) (c : C) : Bool :=
  decide (M (Function.update j i c) = (true, i))

private theorem columnEntry_run (M : (R → C) → Bool × R) (j : R → C) (i : R) (c : C)
    (n : ℕ) :
    (columnEntry M j i c).run n = pure (if colHit M j i c then some (id c) else none, n + 1) := by
  simp [columnEntry, colHit]

/-- On a table with verdict `true`, exactly the column at its index contributes. -/
private theorem sum_ite_eq_true [Fintype R] (M : (R → C) → Bool × R) (j : R → C) (g : R → ℝ≥0∞) :
    (∑ i, if M j = (true, i) then g i else 0) = if (M j).1 then g (M j).2 else 0 := by
  rcases hM : M j with ⟨_ | _, i'⟩
  · simp
  · simp [Prod.mk.injEq]

section

variable [Fintype C]

private theorem columnHits_update (M : (R → C) → Bool × R) (j : R → C) (i : R) (u : C) :
    columnHits M (Function.update j i u) i = columnHits M j i := by
  simp [columnHits, Function.update_idem]

private theorem columnHits_le_card (M : (R → C) → Bool × R) (j : R → C) (i : R) :
    columnHits M j i ≤ Fintype.card C :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- If the index of every table depends only on the entries in `S j`, an index `i` other than the
index of `j` whose column has an entry with verdict `true` and index `i` lies in `S j`. -/
theorem mem_of_columnHits_pos (M : (R → C) → Bool × R) (S : (R → C) → Finset R)
    (hidx : ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → (M j').2 = (M j).2) {j : R → C} {i : R}
    (hpos : 0 < columnHits M j i) (hne : (M j).2 ≠ i) : i ∈ S j := by
  classical
  have hi' : ∃ c, M (Function.update j i c) = (true, i) := by
    simpa [columnHits, Finset.card_pos, Finset.filter_nonempty_iff] using hpos
  obtain ⟨c, hc⟩ := hi'
  by_contra hiS
  have h := hidx j (Function.update j i c) fun r hr =>
    Function.update_of_ne (fun h => hiS (by rwa [h] at hr)) _ _
  rw [hc] at h
  exact hne h.symm

section

variable [DecidableEq C] [SampleableType C]

private theorem columnHits_eq_countP (M : (R → C) → Bool × R) (j : R → C) (i : R) :
    columnHits M j i = (challengePool C).countP (colHit M j i) := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((nodup_challengePool C).filter _), columnHits]
  congr 1
  ext c
  simp [colHit, mem_challengePool]

/-- On a table with verdict `true`, the pool left after the first entry has `N - 1` entries,
`aᵢ - 1` of which are hits. -/
private theorem erase_facts (M : (R → C) → Bool × R) (j : R → C) (hM : (M j).1 = true) :
    ((challengePool C).erase (j (M j).2)).length = Fintype.card C - 1 ∧
      ((challengePool C).erase (j (M j).2)).countP (colHit M j (M j).2) =
        columnHits M j (M j).2 - 1 ∧ 1 ≤ columnHits M j (M j).2 := by
  have hhit : colHit M j (M j).2 (j (M j).2) = true := by
    simp only [colHit, Function.update_eq_self, decide_eq_true_eq]
    exact Prod.ext hM rfl
  have hpos : 0 < (challengePool C).countP (colHit M j (M j).2) :=
    List.countP_pos_iff.mpr ⟨_, mem_challengePool _, hhit⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_erase_of_mem (mem_challengePool _), length_challengePool]
  · rw [List.countP_erase, columnHits_eq_countP]
    simp [mem_challengePool, hhit]
  · rw [columnHits_eq_countP]
    exact hpos

end

end

end

section

variable [DecidableEq R] [SampleableType C] [SampleableType (R → C)]

/-- Resampling one coordinate of a uniform table preserves its law. -/
private theorem uniformSample_update [Finite R] (i : R) :
    (do let u ← $ᵗ C; let j ← $ᵗ (R → C); pure (Function.update j i u)) =ᵈ ($ᵗ (R → C)) := by
  let : MeasurableSpace C := ⊤
  refine EvalDistEq.of_evalDist_eq (α := R → C) ?_
  simpa using evalDist_bind_bind_update_map_dependent (m := ProbComp) i ($ᵗ C) ($ᵗ (R → C))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample id

/-- Resampling one coordinate of a uniform table preserves every integral over the table. -/
private theorem lintegral_update [Finite R] [MeasurableSpace (R → C)]
    [DiscreteMeasurableSpace (R → C)]
    [MeasurableSpace C] [DiscreteMeasurableSpace C] (i : R) (ψ : (R → C) → ℝ≥0∞) :
    ∫⁻ j, ψ j ∂𝒟[$ᵗ (R → C)] =
      ∫⁻ j, ∫⁻ u, ψ (Function.update j i u) ∂𝒟[$ᵗ C] ∂𝒟[$ᵗ (R → C)] := by
  have hB := (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ C) ($ᵗ (R → C))
    (fun u j => (pure (Function.update j i u) : ProbComp (R → C)))).symm.trans
      (uniformSample_update i)
  conv_lhs => rw [← hB.evalDist_eq]
  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
  refine lintegral_congr fun j => ?_
  rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
  simp

section

variable [DecidableEq C]

omit [SampleableType C] [SampleableType (R → C)] [DecidableEq C] in
private theorem filterMap_colHit (M : (R → C) → Bool × R) (j : R → C) (i : R) (d : List C) :
    d.filterMap (fun c => if colHit M j i c then some c else none) = d.filter (colHit M j i) := by
  induction d with
  | nil => rfl
  | cons c d ih => cases h : colHit M j i c <;> simp [h, ih]

/-- The game after the uniform table, as sampling without replacement in the table's column. -/
private theorem samplingGame_eq (M : (R → C) → Bool × R) (k : ℕ) :
    samplingGame M k = $ᵗ (R → C) >>= fun j =>
      if (M j).1 then
        (fun d => (j :: (d.filter (colHit M j (M j).2)).map (Function.update j (M j).2),
            1 + d.length)) <$>
          ProbComp.drawUntil (colHit M j (M j).2) (k - 1)
            ((challengePool C).erase (j (M j).2))
      else pure ([], 1) := by
  unfold samplingGame
  refine bind_congr fun j => ?_
  rcases hM : M j with ⟨_ | _, i⟩
  · simp
  · simp only [ite_true]
    have hpred : (fun c => (if colHit M j i c then some c else none).isSome) = colHit M j i := by
      funext c
      cases colHit M j i c <;> rfl
    rw [collectChildren_run_eq_drawUntil (fun n => StateT.lift (ProbComp.uniformFin n))
      (fun _ _ => rfl) (columnEntry M j i) (fun c => if colHit M j i c then some c else none)
      (fun _ => 1) (fun c n => by rw [columnEntry_run]; rfl) _ _ _ rfl, hpred]
    simp [filterMap_colHit, Nat.add_comm]

/-- The game after the uniform table: the column search is sampling without replacement. -/
theorem samplingGame_eq_drawUntil (M : (R → C) → Bool × R) (k : ℕ) :
    samplingGame M k = $ᵗ (R → C) >>= fun j =>
      if (M j).1 then
        (fun d => (j :: (d.filter fun c => decide (M (Function.update j (M j).2 c) =
              (true, (M j).2))).map (Function.update j (M j).2), 1 + d.length)) <$>
          ProbComp.drawUntil (fun c => decide (M (Function.update j (M j).2 c) = (true, (M j).2)))
            (k - 1) ((challengePool C).erase (j (M j).2))
      else pure ([], 1) :=
  samplingGame_eq M k

/-- Every play of the game returns pairwise distinct tables that each have verdict `true` and
one common index `i`, and agree with each other off `i`: the first table and entries of its
column at `i`. It returns at most `max k 1` tables. -/
theorem samplingGame_sound (M : (R → C) → Bool × R) (k : ℕ) (z : List (R → C) × ℕ)
    (hz : z ∈ support (samplingGame M k)) :
    z.1.Nodup ∧ z.1.length ≤ max k 1 ∧
      ∀ t ∈ z.1, ∀ t' ∈ z.1, M t = (true, (M t').2) ∧ ∀ r, r ≠ (M t').2 → t r = t' r := by
  rw [samplingGame_eq, mem_support_bind_iff] at hz
  obtain ⟨j, -, hz⟩ := hz
  split at hz
  next hM =>
    rw [support_map] at hz
    obtain ⟨d, hd, rfl⟩ := hz
    have hpool := (nodup_challengePool C).erase (j (M j).2)
    have hdn := ProbComp.nodup_of_mem_support_drawUntil _ _ _ _ rfl hpool d hd
    have hdm := ProbComp.mem_of_mem_support_drawUntil _ _ _ _ rfl d hd
    have hcnt := ProbComp.countP_of_mem_support_drawUntil _ _ _ _ rfl d hd
    have hne : ∀ c ∈ d, c ≠ j (M j).2 := fun c hc => ((nodup_challengePool C).mem_erase_iff.mp
      (hdm c hc)).1
    have hj : M j = (true, (M j).2) := Prod.ext hM rfl
    -- every returned table: the first table, or an entry of its column at `(M j).2` with a hit
    have hmem : ∀ t ∈ j :: (d.filter (colHit M j (M j).2)).map (Function.update j (M j).2),
        M t = (true, (M j).2) ∧ ∀ r, r ≠ (M j).2 → t r = j r := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨hj, fun _ _ => rfl⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
        rw [List.mem_filter] at hc
        refine ⟨by simpa [colHit] using hc.2, fun r hr => Function.update_of_ne hr _ _⟩
    refine ⟨?_, ?_, fun t ht t' ht' => ?_⟩
    · refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
      · obtain ⟨c, hc, he⟩ := List.mem_map.mp h
        exact hne c (List.mem_of_mem_filter hc) (by simpa using congrFun he (M j).2)
      · refine (hdn.filter _).map_on fun c _ c' _ h => ?_
        simpa using congrFun h (M j).2
    · have hlen : (d.filter (colHit M j (M j).2)).length ≤ k - 1 := by
        rw [← List.countP_eq_length_filter, hcnt]
        exact min_le_left _ _
      simp only [List.length_cons, List.length_map]
      omega
    · obtain ⟨hMt, ht⟩ := hmem t ht
      obtain ⟨hMt', ht'⟩ := hmem t' ht'
      refine ⟨by rw [hMt, hMt'], fun r hr => ?_⟩
      have hr' : r ≠ (M j).2 := by simpa [hMt'] using hr
      rw [ht r hr', ht' r hr']
  next =>
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp

end

section

variable [Fintype R] [Fintype C]

omit [Fintype R] in
/-- Resampling column `i`: the mass of tables with verdict `true` and index `i`, weighted by a
function of `aᵢ`, is the average of `aᵢ / N` times that function. -/
private theorem lintegral_hit [Finite R] [MeasurableSpace (R → C)]
    [DiscreteMeasurableSpace (R → C)]
    (M : (R → C) → Bool × R) (i : R) (g : ℕ → ℝ≥0∞) :
    ∫⁻ j, (if M j = (true, i) then g (columnHits M j i) else 0) ∂𝒟[$ᵗ (R → C)] =
      ∫⁻ j, (columnHits M j i : ℝ≥0∞) / Fintype.card C * g (columnHits M j i)
        ∂𝒟[$ᵗ (R → C)] := by
  let : MeasurableSpace C := ⊤
  rw [lintegral_update i]
  refine lintegral_congr fun j => ?_
  simp only [columnHits_update]
  have h := prEvent_bind_eq_lintegral_of_discrete ($ᵗ C) pure
    (fun u => M (Function.update j i u) = (true, i))
  simp only [bind_pure, prEvent_pure] at h
  rw [SampleableType.prEvent_uniformSample] at h
  calc ∫⁻ u, (if M (Function.update j i u) = (true, i) then g (columnHits M j i) else 0)
        ∂𝒟[$ᵗ C]
      = ∫⁻ u, g (columnHits M j i) *
          (if M (Function.update j i u) = (true, i) then 1 else 0) ∂𝒟[$ᵗ C] := by
        refine lintegral_congr fun u => ?_
        split <;> simp
    _ = _ := by
        rw [lintegral_const_mul _ Measurable.of_discrete, ← h, mul_comm]
        rfl

omit [SampleableType C] in
/-- If the index of every table depends only on at most `Q` of its entries, the hit mass is at
most `Q + 1`. -/
theorem hitMass_le (M : (R → C) → Bool × R) (Q : ℕ) (S : (R → C) → Finset R)
    (hS : ∀ j, (S j).card ≤ Q)
    (hidx : ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → (M j').2 = (M j).2) :
    hitMass M ≤ Q + 1 := by
  classical
  let : MeasurableSpace (R → C) := ⊤
  have hpt : ∀ j, (∑ i, if 0 < columnHits M j i then (1 : ℝ≥0∞) else 0) ≤ Q + 1 := by
    intro j
    have hsub : (Finset.univ.filter fun i => 0 < columnHits M j i) ⊆ insert (M j).2 (S j) := by
      intro i hi
      rw [Finset.mem_insert]
      by_cases hne : (M j).2 = i
      · exact Or.inl hne.symm
      · exact Or.inr (mem_of_columnHits_pos M S hidx (by simpa using hi) hne)
    calc (∑ i, if 0 < columnHits M j i then (1 : ℝ≥0∞) else 0)
        = ((Finset.univ.filter fun i => 0 < columnHits M j i).card : ℝ≥0∞) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, mul_one]
      _ ≤ ((insert (M j).2 (S j)).card : ℝ≥0∞) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ Q + 1 := by exact_mod_cast (Finset.card_insert_le _ _).trans (by simpa using hS j)
  calc hitMass M = ∫⁻ j, (∑ i, if 0 < columnHits M j i then (1 : ℝ≥0∞) else 0) ∂𝒟[$ᵗ (R → C)] := by
        rw [hitMass, lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
        exact Finset.sum_congr rfl fun i _ => prEvent_eq_lintegral _
    _ ≤ ∫⁻ _, (Q + 1 : ℝ≥0∞) ∂𝒟[$ᵗ (R → C)] := lintegral_mono hpt
    _ = Q + 1 := by rw [lintegral_const, measure_univ, mul_one]

section

variable [DecidableEq C]

/-- The expected number of entries the game evaluates: one for the first table, and for a table
with verdict `true` and index `i` the expected number of draws without replacement from the other
`N − 1` entries of its column, `aᵢ − 1` of them hits, until `k − 1` hits. -/
theorem samplingGame_expectedCalls_eq [MeasurableSpace (R → C)] [DiscreteMeasurableSpace (R → C)]
    (M : (R → C) → Bool × R) (k : ℕ) :
    expectedCalls (samplingGame M k) = 1 + ∑ i, ∫⁻ j, (if M j = (true, i) then
      NegHypergeom.expectedDraws (Fintype.card C - 1) (columnHits M j i - 1) (k - 1) else 0)
        ∂𝒟[$ᵗ (R → C)] := by
  classical
  have hround : ∀ j, expectedCalls (if (M j).1 then
      (fun d => (j :: (d.filter (colHit M j (M j).2)).map (Function.update j (M j).2),
          1 + d.length)) <$>
        ProbComp.drawUntil (colHit M j (M j).2) (k - 1) ((challengePool C).erase (j (M j).2))
      else pure ([], 1)) =
      1 + ∑ i, if M j = (true, i) then NegHypergeom.expectedDraws (Fintype.card C - 1)
        (columnHits M j i - 1) (k - 1) else 0 := by
    intro j
    rw [sum_ite_eq_true]
    split
    next hM =>
      obtain ⟨hlen, hcnt, -⟩ := erase_facts M j hM
      rw [expectedCalls_drawUntil, hlen, hcnt, add_comm]
    next => simp
  rw [samplingGame_eq, expectedCalls_bind]
  simp_rw [hround]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]

/-- The expected number of entries the game evaluates is at most `1 + (k − 1)·P`, for
`P = hitMass M`. -/
theorem samplingGame_expectedCalls_le (M : (R → C) → Bool × R) (k : ℕ) :
    expectedCalls (samplingGame M k) ≤ 1 + ((k - 1 : ℕ) : ℝ≥0∞) * hitMass M := by
  classical
  let : MeasurableSpace (R → C) := ⊤
  have hN : (Fintype.card C : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  -- the per-column bound `aᵢ / N · h(aᵢ) ≤ (k - 1)·[aᵢ > 0]`
  have hcol : ∀ a : ℕ, a ≤ Fintype.card C → (a : ℝ≥0∞) / Fintype.card C *
      NegHypergeom.expectedDraws (Fintype.card C - 1) (a - 1) (k - 1) ≤
      ((k - 1 : ℕ) : ℝ≥0∞) * (if 0 < a then 1 else 0) := by
    intro a ha
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp
    · have hE := NegHypergeom.expectedDraws_resample_le (r := k - 1) ha0 ha
      have ha' : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha0.ne'
      calc (a : ℝ≥0∞) / Fintype.card C *
            NegHypergeom.expectedDraws (Fintype.card C - 1) (a - 1) (k - 1)
          ≤ (a : ℝ≥0∞) / Fintype.card C * (((k - 1 : ℕ) : ℝ≥0∞) * Fintype.card C / a) := by
            gcongr
        _ = ((k - 1 : ℕ) : ℝ≥0∞) * (((a : ℝ≥0∞) * (a : ℝ≥0∞)⁻¹) *
              ((Fintype.card C : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹)) := by
          simp only [div_eq_mul_inv]
          ring
        _ = ((k - 1 : ℕ) : ℝ≥0∞) * (if 0 < a then 1 else 0) := by
          rw [ENNReal.mul_inv_cancel ha' (by finiteness),
            ENNReal.mul_inv_cancel hN (by finiteness)]
          simp [ha0]
  rw [samplingGame_expectedCalls_eq]
  gcongr
  rw [hitMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [lintegral_hit M i (fun a => NegHypergeom.expectedDraws (Fintype.card C - 1) (a - 1) (k - 1)),
    prEvent_eq_lintegral, ← lintegral_const_mul _ Measurable.of_discrete]
  exact lintegral_mono fun j => hcol _ (columnHits_le_card M j i)

/-- The verdict, the success event and the hit mass as sums over columns, and the per-column
split of the verdict into columns with at least `k` hits and columns with fewer. -/
private theorem success_split (M : (R → C) → Bool × R) {k : ℕ} (hk : 1 ≤ k)
    [MeasurableSpace (R → C)] [DiscreteMeasurableSpace (R → C)] :
    Pr{let j ← $ᵗ (R → C)}[(M j).1 = true] =
        ∑ i, ∫⁻ j, (if M j = (true, i) then 1 else 0) ∂𝒟[$ᵗ (R → C)] ∧
      Pr{let z ← samplingGame M k}[z.1.length = k] =
        ∑ i, ∫⁻ j, (if M j = (true, i) then (if k ≤ columnHits M j i then 1 else 0) else 0)
          ∂𝒟[$ᵗ (R → C)] ∧
      hitMass M = ∑ i, (∫⁻ j, (if 0 < columnHits M j i ∧ columnHits M j i < k then 1
          else 0) ∂𝒟[$ᵗ (R → C)] +
        ∫⁻ j, (if k ≤ columnHits M j i then 1 else 0) ∂𝒟[$ᵗ (R → C)]) ∧
      ∀ i, ∫⁻ j, (if M j = (true, i) then 1 else 0) ∂𝒟[$ᵗ (R → C)] ≤
        ∫⁻ j, (if M j = (true, i) then (if k ≤ columnHits M j i then 1 else 0) else 0)
            ∂𝒟[$ᵗ (R → C)] +
          ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C *
            ∫⁻ j, (if 0 < columnHits M j i ∧ columnHits M j i < k then 1 else 0)
              ∂𝒟[$ᵗ (R → C)] := by
  classical
  let μ := 𝒟[$ᵗ (R → C)]
  let κ : ℝ≥0∞ := ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · rw [prEvent_eq_lintegral, ← lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    refine lintegral_congr fun j => ?_
    rw [sum_ite_eq_true]
  · rw [samplingGame_eq, prEvent_bind_eq_lintegral_of_discrete,
      ← lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    refine lintegral_congr fun j => ?_
    rw [sum_ite_eq_true]
    split
    next hM =>
      obtain ⟨-, hcnt, hpos⟩ := erase_facts M j hM
      rw [prEvent_map]
      rw [prEvent_congr _ _ (fun d => (d.filter (colHit M j (M j).2)).length = k - 1)
        fun d => by simp only [List.length_cons, List.length_map]; omega,
        prEvent_drawUntil_enough, hcnt]
      congr 1
      exact propext (by omega)
    next =>
      rw [prEvent_pure, ite_eq_right_iff]
      exact fun h => absurd (show (0 : ℕ) = k from h) (by omega)
  · rw [hitMass]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [prEvent_eq_lintegral, ← lintegral_add_left Measurable.of_discrete]
    refine lintegral_congr fun j => ?_
    by_cases h1 : k ≤ columnHits M j i
    · simp [h1, show 0 < columnHits M j i by omega, show ¬ columnHits M j i < k by omega]
    · simp [h1, show columnHits M j i < k by omega]
  · -- a hit column with fewer than `k` hits has mass at most `κ` times its probability
    have hsmall : ∫⁻ j, (if M j = (true, i) then
        (if columnHits M j i < k then 1 else 0) else 0) ∂μ ≤
          κ * ∫⁻ j, (if 0 < columnHits M j i ∧ columnHits M j i < k then 1 else 0) ∂μ := by
      rw [lintegral_hit M i (fun n => if n < k then 1 else 0),
        ← lintegral_const_mul _ Measurable.of_discrete]
      refine lintegral_mono fun j => ?_
      by_cases h0 : columnHits M j i = 0
      · simp [h0]
      by_cases hlt : columnHits M j i < k
      · simp only [hlt, ite_true, mul_one, Nat.pos_of_ne_zero h0, true_and]
        exact ENNReal.div_le_div_right
          (by exact_mod_cast (by omega : columnHits M j i ≤ k - 1)) _
      · simp [hlt]
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl hsmall)
    rw [← lintegral_add_left Measurable.of_discrete]
    refine lintegral_congr fun j => ?_
    split
    · by_cases hka : k ≤ columnHits M j i
      · simp [hka, show ¬ columnHits M j i < k by omega]
      · simp [hka, show columnHits M j i < k by omega]
    · simp

/-- For `1 ≤ k`, the game finds `k` tables exactly when the first table has verdict `true` and
its column at its index has at least `k` hits. -/
theorem prEvent_samplingGame_found (M : (R → C) → Bool × R) {k : ℕ} (hk : 1 ≤ k) :
    Pr{let z ← samplingGame M k}[z.1.length = k] =
      ∑ i, Pr{let j ← $ᵗ (R → C)}[M j = (true, i) ∧ k ≤ columnHits M j i] := by
  classical
  let : MeasurableSpace (R → C) := ⊤
  rw [(success_split M hk).2.1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prEvent_eq_lintegral]
  refine lintegral_congr fun j => ?_
  by_cases h1 : M j = (true, i) <;> by_cases h2 : k ≤ columnHits M j i <;> simp [h1, h2]

/-- The game's success probability, against the mass of columns with fewer than `k` hits:
`Pr[verdict] ≤ Pr[k tables found] + (k − 1)/N · ∑ᵢ Pr[0 < aᵢ < k]`. -/
theorem samplingGame_success_le (M : (R → C) → Bool × R) {k : ℕ} (hk : 1 ≤ k) :
    Pr{let j ← $ᵗ (R → C)}[(M j).1 = true] ≤
      Pr{let z ← samplingGame M k}[z.1.length = k] +
        ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C *
          ∑ i, Pr{let j ← $ᵗ (R → C)}[0 < columnHits M j i ∧ columnHits M j i < k] := by
  classical
  let : MeasurableSpace (R → C) := ⊤
  have h := success_split M hk
  rw [h.1, h.2.1]
  refine (Finset.sum_le_sum fun i _ => h.2.2.2 i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prEvent_eq_lintegral]

/-- The game's success probability, in affine form: with `P = hitMass M` and `κ = (k − 1)/N`,
`Pr[verdict] ≤ P·κ + (1 − κ)·Pr[k tables found]`. -/
theorem samplingGame_success (M : (R → C) → Bool × R) {k : ℕ} (hk : 1 ≤ k) :
    Pr{let j ← $ᵗ (R → C)}[(M j).1 = true] ≤
      hitMass M * (((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C) +
        (1 - ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C) *
          Pr{let z ← samplingGame M k}[z.1.length = k] := by
  classical
  let : MeasurableSpace (R → C) := ⊤
  let μ := 𝒟[$ᵗ (R → C)]
  let κ : ℝ≥0∞ := ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C
  obtain ⟨hV, hX, hP, hsplit⟩ := success_split M hk
  let A : R → ℝ≥0∞ := fun i =>
    ∫⁻ j, (if M j = (true, i) then (if k ≤ columnHits M j i then 1 else 0) else 0) ∂μ
  let B : R → ℝ≥0∞ := fun i =>
    ∫⁻ j, (if 0 < columnHits M j i ∧ columnHits M j i < k then 1 else 0) ∂μ
  let D : R → ℝ≥0∞ := fun i => ∫⁻ j, (if k ≤ columnHits M j i then 1 else 0) ∂μ
  have hAD : ∀ i, A i ≤ D i := fun i =>
    lintegral_mono fun j => by split <;> simp
  rw [hV, hX, hP]
  change ∑ i, _ ≤ (∑ i, (B i + D i)) * κ + (1 - κ) * ∑ i, A i
  calc ∑ i, ∫⁻ j, (if M j = (true, i) then 1 else 0) ∂μ
      ≤ ∑ i, (A i + κ * B i) := Finset.sum_le_sum fun i _ => hsplit i
    _ = ∑ i, A i + κ * ∑ i, B i := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (κ * ∑ i, D i + (1 - κ) * ∑ i, A i) + κ * ∑ i, B i := by
        gcongr
        calc ∑ i, A i ≤ (κ + (1 - κ)) * ∑ i, A i := le_mul_of_one_le_left' le_add_tsub
          _ = κ * ∑ i, A i + (1 - κ) * ∑ i, A i := add_mul _ _ _
          _ ≤ κ * ∑ i, D i + (1 - κ) * ∑ i, A i := by
              gcongr with i
              exact hAD i
    _ = (∑ i, (B i + D i)) * κ + (1 - κ) * ∑ i, A i := by
        rw [Finset.sum_add_distrib]
        ring

omit [Fintype R] in
/-- The game's success probability when the index depends on at most `Q` entries: with
`κ = (k − 1)/N`, `Pr[verdict] ≤ (Q + 1)·κ + (1 − κ)·Pr[k tables found]`. -/
theorem samplingGame_success_of_local [Finite R] (M : (R → C) → Bool × R) {k : ℕ} (hk : 1 ≤ k)
    (Q : ℕ)
    (S : (R → C) → Finset R) (hS : ∀ j, (S j).card ≤ Q)
    (hidx : ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → (M j').2 = (M j).2) :
    Pr{let j ← $ᵗ (R → C)}[(M j).1 = true] ≤
      (Q + 1) * (((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C) +
        (1 - ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C) *
          Pr{let z ← samplingGame M k}[z.1.length = k] := by
  let : Fintype R := Fintype.ofFinite R
  refine (samplingGame_success M hk).trans ?_
  gcongr
  exact hitMass_le M Q S hS hidx

end

end

/-- The expected number of entries the game evaluates is at most `1 + (k − 1)·(Q + 1)` when the
index depends on at most `Q` entries. -/
theorem samplingGame_expectedCalls_le_of_local [Finite R] [DecidableEq C] (M : (R → C) → Bool × R)
    (k Q : ℕ)
    (S : (R → C) → Finset R) (hS : ∀ j, (S j).card ≤ Q)
    (hidx : ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → (M j').2 = (M j).2) :
    expectedCalls (samplingGame M k) ≤ 1 + ((k - 1 : ℕ) : ℝ≥0∞) * (Q + 1) := by
  let : Fintype R := Fintype.ofFinite R
  let : Fintype C := Fintype.ofFinite C
  refine (samplingGame_expectedCalls_le M k).trans ?_
  gcongr
  exact hitMass_le M Q S hS hidx

end

/-! ### The weighted cost of the game

Charge the first table `Γ` of it, and every further entry evaluated `Γ` of it if its index is the
first table's index and a constant `γ` otherwise (`Rewinding.samplingGameCost`; with unit costs it
is the game's number of evaluations, `Rewinding.samplingGameCost_one`). With
`T = ∑ᵢ Pr[idx(J) ≠ i ∧ aᵢ(J) > 0]` (`Rewinding.missMass`), the expected cost is at most
`k·E[Γ(J)] + (k − 1)·T·γ` for `1 ≤ k` (`Rewinding.samplingGameCost_le`), and `T ≤ Q` if the
index depends only on at most `Q` entries of the table (`Rewinding.missMass_le`), which gives
`Rewinding.samplingGameCost_le_of_local`. -/

section

variable [DecidableEq R]

/-- The cost of the entry with value `c` in the column of `j` at `i`: `Γ` of the entry if its
index is `i`, and `γ` otherwise. -/
@[expose] def entryCost (M : (R → C) → Bool × R) (Γ : (R → C) → ℝ≥0∞) (γ : ℝ≥0∞) (j : R → C)
    (i : R) (c : C) : ℝ≥0∞ :=
  if (M (Function.update j i c)).2 = i then Γ (Function.update j i c) else γ

end

section

variable [Fintype R] [DecidableEq R] [DecidableEq C] [SampleableType C] [SampleableType (R → C)]

/-- The total cost of one play of `samplingGame M k`: `Γ` of the first table, and `entryCost` of
every further entry evaluated in its column. -/
@[expose] noncomputable def samplingGameCost (M : (R → C) → Bool × R) (Γ : (R → C) → ℝ≥0∞)
    (γ : ℝ≥0∞) (k : ℕ) : ProbComp ℝ≥0∞ := do
  let j ← $ᵗ (R → C)
  if (M j).1 then
    (fun d => Γ j + (d.map (entryCost M Γ γ j (M j).2)).sum) <$>
      ProbComp.drawUntil (fun c => decide (M (Function.update j (M j).2 c) = (true, (M j).2)))
        (k - 1) ((challengePool C).erase (j (M j).2))
  else pure (Γ j)

omit [Fintype R] in
/-- With unit costs, the cost of a play is the number of entries the game evaluates. -/
theorem samplingGameCost_one (M : (R → C) → Bool × R) (k : ℕ) :
    samplingGameCost M (fun _ => 1) 1 k = (fun z => (z.2 : ℝ≥0∞)) <$> samplingGame M k := by
  rw [samplingGame_eq_drawUntil, map_bind, samplingGameCost]
  refine bind_congr fun j => ?_
  by_cases hM : (M j).1 = true
  · have h1 : entryCost M (fun _ => 1) 1 j (M j).2 = fun _ => 1 := by
      funext c
      simp only [entryCost, ite_self]
    simp only [hM, ↓reduceIte, Functor.map_map, h1]
    congr 1
    funext d
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_one]
  · simp [hM]

end

section

variable [Fintype R] [DecidableEq R] [Fintype C] [SampleableType C] [SampleableType (R → C)]

/-- The sum over indices `i` of the probability that a uniform table has an index other than `i`
and an entry with verdict `true` and index `i` in its column at `i`. -/
@[expose] noncomputable def missMass (M : (R → C) → Bool × R) : ℝ≥0∞ :=
  ∑ i, Pr{let j ← $ᵗ (R → C)}[(M j).2 ≠ i ∧ 0 < columnHits M j i]

omit [SampleableType C] in
/-- If the index of every table depends only on at most `Q` of its entries, the mass `T` is at
most `Q`. -/
theorem missMass_le (M : (R → C) → Bool × R) (Q : ℕ) (S : (R → C) → Finset R)
    (hS : ∀ j, (S j).card ≤ Q)
    (hidx : ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → (M j').2 = (M j).2) :
    missMass M ≤ Q := by
  classical
  let : MeasurableSpace (R → C) := ⊤
  have hpt : ∀ j,
      (∑ i, if (M j).2 ≠ i ∧ 0 < columnHits M j i then (1 : ℝ≥0∞) else 0) ≤ Q := by
    intro j
    have hsub : (Finset.univ.filter fun i => (M j).2 ≠ i ∧ 0 < columnHits M j i) ⊆ S j := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact mem_of_columnHits_pos M S hidx hi.2 hi.1
    calc (∑ i, if (M j).2 ≠ i ∧ 0 < columnHits M j i then (1 : ℝ≥0∞) else 0)
        = ((Finset.univ.filter fun i => (M j).2 ≠ i ∧ 0 < columnHits M j i).card : ℝ≥0∞) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, mul_one]
      _ ≤ ((S j).card : ℝ≥0∞) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ Q := by exact_mod_cast hS j
  calc missMass M = ∫⁻ j, (∑ i, if (M j).2 ≠ i ∧ 0 < columnHits M j i then (1 : ℝ≥0∞) else 0)
        ∂𝒟[$ᵗ (R → C)] := by
        rw [missMass, lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
        exact Finset.sum_congr rfl fun i _ => prEvent_eq_lintegral _
    _ ≤ ∫⁻ _, (Q : ℝ≥0∞) ∂𝒟[$ᵗ (R → C)] := lintegral_mono hpt
    _ = Q := by rw [lintegral_const, measure_univ, mul_one]

/-- The expected cost of the game is at most `k·E[Γ] + (k − 1)·missMass M·γ`, for `E[Γ]` the
expected cost of a uniform table. -/
theorem samplingGameCost_le [DecidableEq C] (M : (R → C) → Bool × R) (Γ : (R → C) → ℝ≥0∞)
    (γ : ℝ≥0∞) {k : ℕ} (hk : 1 ≤ k) :
    (∫⁻ x, x ∂𝒟[samplingGameCost M Γ γ k]) ≤
      k * (∫⁻ x, x ∂𝒟[Γ <$> ($ᵗ (R → C))]) + ((k - 1 : ℕ) : ℝ≥0∞) * missMass M * γ := by
  classical
  let : MeasurableSpace (R → C) := ⊤
  let : MeasurableSpace C := ⊤
  let : MeasurableSpace (List C) := ⊤
  let μ := 𝒟[$ᵗ (R → C)]
  -- the expected cost of the column search from a table with verdict `true` and index `i`
  let F : R → (R → C) → ℝ≥0∞ := fun i j =>
    ∫⁻ d, (d.map (entryCost M Γ γ j i)).sum
      ∂𝒟[ProbComp.drawUntil (colHit M j i) (k - 1) ((challengePool C).erase (j i))]
  have hL : (∫⁻ x, x ∂𝒟[samplingGameCost M Γ γ k]) =
      (∫⁻ j, Γ j ∂μ) + ∑ i, ∫⁻ j, (if M j = (true, i) then F i j else 0) ∂μ := by
    rw [samplingGameCost, lintegral_evalDist_bind_of_discrete _ _ measurable_id',
      ← lintegral_finsetSum _ fun _ _ => Measurable.of_discrete,
      ← lintegral_add_left Measurable.of_discrete]
    refine lintegral_congr fun j => ?_
    rw [sum_ite_eq_true]
    by_cases hM : (M j).1 = true
    · simp only [hM, ↓reduceIte]
      rw [lintegral_evalDist_map _ Measurable.of_discrete measurable_id',
        lintegral_add_left measurable_const, lintegral_const,
        (ProbComp.isProbabilityMeasure_evalDist_drawUntil _ _ _ _ rfl).measure_univ, mul_one]
      rfl
    · simp [hM]
  -- one column: the column bound of sampling without replacement
  have hcol : ∀ i, ∫⁻ j, (if M j = (true, i) then F i j else 0) ∂μ ≤
      ((k - 1 : ℕ) : ℝ≥0∞) * (∫⁻ j, (if (M j).2 = i then Γ j else 0) ∂μ +
        γ * ∫⁻ j, (if (M j).2 ≠ i ∧ 0 < columnHits M j i then 1 else 0) ∂μ) := by
    intro i
    rw [lintegral_update i, lintegral_update i (fun j => if (M j).2 = i then Γ j else 0),
      lintegral_update i
        (fun j => if (M j).2 ≠ i ∧ 0 < columnHits M j i then (1 : ℝ≥0∞) else 0),
      ← lintegral_const_mul _ Measurable.of_discrete, ← lintegral_add_left Measurable.of_discrete,
      ← lintegral_const_mul _ Measurable.of_discrete]
    refine lintegral_mono fun j => ?_
    simp only [columnHits_update]
    have hF : ∀ u, F i (Function.update j i u) = ∫⁻ d, (d.map (entryCost M Γ γ j i)).sum
        ∂𝒟[ProbComp.drawUntil (colHit M j i) (k - 1) ((Finset.univ.erase u).toList)] := by
      intro u
      have he : entryCost M Γ γ (Function.update j i u) i = entryCost M Γ γ j i := by
        funext c
        simp [entryCost, Function.update_idem]
      have hh : colHit M (Function.update j i u) i = colHit M j i := by
        funext c
        simp [colHit, Function.update_idem]
      simp only [F, he, hh, Function.update_self]
      rw [ProbComp.evalDist_drawUntil_congr _ (Fintype.card C - 1) _ _ _
        (by rw [List.length_erase_of_mem (mem_challengePool u), length_challengePool])
        (ProbComp.length_toList_erase u) ((nodup_challengePool C).erase u)
        (Finset.nodup_toList _)
        (fun y => by simp [(nodup_challengePool C).mem_erase_iff, mem_challengePool])]
    rw [SampleableType.lintegral_uniformSample, SampleableType.lintegral_uniformSample,
      SampleableType.lintegral_uniformSample]
    by_cases h0 : columnHits M j i = 0
    · have hno : ∀ u, M (Function.update j i u) ≠ (true, i) := by
        intro u hu
        rw [columnHits, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        exact h0 (Finset.mem_univ u) hu
      simp [hno]
    · have hsum : (∑ u, if M (Function.update j i u) = (true, i) then
            F i (Function.update j i u) else 0) ≤
          ((k - 1 : ℕ) : ℝ≥0∞) * ∑ u, entryCost M Γ γ j i u := by
        refine le_of_eq_of_le ?_
          (ProbComp.sum_lintegral_sum_map_erase_le (colHit M j i) (k - 1) (entryCost M Γ γ j i))
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [colHit, decide_eq_true_eq, hF]
      have hsplit : ∑ u, entryCost M Γ γ j i u =
          (∑ u, if (M (Function.update j i u)).2 = i then Γ (Function.update j i u) else 0) +
            γ * ∑ u, (if (M (Function.update j i u)).2 ≠ i ∧ 0 < columnHits M j i then
              (1 : ℝ≥0∞) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h : (M (Function.update j i u)).2 = i <;>
          simp [entryCost, h, Nat.pos_of_ne_zero h0]
      calc (∑ u, if M (Function.update j i u) = (true, i) then
            F i (Function.update j i u) else 0) / Fintype.card C
          ≤ ((k - 1 : ℕ) : ℝ≥0∞) * (∑ u, entryCost M Γ γ j i u) / Fintype.card C :=
            ENNReal.div_le_div_right hsum _
        _ = _ := by
            rw [hsplit]
            simp only [div_eq_mul_inv]
            ring
  have hX : ∑ i, ∫⁻ j, (if (M j).2 = i then Γ j else 0) ∂μ = ∫⁻ j, Γ j ∂μ := by
    rw [← lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    refine lintegral_congr fun j => ?_
    rw [Finset.sum_ite_eq]
    simp
  have hB : missMass M =
      ∑ i, ∫⁻ j, (if (M j).2 ≠ i ∧ 0 < columnHits M j i then 1 else 0) ∂μ := by
    rw [missMass]
    exact Finset.sum_congr rfl fun i _ => prEvent_eq_lintegral _
  have hk' : (1 : ℝ≥0∞) + ((k - 1 : ℕ) : ℝ≥0∞) = k := by
    exact_mod_cast (show 1 + (k - 1) = k by omega)
  rw [hL, lintegral_evalDist_map _ Measurable.of_discrete measurable_id', hB, ← hk']
  calc (∫⁻ j, Γ j ∂μ) + ∑ i, ∫⁻ j, (if M j = (true, i) then F i j else 0) ∂μ
      ≤ (∫⁻ j, Γ j ∂μ) + ∑ i, ((k - 1 : ℕ) : ℝ≥0∞) *
          (∫⁻ j, (if (M j).2 = i then Γ j else 0) ∂μ +
            γ * ∫⁻ j, (if (M j).2 ≠ i ∧ 0 < columnHits M j i then 1 else 0) ∂μ) := by
        gcongr with i
        exact hcol i
    _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hX]
        ring

omit [Fintype R] [Fintype C] in
/-- The expected cost of the game when the index depends on at most `Q` entries of the table:
`k·E[Γ(J)] + (k − 1)·Q·γ` for `1 ≤ k`. -/
theorem samplingGameCost_le_of_local [Finite R] [DecidableEq C] (M : (R → C) → Bool × R)
    (Γ : (R → C) → ℝ≥0∞) (γ : ℝ≥0∞) {k : ℕ} (hk : 1 ≤ k) (Q : ℕ) (S : (R → C) → Finset R)
    (hS : ∀ j, (S j).card ≤ Q)
    (hidx : ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → (M j').2 = (M j).2) :
    (∫⁻ x, x ∂𝒟[samplingGameCost M Γ γ k]) ≤
      k * (∫⁻ x, x ∂𝒟[Γ <$> ($ᵗ (R → C))]) + ((k - 1 : ℕ) : ℝ≥0∞) * Q * γ := by
  let : Fintype R := Fintype.ofFinite R
  let : Fintype C := Fintype.ofFinite C
  refine (samplingGameCost_le M Γ γ hk).trans ?_
  gcongr
  exact missMass_le M Q S hS hidx

end

end Rewinding
