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
until it has found `k` entries in that column with verdict `true` and index `i`, or the column is
exhausted (`Rewinding.samplingGame`). The column search is the threshold step's
`Rewinding.collectChildren`; it is sampling without replacement (`ProbComp.drawUntil`) in the
column (`Rewinding.samplingGame_eq_drawUntil`).

With `aᵢ(j)` the number of entries in the column of `j` at `i` with verdict `true` and index `i`
(`Rewinding.columnHits`) and `P = ∑ᵢ Pr[aᵢ(J) > 0]` (`Rewinding.hitMass`), the game evaluates at
most `1 + (k − 1)·P` entries in expectation (`Rewinding.samplingGame_expectedCalls_le`), and
`Pr[verdict] ≤ P·(k − 1)/N + (1 − (k − 1)/N)·Pr[k entries found]` for `N = |C|`
(`Rewinding.samplingGame_success`). If the index depends only on at most `Q` entries of the
table, then `P ≤ Q + 1` (`Rewinding.hitMass_le`).

## References

* T. Attema, S. Fehr, M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive Proofs*,
  TCC 2022, ePrint 2021/1377, Section 3.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Rewinding

variable {R C : Type}

section

variable [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [SampleableType C]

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

/-- The abstract sampling game. It returns the number of entries found with verdict `true` and
the first entry's index, the first entry included, and the number of entries evaluated. -/
@[expose] noncomputable def samplingGame (M : (R → C) → Bool × R) (k : ℕ) : ProbComp (ℕ × ℕ) := do
  let j ← $ᵗ (R → C)
  match M j with
  | (true, i) => do
      let z ← (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
        (columnEntry M j i) (k - 1) ((challengePool C).erase (j i))).run 1
      pure (z.1.length + 1, z.2)
  | (false, _) => pure (0, 1)

end

/-! ### Proofs of the game's bounds -/

/-- An event of a uniform table is the integral of its indicator. -/
private theorem prEvent_eq_lintegral [Fintype R] [SampleableType C]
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

variable [Fintype R] [DecidableEq R] [SampleableType C]

/-- Resampling one coordinate of a uniform table preserves its law. -/
private theorem uniformSample_update (i : R) :
    (do let u ← $ᵗ C; let j ← $ᵗ (R → C); pure (Function.update j i u)) =ᵈ ($ᵗ (R → C)) := by
  let : MeasurableSpace C := ⊤
  refine EvalDistEq.of_evalDist_eq (α := R → C) ?_
  simpa using evalDist_bind_bind_update_map_dependent (m := ProbComp) i ($ᵗ C) ($ᵗ (R → C))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample id

/-- Resampling one coordinate of a uniform table preserves every integral over the table. -/
private theorem lintegral_update [MeasurableSpace (R → C)] [DiscreteMeasurableSpace (R → C)]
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

/-- The game after the uniform table, as sampling without replacement in the table's column. -/
private theorem samplingGame_eq (M : (R → C) → Bool × R) (k : ℕ) :
    samplingGame M k = $ᵗ (R → C) >>= fun j =>
      if (M j).1 then
        (fun d => ((d.filter (colHit M j (M j).2)).length + 1, 1 + d.length)) <$>
          ProbComp.drawUntil (colHit M j (M j).2) (k - 1)
            ((challengePool C).erase (j (M j).2))
      else pure (0, 1) := by
  unfold samplingGame
  refine bind_congr fun j => ?_
  rcases hM : M j with ⟨_ | _, i⟩
  · simp
  · simp only [ite_true]
    rw [collectChildren_run_eq_drawUntil (colHit M j i) id (columnEntry M j i)
      (columnEntry_run M j i) _ _ _ rfl]
    simp [Nat.add_comm]

/-- The game after the uniform table: the column search is sampling without replacement. -/
theorem samplingGame_eq_drawUntil (M : (R → C) → Bool × R) (k : ℕ) :
    samplingGame M k = $ᵗ (R → C) >>= fun j =>
      if (M j).1 then
        (fun d => ((d.filter fun c => decide (M (Function.update j (M j).2 c) = (true, (M j).2))
            ).length + 1, 1 + d.length)) <$>
          ProbComp.drawUntil (fun c => decide (M (Function.update j (M j).2 c) = (true, (M j).2)))
            (k - 1) ((challengePool C).erase (j (M j).2))
      else pure (0, 1) :=
  samplingGame_eq M k

end

section

variable [Fintype C]

/-- Resampling column `i`: the mass of tables with verdict `true` and index `i`, weighted by a
function of `aᵢ`, is the average of `aᵢ / N` times that function. -/
private theorem lintegral_hit [MeasurableSpace (R → C)] [DiscreteMeasurableSpace (R → C)]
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
      have hi' : ∃ c, M (Function.update j i c) = (true, i) := by
        simpa [columnHits, Finset.card_pos, Finset.filter_nonempty_iff] using hi
      obtain ⟨c, hc⟩ := hi'
      rw [Finset.mem_insert]
      by_cases hiS : i ∈ S j
      · exact Or.inr hiS
      · left
        have h := hidx j (Function.update j i c) fun r hr =>
          Function.update_of_ne (fun h => hiS (by rwa [h] at hr)) _ _
        rw [hc] at h
        exact h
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

/-- The expected number of entries the game evaluates. -/
theorem samplingGame_expectedCalls_le (M : (R → C) → Bool × R) (k : ℕ) :
    expectedCalls (samplingGame M k) ≤ 1 + ((k - 1 : ℕ) : ℝ≥0∞) * hitMass M := by
  classical
  let : MeasurableSpace (R → C) := ⊤
  have hN : (Fintype.card C : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  -- the expected cost of the column search after a table
  have hround : ∀ j, expectedCalls (if (M j).1 then
      (fun d => ((d.filter (colHit M j (M j).2)).length + 1, 1 + d.length)) <$>
        ProbComp.drawUntil (colHit M j (M j).2) (k - 1) ((challengePool C).erase (j (M j).2))
      else pure (0, 1)) =
      1 + ∑ i, if M j = (true, i) then NegHypergeom.expectedDraws (Fintype.card C - 1)
        (columnHits M j i - 1) (k - 1) else 0 := by
    intro j
    rw [sum_ite_eq_true]
    split
    next hM =>
      obtain ⟨hlen, hcnt, -⟩ := erase_facts M j hM
      rw [expectedCalls_drawUntil, hlen, hcnt, add_comm]
    next => simp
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
  rw [samplingGame_eq, expectedCalls_bind]
  simp_rw [hround]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  gcongr
  rw [hitMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [lintegral_hit M i (fun a => NegHypergeom.expectedDraws (Fintype.card C - 1) (a - 1) (k - 1)),
    prEvent_eq_lintegral, ← lintegral_const_mul _ Measurable.of_discrete]
  exact lintegral_mono fun j => hcol _ (columnHits_le_card M j i)

/-- The game's success probability, in affine form. -/
theorem samplingGame_success (M : (R → C) → Bool × R) {k : ℕ} (hk : 1 ≤ k) :
    Pr{let j ← $ᵗ (R → C)}[(M j).1 = true] ≤
      hitMass M * (((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C) +
        (1 - ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C) *
          Pr{let z ← samplingGame M k}[z.1 = k] := by
  classical
  let : MeasurableSpace (R → C) := ⊤
  let μ := 𝒟[$ᵗ (R → C)]
  let κ : ℝ≥0∞ := ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C
  -- the success event is determined by the table
  have hX : Pr{let z ← samplingGame M k}[z.1 = k] =
      ∑ i, ∫⁻ j, (if M j = (true, i) then (if k ≤ columnHits M j i then 1 else 0) else 0) ∂μ := by
    rw [samplingGame_eq, prEvent_bind_eq_lintegral_of_discrete,
      ← lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    refine lintegral_congr fun j => ?_
    rw [sum_ite_eq_true]
    split
    next hM =>
      obtain ⟨-, hcnt, hpos⟩ := erase_facts M j hM
      rw [prEvent_map]
      rw [prEvent_congr _ _ (fun d => (d.filter (colHit M j (M j).2)).length = k - 1)
        fun d => by omega, prEvent_drawUntil_enough, hcnt]
      congr 1
      exact propext (by omega)
    next =>
      rw [prEvent_pure, ite_eq_right_iff]
      exact fun h => absurd (show (0 : ℕ) = k from h) (by omega)
  have hV : Pr{let j ← $ᵗ (R → C)}[(M j).1 = true] =
      ∑ i, ∫⁻ j, (if M j = (true, i) then 1 else 0) ∂μ := by
    rw [prEvent_eq_lintegral, ← lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
    refine lintegral_congr fun j => ?_
    rw [sum_ite_eq_true]
  have hP : hitMass M = ∑ i, (∫⁻ j, (if 0 < columnHits M j i ∧ columnHits M j i < k then 1
      else 0) ∂μ + ∫⁻ j, (if k ≤ columnHits M j i then 1 else 0) ∂μ) := by
    rw [hitMass]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [prEvent_eq_lintegral, ← lintegral_add_left Measurable.of_discrete]
    refine lintegral_congr fun j => ?_
    by_cases h1 : k ≤ columnHits M j i
    · simp [h1, show 0 < columnHits M j i by omega, show ¬ columnHits M j i < k by omega]
    · simp [h1, show columnHits M j i < k by omega]
  let A : R → ℝ≥0∞ := fun i =>
    ∫⁻ j, (if M j = (true, i) then (if k ≤ columnHits M j i then 1 else 0) else 0) ∂μ
  let B : R → ℝ≥0∞ := fun i =>
    ∫⁻ j, (if 0 < columnHits M j i ∧ columnHits M j i < k then 1 else 0) ∂μ
  let D : R → ℝ≥0∞ := fun i => ∫⁻ j, (if k ≤ columnHits M j i then 1 else 0) ∂μ
  -- a hit column with fewer than `k` hits has mass at most `κ` times its probability
  have hsmall : ∀ i, ∫⁻ j, (if M j = (true, i) then
      (if columnHits M j i < k then 1 else 0) else 0) ∂μ ≤ κ * B i := by
    intro i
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
  have hsplit : ∀ i, ∫⁻ j, (if M j = (true, i) then 1 else 0) ∂μ ≤ A i + κ * B i := by
    intro i
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl (hsmall i))
    rw [← lintegral_add_left Measurable.of_discrete]
    refine lintegral_congr fun j => ?_
    split
    · by_cases hka : k ≤ columnHits M j i
      · simp [hka, show ¬ columnHits M j i < k by omega]
      · simp [hka, show columnHits M j i < k by omega]
    · simp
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

/-- The game's success probability when the index depends on at most `Q` entries. -/
theorem samplingGame_success_of_local (M : (R → C) → Bool × R) {k : ℕ} (hk : 1 ≤ k) (Q : ℕ)
    (S : (R → C) → Finset R) (hS : ∀ j, (S j).card ≤ Q)
    (hidx : ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → (M j').2 = (M j).2) :
    Pr{let j ← $ᵗ (R → C)}[(M j).1 = true] ≤
      (Q + 1) * (((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C) +
        (1 - ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C) *
          Pr{let z ← samplingGame M k}[z.1 = k] := by
  refine (samplingGame_success M hk).trans ?_
  gcongr
  exact hitMass_le M Q S hS hidx

end

end

/-- The expected cost of the game when the index depends on at most `Q` entries. -/
theorem samplingGame_expectedCalls_le_of_local [DecidableEq C] (M : (R → C) → Bool × R) (k Q : ℕ)
    (S : (R → C) → Finset R) (hS : ∀ j, (S j).card ≤ Q)
    (hidx : ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → (M j').2 = (M j).2) :
    expectedCalls (samplingGame M k) ≤ 1 + ((k - 1 : ℕ) : ℝ≥0∞) * (Q + 1) := by
  let : Fintype C := Fintype.ofFinite C
  refine (samplingGame_expectedCalls_le M k).trans ?_
  gcongr
  exact hitMass_le M Q S hS hidx

end

end Rewinding
