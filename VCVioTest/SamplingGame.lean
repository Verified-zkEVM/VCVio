/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.Rewinding.SamplingGame
public import VCVio.OracleComp.Constructions.SampleableType.Measure
meta import VCVio.CryptoFoundations.Rewinding.SamplingGame

/-!
# Sampling-game regressions

Tables with one entry (`R = Unit`), so the game resamples that entry, and one fixture with two
entries, so the game resamples the entry at the table's index.

* Two values, only value zero has verdict `true` (`hitZero`), `k = 2`: the game never finds two
  tables and evaluates `3/2` entries in expectation, against the bound `1 + (k − 1)·P = 2`. A game
  that reported `k` tables on every positive verdict would find two with probability `1/2`, and one
  that kept the first entry's value in the pool would find the first table twice.
* Three values, verdict `true` off value zero (`nonzero`), `k = 2`: the verdict has probability
  `2/3`, the game finds two tables with probability `2/3`, and no column has between one and `k − 1`
  hits, so the bound of `samplingGame_success_le` holds with equality. The affine bound of
  `samplingGame_success` is `7/9`.
* Two values, verdict always `true` (`always`), `k = 3 > N`: the column is exhausted after two
  tables, so the game never finds three. At `k = 0` the affine bound reads `1 ≤ 0` and fails, so
  `1 ≤ k` is needed.
* Two entries with two values, verdict always `true` and index the entry at `0` (`firstEntry`),
  `k = 2`: at index `0` the other value moves the index to `1`, so the column has no second hit;
  at index `1` it does. The library states that the column entry checks the index
  (`samplingGame_eq_drawUntil`). What the build does not check is that the game evaluates on tables
  with more than one entry, drawn by the sampler of `Fin 2 → Fin 2` that an ordinary import gives
  (the game takes the table sampler as an instance so that it is computable for small tables). The
  fixtures above have one entry, and instance search draws their tables by another sampler.

Each fixture's outcome list, in the order of the game's coins, is checked by evaluation.
-/

public section

open OracleComp OracleSpec Rewinding
open scoped ENNReal

namespace VCVioTest.SamplingGame

/-! ## One hit in a column of two -/

/-- On one entry with two values, only value zero has verdict `true`. -/
@[expose] def hitZero (j : Unit → Fin 2) : Bool × Unit := (decide (j () = 0), ())

/-- Every column has exactly one hit. -/
theorem columnHits_hitZero (j : Unit → Fin 2) (i : Unit) : columnHits hitZero j i = 1 := by
  revert j i
  decide

/-- The game never finds two tables. -/
theorem hitZero_found : Pr{let z ← samplingGame hitZero 2}[z.1.length = 2] = 0 := by
  rw [prEvent_samplingGame_found hitZero (by norm_num)]
  simp [columnHits_hitZero]

/-- The game evaluates `3/2` entries in expectation: two after the table with verdict `true` (its
entry, then the other value, a miss), one otherwise. -/
theorem hitZero_expectedCalls : expectedCalls (samplingGame hitZero 2) = 3 / 2 := by
  let : MeasurableSpace (Unit → Fin 2) := ⊤
  have hP := prEvent_bind_eq_lintegral_of_discrete ($ᵗ (Unit → Fin 2)) pure
    (fun j => hitZero j = (true, ()))
  simp only [bind_pure, prEvent_pure] at hP
  have hE : NegHypergeom.expectedDraws (Fintype.card (Fin 2) - 1) (1 - 1) (2 - 1) = 1 := by
    simp [NegHypergeom.expectedDraws_succ]
  have hcard : (Finset.univ.filter fun j : Unit → Fin 2 => hitZero j = (true, ())).card = 1 := by
    decide
  rw [samplingGame_expectedCalls_eq]
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, columnHits_hitZero,
    hE]
  rw [← hP, SampleableType.prEvent_uniformSample, hcard]
  simp only [Fintype.card_pi, Fintype.card_unit, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ, pow_one, Nat.cast_one, Nat.cast_ofNat]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_div,
    ENNReal.toReal_div]
  norm_num

/-- The outcomes of the game, in the order of its coins: the entry of each table found and the
number of entries evaluated. -/
def hitZeroCheck : IO Unit := do
  let outcomes := (samplerOutcomes (samplingGame hitZero 2)).map fun z =>
    (z.1.map fun t => t (), z.2)
  unless outcomes = [([0], 2), ([], 1)] do
    throw <| IO.userError s!"sampling game: unexpected outcome list {outcomes}"

run_cmd liftM hitZeroCheck

/-! ## The sharper bound is attained -/

/-- On one entry with three values, every value but zero has verdict `true`. -/
@[expose] def nonzero (j : Unit → Fin 3) : Bool × Unit := (decide (j () ≠ 0), ())

/-- Every column has exactly two hits. -/
theorem columnHits_nonzero (j : Unit → Fin 3) (i : Unit) : columnHits nonzero j i = 2 := by
  revert j i
  decide

private theorem prEvent_nonzero :
    Pr{let j ← $ᵗ (Unit → Fin 3)}[nonzero j = (true, ())] = 2 / 3 := by
  have hcard : (Finset.univ.filter fun j : Unit → Fin 3 => nonzero j = (true, ())).card = 2 := by
    decide
  rw [SampleableType.prEvent_uniformSample, hcard]
  simp

/-- The verdict holds with probability `2/3`. -/
theorem nonzero_verdict : Pr{let j ← $ᵗ (Unit → Fin 3)}[(nonzero j).1 = true] = 2 / 3 := by
  have hcard : (Finset.univ.filter fun j : Unit → Fin 3 => (nonzero j).1 = true).card = 2 := by
    decide
  rw [SampleableType.prEvent_uniformSample, hcard]
  simp

/-- The game finds two tables with probability `2/3`. -/
theorem nonzero_found : Pr{let z ← samplingGame nonzero 2}[z.1.length = 2] = 2 / 3 := by
  rw [prEvent_samplingGame_found nonzero (by norm_num)]
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, columnHits_nonzero,
    le_refl, and_true]
  exact prEvent_nonzero

/-- No column has between one and `k − 1 = 1` hits. -/
theorem nonzero_fewer :
    ∑ i, Pr{let j ← $ᵗ (Unit → Fin 3)}[0 < columnHits nonzero j i ∧ columnHits nonzero j i < 2] =
      0 := by
  simp [columnHits_nonzero]

/-- The bound of `samplingGame_success_le` holds with equality: `2/3 = 2/3 + κ·0`. -/
theorem nonzero_success_le_eq :
    Pr{let j ← $ᵗ (Unit → Fin 3)}[(nonzero j).1 = true] =
      Pr{let z ← samplingGame nonzero 2}[z.1.length = 2] +
        ((2 - 1 : ℕ) : ℝ≥0∞) / Fintype.card (Fin 3) *
          ∑ i, Pr{let j ← $ᵗ (Unit → Fin 3)}[0 < columnHits nonzero j i ∧
            columnHits nonzero j i < 2] := by
  rw [nonzero_verdict, nonzero_found, nonzero_fewer, mul_zero, add_zero]

/-- Every column has a hit, so `P = 1`. -/
theorem hitMass_nonzero : hitMass nonzero = 1 := by
  simp only [hitMass, columnHits_nonzero, Nat.ofNat_pos, Finset.univ_unique, Finset.sum_singleton]
  rw [SampleableType.prEvent_uniformSample]
  simp [ENNReal.div_self]

/-- The affine bound of `samplingGame_success` is `1·(1/3) + (2/3)·(2/3) = 7/9`, above `2/3`. -/
theorem nonzero_affine :
    hitMass nonzero * (((2 - 1 : ℕ) : ℝ≥0∞) / Fintype.card (Fin 3)) +
        (1 - ((2 - 1 : ℕ) : ℝ≥0∞) / Fintype.card (Fin 3)) *
          Pr{let z ← samplingGame nonzero 2}[z.1.length = 2] = 7 / 9 := by
  rw [hitMass_nonzero, nonzero_found]
  simp only [Nat.add_one_sub_one, Nat.cast_one, Fintype.card_fin, Nat.cast_ofNat, one_mul]
  have h3 : (1 : ℝ≥0∞) / 3 ≤ 1 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le h3 ENNReal.one_ne_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

/-- The outcomes of the game, in the order of its coins. A table with verdict `true` is completed
after one or two further draws, depending on whether the draw first meets value zero. -/
def nonzeroCheck : IO Unit := do
  let outcomes := (samplerOutcomes (samplingGame nonzero 2)).map fun z =>
    (z.1.map fun t => t (), z.2)
  unless outcomes = [([], 1), ([1, 2], 3), ([1, 2], 2), ([2, 1], 3), ([2, 1], 2)] do
    throw <| IO.userError s!"sampling game: unexpected outcome list {outcomes}"

run_cmd liftM nonzeroCheck

/-! ## More tables than values, and `k = 0` -/

/-- On one entry with two values, every table has verdict `true`. -/
@[expose] def always (_ : Unit → Fin 2) : Bool × Unit := (true, ())

/-- Every column has two hits. -/
theorem columnHits_always (j : Unit → Fin 2) (i : Unit) : columnHits always j i = 2 := by
  revert j i
  decide

/-- With `k = 3` above the two values of the column, the game never finds `k` tables. -/
theorem always_found_three : Pr{let z ← samplingGame always 3}[z.1.length = 3] = 0 := by
  rw [prEvent_samplingGame_found always (by norm_num)]
  simp [columnHits_always]

/-- At `k = 0` the game returns its first table, so it never finds `0` tables, and the affine
bound of `samplingGame_success` would read `1 ≤ 0`. -/
theorem always_zero_threshold :
    ¬ Pr{let j ← $ᵗ (Unit → Fin 2)}[(always j).1 = true] ≤
      hitMass always * (((0 - 1 : ℕ) : ℝ≥0∞) / Fintype.card (Fin 2)) +
        (1 - ((0 - 1 : ℕ) : ℝ≥0∞) / Fintype.card (Fin 2)) *
          Pr{let z ← samplingGame always 0}[z.1.length = 0] := by
  have h0 : Pr{let z ← samplingGame always 0}[z.1.length = 0] = 0 := by
    rw [samplingGame_eq_drawUntil]
    simp [always]
  rw [h0]
  simp [always]

/-- The outcomes of the game at `k = 3` and at `k = 0`, in the order of its coins. -/
def alwaysCheck : IO Unit := do
  let three := (samplerOutcomes (samplingGame always 3)).map fun z => (z.1.map fun t => t (), z.2)
  unless three = [([0, 1], 2), ([1, 0], 2)] do
    throw <| IO.userError s!"sampling game: unexpected outcome list at k = 3: {three}"
  let zero := (samplerOutcomes (samplingGame always 0)).map fun z => (z.1.map fun t => t (), z.2)
  unless zero = [([0], 1), ([1], 1)] do
    throw <| IO.userError s!"sampling game: unexpected outcome list at k = 0: {zero}"

run_cmd liftM alwaysCheck

/-! ## Two indices -/

/-- On two entries with two values, every table has verdict `true` and index its entry at `0`. -/
@[expose] def firstEntry (j : Fin 2 → Fin 2) : Bool × Fin 2 := (true, j 0)

/-- The outcomes of the game, in the order of its coins, with each table written as its pair of
entries. A table with index `0` is found alone after one miss: its other value changes the index.
A table with index `1` is found with the table that differs from it at entry `1`. A column entry
that read only the verdict would find two tables on every table; `samplingGame_eq_drawUntil` also
rules that out. The check adds the evaluation itself, at the sampler of `Fin 2 → Fin 2`. -/
def firstEntryCheck : IO Unit := do
  let outcomes := (samplerOutcomes (samplingGame firstEntry 2)).map fun z =>
    (z.1.map fun t => (t 0, t 1), z.2)
  unless outcomes = [([(0, 0)], 2), ([(0, 1)], 2), ([(1, 0), (1, 1)], 2),
      ([(1, 1), (1, 0)], 2)] do
    throw <| IO.userError s!"sampling game: unexpected outcome list with two indices {outcomes}"

run_cmd liftM firstEntryCheck

end VCVioTest.SamplingGame
