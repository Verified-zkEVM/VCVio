/-
Copyright (c) 2026 aryaethn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aryaethn
-/
module

public import VCVio.CryptoFoundations.CoordinateFork.BlockFinder
public import VCVio.CryptoFoundations.Rewinding.Threshold
public import Mathlib.Data.Fin.VecNotation
meta import VCVio.CryptoFoundations.CoordinateFork.BlockFinder
meta import VCVio.CryptoFoundations.Rewinding.Threshold

/-!
# Regression checks for the block finder

**The contract, pinned.** `isFinder_blockFinder` carries `[SampleableType ((i : ι) → S i)]`, whose
synthesis for a dependent `Pi` type is delicate. The check instantiates it at alphabets of different
sizes, `Fin 5` and `Fin 3`, with thresholds `(3, 2)`, and states the contract with error `11/15` and
cost `4`, both evaluated from the theorem's statement and strictly below the trivial bounds.

**A nonempty good set.** A table with seven accepted challenges, six of them good, checks the
good set that the success probability counts.

**Running the finder.** The finder is computable, with the sampler `FinEnum.SampleableType` gives
the challenges through `Pi.finEnum`. It is run against the table on every outcome of its coins,
and each outcome's result and number of calls are checked.

The one-alphabet contract is checked in `VCVioTest/Forking/CoordinateFinder.lean`.
-/

public section

open OracleComp Rewinding CoordinateWise

open scoped ENNReal

namespace BlockFinderTest

/-- The first coordinate ranges over `Fin 5`, the second over `Fin 3`. -/
abbrev alph : Fin 2 → Type
  | 0 => Fin 5
  | 1 => Fin 3

instance : ∀ u, DecidableEq (alph u)
  | 0 => inferInstanceAs (DecidableEq (Fin 5))
  | 1 => inferInstanceAs (DecidableEq (Fin 3))

instance : ∀ u, Fintype (alph u)
  | 0 => inferInstanceAs (Fintype (Fin 5))
  | 1 => inferInstanceAs (Fintype (Fin 3))

instance : ∀ u, FinEnum (alph u)
  | 0 => inferInstanceAs (FinEnum (Fin 5))
  | 1 => inferInstanceAs (FinEnum (Fin 3))

instance : ∀ u, Nonempty (alph u)
  | 0 => inferInstanceAs (Nonempty (Fin 5))
  | 1 => inferInstanceAs (Nonempty (Fin 3))

/-- Thresholds `(3, 2)`. -/
def k : Fin 2 → ℕ := ![3, 2]

/-- The error of thresholds `(3, 2)` over `Fin 5` and `Fin 3` is `2/5 + 1/3 = 11/15`. -/
theorem kappa_eq : blockError (S := alph) k = 11 / 15 := by
  rw [blockError, Fin.sum_univ_two]
  have h5 : Fintype.card (alph 0) = 5 := by decide
  have h3 : Fintype.card (alph 1) = 3 := by decide
  simp only [k, h5, h3, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : ((3 - 1 : ℕ) : ℝ≥0∞) / ((5 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h2 : ((2 - 1 : ℕ) : ℝ≥0∞) / ((3 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h3' : (11 : ℝ≥0∞) / 15 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) h3',
    ENNReal.toReal_add h1 h2, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div]
  norm_num

/-- The contract at alphabets of different sizes: error `11/15` and cost `1 + 2 + 1 = 4`, both
evaluated from the statement of `isFinder_blockFinder`. -/
example : IsFinder (fun ρ X => IsBlockSpecialSound k X ∧ ∀ c ∈ X, ρ c = true)
    (blockFinder (S := alph) k) (11 / 15) 4 := by
  have h := isFinder_blockFinder (S := alph) k
  have hcost : (1 + ∑ j, ((k j - 1 : ℕ) : ℝ≥0∞)) = 4 := by
    rw [Fin.sum_univ_two]
    simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rwa [kappa_eq, hcost] at h

/-- A table with a nonempty good set: it accepts the six challenges with first coordinate below `3`
and second coordinate below `2`, and the challenge `(4, 2)`. The six are good; `(4, 2)` is not,
since its first column holds one accepted challenge and the threshold there is `3`. -/
def ρ (c : (u : Fin 2) → alph u) : Bool :=
  decide (((c 0 : Fin 5).val < 3 ∧ (c 1 : Fin 3).val < 2) ∨
    ((c 0 : Fin 5).val = 4 ∧ (c 1 : Fin 3).val = 2))

example : (Finset.univ.filter fun c : (u : Fin 2) → alph u => ρ c = true).card = 7 := by
  decide +kernel

example : (blockGoodSet k ρ).card = 6 := by
  decide +kernel

/-! The finder against `ρ`, run on every outcome of its coins. A rejected centre, one of eight,
ends the run after one call. The accepted centre `(4, 2)` has no accepted neighbour, so the finder
reads all four coordinate-`0` neighbours and both coordinate-`1` neighbours and fails after
`1 + 4 + 2 = 7` calls. A good centre has two accepted and two rejected coordinate-`0` neighbours
and one of each at coordinate `1`, so the finder succeeds after `4` to `7` calls, and both ends
occur. A returned set is a block star of accepted challenges: a centre, two members that differ from
it at coordinate `0` only and one at coordinate `1` only. The check runs inside `run_cmd`, so no
constant of the module enumerates the challenges when it is loaded. -/

/-- `X` is a star for thresholds `(3, 2)` at some centre `c`: four members, two of which differ from
`c` at coordinate `0` only and one at coordinate `1` only. -/
def isStar (X : Finset ((u : Fin 2) → alph u)) : Bool :=
  decide (∃ c ∈ X, X.card = 4 ∧
    (X.filter fun y => y 0 ≠ c 0 ∧ y 1 = c 1).card = 2 ∧
    (X.filter fun y => y 0 = c 0 ∧ y 1 ≠ c 1).card = 1)

run_cmd liftM (show IO Unit from do
  let outcomes := samplerOutcomes (runFinder (blockFinder (S := alph) k) ρ)
  unless outcomes.all fun z => match z.1 with
      | some X => isStar X && decide (∀ c ∈ X, ρ c = true) && 4 ≤ z.2 && z.2 ≤ 7
      | none => z.2 == 1 || z.2 == 7 do
    throw <| IO.userError s!"block finder: unexpected outcome costs {outcomes.map (·.2)}"
  unless outcomes.any (fun z => z.1.isSome && z.2 == 4) &&
      outcomes.any (fun z => z.1.isSome && z.2 == 7) &&
      outcomes.any (fun z => z.1.isNone && z.2 == 1) &&
      outcomes.any (fun z => z.1.isNone && z.2 == 7) do
    throw <| IO.userError "block finder: an expected outcome is missing")

end BlockFinderTest
