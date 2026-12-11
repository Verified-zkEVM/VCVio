/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.CyclicMass

/-!
# Retry loops as orbit scans, and the selection weight of a cached position

A retry loop queries the encoding of a position, stops at the first accepted answer, and
otherwise moves to the next position along a permutation `step`
(`OracleComp.AcceptedScan.retryLoop`). It is the first-accepted scan of the orbit of its start
(`OracleComp.AcceptedScan.retryLoop_eq_scanWithAnswer`).

Suppose the encoded positions on each scanned orbit are distinct. Fix a position `x` with an
accepted answer in the initial cache. A scan from `r` selects `x` if it reaches `x` within its
budget and passes every earlier position. A cached rejection passes with probability one. A cached
acceptance stops the scan. An uncached position passes with the rejection probability
(`OracleComp.AcceptedScan.passFactor`). Summed over all starts `r`, the probability of stopping at
`x` is the selection weight `∑ d < n, ∏ k ∈ [1, d], passFactor (step⁻ᵏ x)`
(`OracleComp.AcceptedScan.selectionWeight`). With
`OracleComp.AcceptedScan.cyclic_selection_mass_le`, proved in `AcceptedScan/CyclicMass.lean`, the
weights of a set of cached accepted positions are bounded by its size and the number of occupied
positions, for one line and summed over a family of lines.

## Main definitions

* `OracleComp.AcceptedScan.retryLoop`: query, stop at an accepted answer, else retry at `step x`.
* `OracleComp.AcceptedScan.passFactor`: the probability that the scan passes a position.
* `OracleComp.AcceptedScan.selectionWeight`: the summed selection probability of a position.

## Main statements

* `OracleComp.AcceptedScan.retryLoop_eq_scanWithAnswer`: a retry loop is an orbit scan.
* `OracleComp.AcceptedScan.sum_prEvent_scan_eq_selectionWeight`,
  `OracleComp.AcceptedScan.sum_prEvent_scanWithAnswer_eq_selectionWeight`: summed over all
  starts, a cached accepted position is selected with its selection weight.
* `OracleComp.AcceptedScan.mul_sum_selectionWeight_le`,
  `OracleComp.AcceptedScan.mul_sum_sum_selectionWeight_le`: the selection weights of cached
  accepted positions, for one line and summed over lines.
-/

public section

open OracleSpec OracleComp
open scoped ENNReal

namespace OracleComp.AcceptedScan

variable {A X Y : Type} [DecidableEq Y]

/-- Query the encoding of `x`; return `x` and the answer if it is accepted, and otherwise retry at
`step x`, for at most `n` queries. -/
@[expose] def retryLoop (accepted : Finset Y) (encode : X → A) (step : Equiv.Perm X) :
    ℕ → X → OracleComp (A →ₒ Y) (Option (X × Y))
  | 0, _ => pure none
  | n + 1, x => do
    let y ← liftM ((A →ₒ Y).query (encode x))
    if y ∈ accepted then pure (some (x, y)) else retryLoop accepted encode step n (step x)

/-- A retry loop of at most `n` queries from `x` is the first-accepted scan of the orbit of `x`. -/
theorem retryLoop_eq_scanWithAnswer (accepted : Finset Y) (encode : X → A) (step : Equiv.Perm X)
    (n : ℕ) (x : X) :
    retryLoop accepted encode step n x = scanWithAnswer accepted encode (orbit step n x) := by
  induction n generalizing x with
  | zero => simp [retryLoop, orbit, scanWithAnswer]
  | succ n ih => simp only [retryLoop, orbit_succ, scanWithAnswer, ih]

variable [SampleableType Y]

/-- The probability that a scan against the lazy random oracle from `cache` passes the position
`x`: one if its cached answer is rejected, zero if it is accepted, and the rejection rate if it
is not cached. -/
@[expose] noncomputable def passFactor (accepted : Finset Y) (encode : X → A)
    (cache : (A →ₒ Y).QueryCache) (x : X) : ℝ≥0∞ :=
  match cache (encode x) with
  | some w => if w ∈ accepted then 0 else 1
  | none => Pr{let y ← $ᵗ Y}[y ∉ accepted]

/-- Sum the products of the pass factors for the `d` positions before `x`, over all `d < n`.
Suppose `x` has a cached accepted answer and the encoded positions on each scanned orbit are
distinct. Then this weight equals the sum over all starts of the probability of selecting `x`
(`OracleComp.AcceptedScan.sum_prEvent_scan_eq_selectionWeight`). -/
@[expose] noncomputable def selectionWeight (accepted : Finset Y) (encode : X → A)
    (step : Equiv.Perm X) (n : ℕ) (cache : (A →ₒ Y).QueryCache) (x : X) : ℝ≥0∞ :=
  ∑ d ∈ Finset.range n, ∏ k ∈ Finset.Icc 1 d, passFactor accepted encode cache ((⇑step.symm)^[k] x)

section Weight

variable [DecidableEq A]

/-- One step of the scan: it selects the cached accepted `x` at the first position, or passes the
first position and selects `x` later. -/
private theorem prEvent_scan_succ [DecidableEq X] (accepted : Finset Y) (encode : X → A)
    (step : Equiv.Perm X)
    (n : ℕ) (cache : (A →ₒ Y).QueryCache) {x : X} {w : Y} (cached : cache (encode x) = some w)
    (ok : w ∈ accepted) (r : X) (distinct : ((orbit step (n + 1) r).map encode).Nodup) :
    Pr{let z ← (simulateQ randomOracle (scan accepted encode (orbit step (n + 1) r))).run cache}[
        z.1 = some x] =
      (if r = x then 1 else 0) + passFactor accepted encode cache r *
        Pr{let z ← (simulateQ randomOracle
          (scan accepted encode (orbit step n (step r)))).run cache}[z.1 = some x] := by
  have tail := (List.nodup_cons.mp (by simpa only [orbit_succ, List.map_cons] using distinct)).2
  rw [probability_eq_fold accepted encode _ distinct, orbit_succ, List.foldr_cons,
    ← probability_eq_fold accepted encode _ tail]
  unfold passFactor
  cases hr : cache (encode r) with
  | some y =>
    by_cases yes : y ∈ accepted
    · simp [yes]
    · have : r ≠ x := by
        intro h; subst h; rw [hr, Option.some_inj] at cached; exact yes (cached ▸ ok)
      simp [yes, this]
  | none =>
    have : r ≠ x := by rintro rfl; simp [hr] at cached
    simp [this, prEvent_not_eq_one_sub]

/-- For one start `r`, the probability of selecting `x` sums the weights of the steps `d` at which
the orbit of `r` reaches `x`. -/
private theorem prEvent_scan_eq_sum [DecidableEq X] (accepted : Finset Y) (encode : X → A)
    (step : Equiv.Perm X)
    (cache : (A →ₒ Y).QueryCache) {x : X} {w : Y} (cached : cache (encode x) = some w)
    (ok : w ∈ accepted) (n : ℕ) (r : X) (distinct : ((orbit step n r).map encode).Nodup) :
    Pr{let z ← (simulateQ randomOracle (scan accepted encode (orbit step n r))).run cache}[
        z.1 = some x] =
      ∑ d ∈ Finset.range n, if (⇑step)^[d] r = x then
        ∏ k ∈ Finset.Icc 1 d, passFactor accepted encode cache ((⇑step.symm)^[k] x) else 0 := by
  induction n generalizing r with
  | zero => simp [orbit]
  | succ n ih =>
    have tail := (List.nodup_cons.mp (by simpa only [orbit_succ, List.map_cons] using distinct)).2
    rw [prEvent_scan_succ accepted encode step n cache cached ok r distinct, ih (step r) tail,
      Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Function.iterate_succ_apply]
      split_ifs with h
      · rw [Finset.prod_Icc_succ_top (by omega), mul_comm]
        congr
        rw [← h, ← Function.iterate_succ_apply]
        exact (step.left_inv.iterate (d + 1) r).symm
      · rw [mul_zero]

/-- **Selection weight.** Let the orbit of every start have distinct encodings. Summed over all
starts `r`, the probability that the scan of the orbit of `r` against the lazy random oracle from
`cache` selects a position `x` whose cached answer is accepted is the selection weight of `x`. -/
theorem sum_prEvent_scan_eq_selectionWeight [Fintype X] (accepted : Finset Y) (encode : X → A)
    (step : Equiv.Perm X) (n : ℕ) (distinct : ∀ r, ((orbit step n r).map encode).Nodup)
    (cache : (A →ₒ Y).QueryCache) {x : X} {w : Y} (cached : cache (encode x) = some w)
    (ok : w ∈ accepted) :
    ∑ r, Pr{let z ← (simulateQ randomOracle (scan accepted encode (orbit step n r))).run cache}[
        z.1 = some x] =
      selectionWeight accepted encode step n cache x := by
  classical
  simp_rw [prEvent_scan_eq_sum accepted encode step cache cached ok n _ (distinct _)]
  rw [Finset.sum_comm, selectionWeight]
  refine Finset.sum_congr rfl fun d _ => ?_
  have reach (r : X) : (⇑step)^[d] r = x ↔ r = (⇑step.symm)^[d] x :=
    ⟨fun h => h ▸ (step.left_inv.iterate d r).symm, fun h => h ▸ step.right_inv.iterate d x⟩
  simp only [reach, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `OracleComp.AcceptedScan.sum_prEvent_scan_eq_selectionWeight` for the scan that also returns
the answer: summed over all starts, the scan selects the cached accepted `x` with its selection
weight. -/
theorem sum_prEvent_scanWithAnswer_eq_selectionWeight [Fintype X] (accepted : Finset Y)
    (encode : X → A) (step : Equiv.Perm X) (n : ℕ)
    (distinct : ∀ r, ((orbit step n r).map encode).Nodup) (cache : (A →ₒ Y).QueryCache) {x : X}
    {w : Y} (cached : cache (encode x) = some w) (ok : w ∈ accepted) :
    ∑ r, Pr{let z ← (simulateQ randomOracle
        (scanWithAnswer accepted encode (orbit step n r))).run cache}[
        z.1.map Prod.fst = some x] =
      selectionWeight accepted encode step n cache x := by
  rw [← sum_prEvent_scan_eq_selectionWeight accepted encode step n distinct cache cached ok]
  simp [scan, simulateQ_map, StateT.run_map, prEvent_norm]

end Weight

/-- **Weights of one line.** Let `s` be a set of positions whose cached answers are accepted, and
let the orbit of every start have distinct encodings. Then `p` times the summed selection weights
of `s` is at most `p` times the number of occupied positions plus `1 - p` times the size of `s`,
where `p` is the acceptance rate. -/
theorem mul_sum_selectionWeight_le [Fintype X] (accepted : Finset Y) (encode : X → A)
    (cache : (A →ₒ Y).QueryCache) (s : Finset X)
    (good : ∀ x ∈ s, ∃ w, cache (encode x) = some w ∧ w ∈ accepted)
    (step : Equiv.Perm X) (n : ℕ) (distinct : ∀ r, ((orbit step n r).map encode).Nodup) :
    let p := Pr{let y ← $ᵗ Y}[y ∈ accepted]
    p * ∑ x ∈ s, selectionWeight accepted encode step n cache x ≤
      p * (occupied encode cache).card + (1 - p) * s.card := by
  classical
  have warm : s ⊆ occupied encode cache := fun x hx => by
    obtain ⟨w, hw, _⟩ := good x hx
    simp [occupied, hw]
  have mass := cyclic_selection_mass_le accepted encode cache s warm step n distinct
  simp only at mass ⊢
  refine le_of_eq_of_le ?_ mass
  congr 1
  simp_rw [prEvent_exists_finset_eq_sum s _
    (fun (x : X) (z : Option X × (A →ₒ Y).QueryCache) => z.1 = some x)
    (fun z i _ j _ hi hj => Option.some_injective _ (hi.symm.trans hj))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨w, cached, ok⟩ := good x hx
  exact (sum_prEvent_scan_eq_selectionWeight accepted encode step n distinct cache cached ok).symm

/-- **Weights of a family of lines.** The bound of
`OracleComp.AcceptedScan.mul_sum_selectionWeight_le`, summed over a finite family of lines, each
with its own encoding and its own set of cached accepted positions. -/
theorem mul_sum_sum_selectionWeight_le [Fintype X] {L : Type} (lines : Finset L)
    (accepted : Finset Y) (encode : L → X → A) (cache : (A →ₒ Y).QueryCache) (s : L → Finset X)
    (good : ∀ l ∈ lines, ∀ x ∈ s l, ∃ w, cache (encode l x) = some w ∧ w ∈ accepted)
    (step : Equiv.Perm X) (n : ℕ)
    (distinct : ∀ l ∈ lines, ∀ r, ((orbit step n r).map (encode l)).Nodup) :
    let p := Pr{let y ← $ᵗ Y}[y ∈ accepted]
    p * ∑ l ∈ lines, ∑ x ∈ s l, selectionWeight accepted (encode l) step n cache x ≤
      ∑ l ∈ lines, (p * (occupied (encode l) cache).card + (1 - p) * (s l).card) := by
  classical
  intro p
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l hl =>
    mul_sum_selectionWeight_le accepted (encode l) cache (s l) (good l hl) step n (distinct l hl)

end OracleComp.AcceptedScan
