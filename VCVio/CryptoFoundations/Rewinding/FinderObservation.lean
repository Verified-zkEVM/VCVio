/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.Rewinding.SelectedTree
public import VCVio.CryptoFoundations.Rewinding.ThresholdAnalysis
public import VCVio.ProgramLogic.Unary.HoareTriple
import Mathlib.Data.List.NodupEquivFin

/-!
# Observations of the threshold finder

The ordered finder samples positions in a list. The selected-tree finder samples
elements of the remaining set. The two procedures agree on the joint law of success
and cost, including the cost of failed attempts, for positive thresholds.
-/

public section

open OracleComp OracleComp.ProgramLogic PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

namespace Rewinding

private theorem erased_pool {C : Type} [DecidableEq C] {l : List C} (hd : l.Nodup)
    (i : ℕ) (hi : i < l.length) :
    (l.eraseIdx i).toFinset = l.toFinset.erase l[i] := by
  rw [← hd.erase_getElem i hi]
  ext x
  simp [hd.mem_erase_iff]

private theorem untried_after_draw {C : Type} [DecidableEq C] {G : C → Type}
    {l : List C} (hd : l.Nodup) (i : Fin l.length) {found : ∀ b, Option (G b)}
    (hf : ∀ b ∈ l, found b = none) (v : Option (G l[i.val])) :
    ∀ j ∈ l.eraseIdx i, Function.update found l[i.val] v j = none := by
  intro j hj
  rw [← hd.erase_getElem i.val i.isLt, hd.mem_erase_iff] at hj
  rw [Function.update_of_ne hj.1, hf _ hj.2]

private theorem wp_uniformFin_equiv {C : Type} [Fintype C] {n : ℕ}
    (e : Fin (n + 1) ≃ C) (f : Fin (n + 1) → ℝ≥0∞) (g : C → ℝ≥0∞)
    (h : ∀ i, f i = g (e i)) :
    wp (ProbComp.uniformFin n) f = ∑ b, (Fintype.card C : ℝ≥0∞)⁻¹ * g b := by
  rw [show wp (ProbComp.uniformFin n) f = _ from wp_uniformFin n f Lean.Order.bot,
    div_eq_mul_inv, mul_comm, ← Finset.mul_sum, ← Fintype.card_congr e, Fintype.card_fin,
    Fintype.sum_equiv e f g h]

private theorem draw_pool {C : Type} [DecidableEq C] {l : List C} (hd : l.Nodup)
    {n : ℕ} (hl : l.length = n + 1)
    (f : Fin (n + 1) → ℝ≥0∞) (g : l.toFinset → ℝ≥0∞)
    (h : ∀ i, f i = g ⟨l[i.val]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩) :
    wp (ProbComp.uniformFin n) f =
      ∑ b : l.toFinset, (l.toFinset.card : ℝ≥0∞)⁻¹ * g b := by
  rw [← Fintype.card_coe]
  let e : Fin (n + 1) ≃ l.toFinset := (finCongr hl.symm).trans
    ((List.Nodup.getEquiv l hd).trans (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm))
  exact wp_uniformFin_equiv e f g h

variable {P : PFunctor.{0, 0}} [∀ a, Fintype (P.B a)] [∀ a, DecidableEq (P.B a)]
  [∀ a, MeasurableSpace (P.B a)] (ν : ∀ a, Measure (P.B a))
  {a : P.A} {W : Type} {G : P.B a → Type}
  (child : P.B a → ProbComp (Option W × ℕ))
  (run : (b : P.B a) → FreeM P.withDraw (Option (G b) × ℕ))
  (law : ∀ b (post : Bool → ℕ → ℝ≥0∞),
    wp (child b) (fun z => post z.1.isSome z.2) =
      wpFold (OpSpec.finderRun ν) (run b) (fun z => post z.1.isSome z.2))

-- The remaining quota and the successful answers always add up to the threshold.
-- The final count includes attempts spent before reaching this pool.
include law in
private theorem collect_eq_search
    (k : ℕ) (done : Finset (P.B a) → Prop) [DecidablePred done]
    (hdone : ∀ R, done R ↔ k ≤ R.card)
    (l : List (P.B a)) (hd : l.Nodup)
    (found : ∀ b, Option (G b)) (hf : ∀ b ∈ l, found b = none)
    (r : ℕ) (hk : (foundSet found).card + r = k) (count : ℕ)
    (post : Bool → ℕ → ℝ≥0∞) :
    wp ((collectChildren (fun j => StateT.lift (ProbComp.uniformFin j))
        (chargedChild child) r l).run count)
      (fun z => post (decide (z.1.length = r)) z.2) =
    wpFold (OpSpec.finderRun ν) (search run done found l.toFinset)
      (fun z => post (decide (done (foundSet z.1))) (count + z.2)) := by
  generalize hm : l.length = m
  induction m using Nat.strong_induction_on generalizing l found r count with
  | ind m ih =>
    subst m
    rw [search]
    cases r with
    | zero =>
      have h := (hdone (foundSet found)).mpr (by omega)
      rw [dite_eq_left (Or.inl h)]
      simp [h, StateT.run_pure]
    | succ r =>
      have hn : ¬ done (foundSet found) := mt (hdone _).mp (by omega)
      cases l with
      | nil => simp [hn, StateT.run_pure]
      | cons x xs =>
        rw [dite_eq_right (by simp [hn])]
        erw [wpFold_liftBind, OpSpec.finderRun_inr]
        rw [collectChildren_run_step _ _ _ _ xs.length rfl, wp, wp_bind]
        apply draw_pool hd rfl
        intro i
        simp only [chargedChild, StateT.run_mk, bind_map_left, wp_bind, wpFold_bind']
        let b := (x :: xs)[i.val]
        let tail := (x :: xs).eraseIdx i
        have ht : tail.length < (x :: xs).length := by
          simp [tail, List.length_eraseIdx, i.isLt]
        have hb : b ∈ x :: xs := List.getElem_mem _
        let more := fun (ok : Bool) (cost : ℕ) =>
          let q := if ok then r else r + 1
          wp ((collectChildren (fun j => StateT.lift (ProbComp.uniformFin j))
            (chargedChild child) q tail).run (count + cost))
            (fun z => post (decide (z.1.length = q)) z.2)
        refine Eq.trans ?_ ((law b more).trans ?_)
        · refine congrArg (wp _ ·) (funext fun z => ?_)
          cases z.1 <;> simp [more, tail]
        · refine congrArg _ (funext fun z => ?_)
          rw [wpFold_map']
          have hu := untried_after_draw hd i hf z.1
          have he := ih _ ht tail (hd.eraseIdx _) _ hu
            (if z.1.isSome then r else r + 1) (by
              rw [card_foundSet_update found (hf b hb)]
              split <;> omega) (count + z.2) rfl
          simp only [more, he, tail, erased_pool hd i.val i.isLt, b, Nat.add_assoc]

-- Failure of the first child aborts. Later failures consume a draw and continue.
include law in
private theorem threshold_eq_findBelow [Nonempty (P.B a)] (hu : ∀ b, ν a {b} =
    (Fintype.card (P.B a) : ℝ≥0∞)⁻¹)
    (k : ℕ) (hk : 1 ≤ k) (done : Finset (P.B a) → Prop) [DecidablePred done]
    (hdone : ∀ R, done R ↔ k ≤ R.card)
    (l : List (P.B a)) (hd : l.Nodup) (hall : l.toFinset = Finset.univ)
    (post : Bool → ℕ → ℝ≥0∞) :
    wp ((thresholdChildren (fun j => StateT.lift (ProbComp.uniformFin j))
        (chargedChild child) k l).run 0)
      (fun z => post z.1.isSome z.2) =
    wpFold (OpSpec.finderRun ν) (findBelow a run done)
      (fun z => post (z.1.elim false fun t => decide (done (foundSet t))) z.2) := by
  have hlen : l.length = Fintype.card (P.B a) := by
    rw [← List.toFinset_card_of_nodup hd, hall, Finset.card_univ]
  obtain _ | r := k
  · omega
  cases l with
  | nil =>
    have := Fintype.card_pos (α := P.B a)
    simp at hlen
    omega
  | cons x xs =>
    simp only [thresholdChildren, StateT.run_bind, StateT.run_lift, bind_assoc,
      LawfulMonad.pure_bind,
      chargedChild, StateT.run_mk, bind_map_left, wp_bind, findBelow]
    erw [wpFold_liftBind, OpSpec.finderRun_inl]
    have hall' (b : P.B a) : b ∈ x :: xs := List.mem_toFinset.mp (hall.symm ▸ Finset.mem_univ b)
    simp_rw [hu]
    apply wp_uniformFin_equiv (List.Nodup.getEquivOfForallMemList _ hd hall')
    intro i
    let b := (x :: xs)[i.val]
    let tail := (x :: xs).eraseIdx i
    rw [show (List.Nodup.getEquivOfForallMemList _ hd hall') i = b from rfl, wpFold_bind']
    let more := fun (ok : Bool) (cost : ℕ) =>
      if ok then
        wp ((collectChildren (fun j => StateT.lift (ProbComp.uniformFin j))
          (chargedChild child) r tail).run cost)
          (fun z => post (decide (z.1.length = r)) z.2)
      else post false cost
    refine Eq.trans ?_ ((law b more).trans ?_)
    · refine congrArg (wp _ ·) (funext fun z => ?_)
      cases z.1 with
      | none => simp [more, StateT.run_pure]
      | some w =>
        simp only [StateT.run_bind, StateT.run_pure, wp_bind, wp_pure, more,
          Option.isSome_some, ite_true, Nat.zero_add]
        refine congrArg (wp _ ·) (funext fun t => ?_)
        split <;> simp_all
    · refine congrArg _ (funext fun z => ?_)
      cases hz : z.1 with
      | none => simp [more]
      | some w =>
        let init : ∀ j, Option (G j) := Function.update (fun _ => none) b (some w)
        have hem : ∀ j ∈ tail, init j = none :=
          untried_after_draw hd i (found := fun _ => none) (fun _ _ => rfl) (some w)
        have hcard : (foundSet init).card + r = r + 1 := by
          unfold init
          rw [card_foundSet_update _ rfl]
          simp [foundSet, Nat.add_comm]
        have he := collect_eq_search ν child run law (r + 1) done hdone tail
          (hd.eraseIdx _) init hem r hcard z.2 post
        rw [show tail.toFinset = Finset.univ.erase b by
          rw [erased_pool hd i.val i.isLt, hall]] at he
        simp only [more, Option.isSome_some, ite_true, wpFold_map', Option.elim, he, init, b]

-- The map `g` reattaches the prefix as we recurse on the remaining requests.
private theorem finder_askFin [∀ a, SampleableType (P.B a)]
    (hu : ∀ a b, ν a {b} = (Fintype.card (P.B a) : ℝ≥0∞)⁻¹)
    (k : P.A → ℕ) (hk : ∀ a, 1 ≤ k a)
    (sel : (Display.subsetsOfCard (P := P) k).Selector)
    {α : Type} {F : α → Type} (leaf : ∀ x, Option (F x))
    (n : ℕ) (a : Fin n → P.A) (g : ((i : Fin n) → P.B (a i)) → α)
    (post : Bool → ℕ → ℝ≥0∞) :
    wp (runFinder (thresholdFinder (fun i => P.B (a i)) (fun i => k (a i)))
        (fun q => (leaf (g q)).isSome))
      (fun z => post z.1.isSome z.2) =
    wpFold (OpSpec.finderRun ν)
      (findWith _ sel leaf (FreeM.map g (askFin n a)))
      (fun z => post z.1.isSome z.2) := by
  induction n generalizing post with
  | zero =>
    change _ = post (((leaf (g (fun i => i.elim0))).map ULift.up.{0}).isSome) 1
    simp [thresholdFinder, runFinder, simulateQ_counted_thresholdFinderWithPools,
      thresholdProgram, counted_apply, StateT.run_modify]
    split <;> simp_all
  | succ n ih =>
    let C := fun i : Fin (n + 1) => P.B (a i)
    let next := fun b : C 0 =>
      FreeM.map (g ∘ Fin.cons (α := C) b) (askFin n fun i => a i.succ)
    let old := fun b : C 0 =>
      (fun z => (z.1.map (fun t => (b, t)), z.2)) <$>
        runFinder (thresholdFinder (fun i : Fin n => C i.succ) (fun i => k (a i.succ)))
          (fun q => (leaf (g (Fin.cons b q))).isSome)
    have step : ∀ (b : P.B (a 0)) (q : Bool → ℕ → ℝ≥0∞),
        wp (old b) (fun z => q z.1.isSome z.2) =
          wpFold (OpSpec.finderRun ν) (findWith _ sel leaf (next b))
            (fun z => q z.1.isSome z.2) := by
      intro b q
      simp only [old, wp_map, Function.comp_def, Option.isSome_map]
      exact ih (fun i => a i.succ) (g ∘ Fin.cons (α := C) b) q
    let done := fun R : Finset (P.B (a 0)) =>
      (Display.subsetsOfCard (P := P) k).ContainsMarked (a 0) ↑R
    let : DecidablePred done := sel.test (a 0)
    have hr := threshold_eq_findBelow ν old (fun b => findWith _ sel leaf (next b))
      step (hu _) (k (a 0)) (hk _) done
      (Display.containsMarked_subsetsOfCard_coe_iff k (a 0)) (challengePool (C 0))
      (nodup_challengePool _) (toFinset_challengePool _) post
    rw [thresholdFinder, runFinder_thresholdFinderWithPools_succ, wp, wp_map]
    refine Eq.trans ?_ (hr.trans ?_)
    · apply wp_congr_of_support
      intro z hz
      rw [Function.comp_apply]
      dsimp only
      rw [isSome_bind_assembleChildren (C := C) (k := fun i => k (a i)) z.1
        (length_thresholdChildren_run ProbComp.uniformFin (chargedChild old)
          (k (a 0)) (challengePool (C 0)) 0 z hz)]
    · have hm : FreeM.map g (askFin (n + 1) a) = FreeM.liftBind (a 0) next := by
        rw [askFin, FreeM.map_liftBind]
        exact congrArg (FreeM.liftBind (a 0)) (funext fun _ => (FreeM.comp_map _ _ _).symm)
      rw [hm, findWith, wpFold_map']
      refine congrArg _ (funext fun z => ?_)
      cases z.1 with
      | none => rfl
      | some found =>
        rw [Option.bind_some]
        unfold assembleWith
        dsimp only
        split <;> simp_all [done]
        rfl

/-- Equality of the joint observations of success and leaf visits. The lists and the selected
trees can order the children differently. The comparison uses a positive threshold at every
round because a zero threshold skips even the first child in the ordered finder. -/
theorem wp_thresholdFinder_eq_findChallenges {n : ℕ} (C : Fin n → Type)
    [∀ i, Fintype (C i)] [∀ i, SampleableType (C i)] [∀ i, DecidableEq (C i)]
    [∀ i, MeasurableSpace (C i)] (ν : (i : Fin n) → Measure (C i))
    (hu : ∀ i c, ν i {c} = (Fintype.card (C i) : ℝ≥0∞)⁻¹)
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i)
    (f : ((i : Fin n) → C i) → Bool) (post : Bool → ℕ → ℝ≥0∞) :
    wp (runFinder (thresholdFinder C k) f) (fun z => post z.1.isSome z.2) =
      wpFold (OpSpec.finderRun (P := challengeInterface C) ν) (findChallenges C k f)
        (fun z => post z.1.isSome z.2) := by
  have h := finder_askFin (P := challengeInterface C) ν hu k hk (challengeSelector C k)
    (F := fun x => PLift (f x = true)) (fun x => if hx : f x then some ⟨hx⟩ else none)
    n (fun i => i) id post
  rw [FreeM.id_map] at h
  simpa [findChallenges, challenges, apply_dite Option.isSome] using h

/-- The ordered finder inherits both the affine success estimate and the expected
number of leaf visits from the same selected-tree search. -/
theorem thresholdFinder_bounds {n : ℕ} (C : Fin n → Type)
    [∀ i, Fintype (C i)] [∀ i, SampleableType (C i)] [∀ i, DecidableEq (C i)]
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i) (f : ((i : Fin n) → C i) → Bool) :
    (acceptRate f ≤ thresholdError C k + (1 - thresholdError C k) *
      Pr{let z ← runFinder (thresholdFinder C k) f}[z.1.isSome]) ∧
    expectedCalls (runFinder (thresholdFinder C k) f) ≤ ∏ i, (k i : ℝ≥0∞) := by
  let _ : ∀ i, MeasurableSpace (C i) := fun _ => ⊤
  have : ∀ i, MeasurableSingletonClass (C i) := fun _ => ⟨fun _ => trivial⟩
  let μ : (i : Fin n) → Measure (C i) := fun _ => ProbabilityTheory.uniformOn Set.univ
  have hu : ∀ i c, μ i {c} = (Fintype.card (C i) : ℝ≥0∞)⁻¹ := fun i c => by
    simp [μ, ProbabilityTheory.uniformOn_univ]
  have : ∀ i, IsProbabilityMeasure (μ i) := fun _ =>
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have eq := wp_thresholdFinder_eq_findChallenges C μ hu k hk f
  rw [prEvent_eq_wp_indicator, expectedCalls_eq_lintegral_counter,
    ← wp_eq_lintegral _ (fun n : ℕ => (n : ℝ≥0∞)) (measurable_of_countable _) Lean.Order.bot,
    wp_map,
    eq (fun b _ => if b then 1 else 0), Function.comp_def]
  have cost := eq (fun _ n => n)
  unfold wp at cost
  rw [cost]
  exact findChallenges_bounds C μ hu k hk f

end Rewinding
