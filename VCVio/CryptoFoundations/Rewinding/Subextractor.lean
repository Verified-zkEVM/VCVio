/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.Rewinding.SamplingGame
public import VCVio.CryptoFoundations.Rewinding.ThresholdEager
import VCVio.CryptoFoundations.Rewinding.ThresholdBounds
import VCVio.EvalDist.IndepProduct
import VCVio.EvalDist.IndepProductMeasure

/-!
# One step of the Attema–Fehr–Klooß subextractor

`Rewinding.subextractorStep child idx γ k j` runs `child` on the table `j`. If the run succeeds,
the step reruns `child` on the tables that differ from `j` only at the index `i = idx j`, drawing
the entry at `i` without replacement, until `k - 1` more runs succeed or the entries run out. A
table whose own index is not `i` is not run: it is charged `γ` and counts as a failure, the early
abort of the subextractor of AFK, Fig. 4. The step returns the outputs of the successful runs
once it has `k` of them, and the total cost of its runs.

For a uniform table, `1 ≤ k` and an index that depends only on at most `Q` entries of the table:
* `Pr[child succeeds] ≤ (Q + 1)·(k − 1)/N + (1 − (k − 1)/N)·Pr[step succeeds]`
  (`Rewinding.subextractorStep_success`);
* the step's expected cost is at most `k` times the child's plus `(k − 1)·Q·γ`
  (`Rewinding.subextractorStep_expectedCalls_le`).

`Rewinding.subextractor` nests the steps over `n` rounds (AFK, Fig. 4), with the bounds of
Proposition 2 (`Rewinding.subextractor_success`, `Rewinding.subextractor_expectedCalls_le`). It
charges an early abort `γ = 1`, AFK's unit of one run of the prover, so its cost bound counts runs
when `base` charges one per run.
With one run of an acceptance test per table as its base (`Rewinding.acceptRun`):
* every success on a table `j` is a tree of accepted tables with root `j` in which the children
  of each node differ from it only at its index, have distinct entries there, and have its index
  (`Rewinding.subextractor_sound`, the table-level part of AFK, Proposition 1). AFK, Lemma 7 holds
  by construction: the index of round `i` is a function `idx i` of the table, read by every run on
  that table. Such a tree constrains the children of each node for that node's round only; if the
  index of every round is determined by the index of every later round (AFK's prefix property),
  it also has the indices of the common trunk of Proposition 1
  (`Rewinding.TableTree.Accepting.trunk`, `Rewinding.subextractor_sound_trunk`). The trunk of
  Proposition 1 also fixes the earlier challenges; that part is not stated here.

## Implementation notes

The runs are independent. Drawing in advance the outcome of a run on every pair of table and
index (`Fintype.mPi`) does not change the step's law, because the step runs each table at most once
(`List.mapM_evalDistEq_map_mPi_of_lossless`); AFK, footnote 7, replaces the subextractor's
randomness by a random function of the table for the same reason. For each drawn outcome table,
the step is `Rewinding.samplingGame` with the verdicts read from it, so the bounds of the game
(AFK, Lemmas 2, 3, 5 and 6) hold for each drawn table and, being affine, for their average.

## References

* T. Attema, S. Fehr, M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive Proofs*,
  TCC 2022, ePrint 2021/1377, Section 6.1, Fig. 4, Lemma 7 and Propositions 1 and 2.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Rewinding

variable {R C W : Type}

section

variable [DecidableEq R]

/-- A run of the subextractor step in the column at `i`: `child t` if the table `t` has index
`i`, and otherwise an early abort charged `γ`. -/
@[expose] def stepChild (child : (R → C) → ProbComp (Option W × ℕ)) (idx : (R → C) → R) (γ : ℕ)
    (t : R → C) (i : R) : ProbComp (Option W × ℕ) :=
  if idx t = i then child t else pure (none, γ)

/-- A drawn outcome table: on a pair of a table and another index, it holds the early abort. -/
private theorem abort_of_mem_support [Fintype R] [Fintype C]
    (child : (R → C) → ProbComp (Option W × ℕ)) (idx : (R → C) → R) (γ : ℕ)
    {Φ : (R → C) × R → Option W × ℕ}
    (hΦ : Φ ∈ support (Fintype.mPi fun p : (R → C) × R => stepChild child idx γ p.1 p.2))
    {t : R → C} {i : R} (h : idx t ≠ i) : Φ (t, i) = (none, γ) := by
  have := mem_support_mPi _ Φ hΦ (t, i)
  simpa [stepChild, h] using this

/-- The verdict and index of a table under a drawn outcome table. -/
private def verdictOf (idx : (R → C) → R) (Φ : (R → C) × R → Option W × ℕ) (t : R → C) :
    Bool × R :=
  ((Φ (t, idx t)).1.isSome, idx t)

/-- In the column of `j`, a drawn run succeeds exactly when its table's verdict holds with the
index of `j`. -/
private theorem accept_eq [Fintype R] [Fintype C] (child : (R → C) → ProbComp (Option W × ℕ))
    (idx : (R → C) → R) (γ : ℕ) {Φ : (R → C) × R → Option W × ℕ}
    (hΦ : Φ ∈ support (Fintype.mPi fun p : (R → C) × R => stepChild child idx γ p.1 p.2))
    (j : R → C) :
    ((fun y : Option W × ℕ => y.1.isSome) ∘ fun c => Φ (Function.update j (idx j) c, idx j)) =
      fun c => decide (verdictOf idx Φ (Function.update j (idx j) c) = (true, idx j)) := by
  funext c
  by_cases h : idx (Function.update j (idx j) c) = idx j
  · simp [verdictOf, h]
  · simp [verdictOf, h, abort_of_mem_support child idx γ hΦ h]

/-- A computation of propositions has the event probability of any computation with its law. -/
private theorem prEvent_eq_of_evalDistEq {mx my : ProbComp Prop} (h : mx =ᵈ my) :
    prEvent mx = prEvent my := by
  simpa only [id_map] using h.prEvent_eq id

variable [DecidableEq C] [SampleableType C]

/-- One step of the subextractor on the table `j` (AFK, Fig. 4). -/
@[expose] def subextractorStep (child : (R → C) → ProbComp (Option W × ℕ)) (idx : (R → C) → R)
    (γ k : ℕ) (j : R → C) : ProbComp (Option (List W) × ℕ) := do
  let z ← child j
  match z.1 with
  | none => pure (none, z.2)
  | some w => do
      let t ← (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
        (chargedChild fun c => stepChild child idx γ (Function.update j (idx j) c) (idx j))
        (k - 1) ((challengePool C).erase (j (idx j)))).run z.2
      pure (if t.1.length = k - 1 then some (w :: t.1) else none, t.2)

/-- The step after its first run `z`, reading the other runs from the list `tbl`. -/
private noncomputable def stepOf (k : ℕ) (z : Option W × ℕ) (tbl : List (Option W × ℕ)) :
    ProbComp (Option (List W) × ℕ) :=
  match z.1 with
  | none => pure (none, z.2)
  | some w =>
      (fun d : List (Option W × ℕ) => (if (d.filterMap Prod.fst).length = k - 1 then
          some (w :: d.filterMap Prod.fst) else none, z.2 + (d.map Prod.snd).sum)) <$>
        ProbComp.drawUntil (fun y : Option W × ℕ => y.1.isSome) (k - 1) tbl

/-- The step reading every run from a table `Φ` of outcomes indexed by table and index. -/
private noncomputable def tableStep (idx : (R → C) → R) (k : ℕ) (Φ : (R → C) × R → Option W × ℕ)
    (j : R → C) : ProbComp (Option (List W) × ℕ) :=
  stepOf k (Φ (j, idx j))
    (((challengePool C).erase (j (idx j))).map fun c => Φ (Function.update j (idx j) c, idx j))

/-- The step has the law of drawing the outcome of a run on every table and index first. -/
private theorem step_eager [Fintype R] [Fintype C] [Countable W]
    (child : (R → C) → ProbComp (Option W × ℕ)) (idx : (R → C) → R) (γ k : ℕ) (j : R → C) :
    subextractorStep child idx γ k j =ᵈ
      (Fintype.mPi (fun p : (R → C) × R => stepChild child idx γ p.1 p.2) >>= fun Φ =>
        tableStep idx k Φ j) := by
  classical
  let : MeasurableSpace (Option W × ℕ) := ⊤
  let g := fun p : (R → C) × R => stepChild child idx γ p.1 p.2
  let i := idx j
  let pool := (challengePool C).erase (j i)
  let L := pool.map fun c => (Function.update j i c, i)
  have hcj : child j = g (j, i) := by simp [g, i, stepChild]
  -- the column's runs drawn in advance
  have h1 : subextractorStep child idx γ k j =ᵈ
      (do let z ← child j; let tbl ← L.mapM g; stepOf k z tbl) := by
    unfold subextractorStep
    refine EvalDistEq.bind_right _ fun z => ?_
    rcases z with ⟨_ | w, n⟩
    · exact (EvalDistEq.bind_const _ _).symm
    · dsimp only
      have he := collectChildren_eager ProbComp.uniformFin
        (fun c => stepChild child idx γ (Function.update j i c) i) pool.length (k - 1) pool rfl n
      have h' := EvalDistEq.map (m := ProbComp) (m' := ProbComp) he
        fun t : List W × ℕ => (if t.1.length = k - 1 then some (w :: t.1) else none, t.2)
      simp only [bind_pure_comp]
      refine EvalDistEq.trans h' ?_
      simp only [L, List.mapM_map, map_bind, stepOf]
      refine EvalDistEq.bind_right _ fun tbl => ?_
      rw [collectChildren_table _ (k - 1) tbl rfl n, Functor.map_map]
  -- the first run and the column's runs as one run along a list of distinct pairs
  have hnd : ((j, i) :: L).Nodup := by
    have hinj : Function.Injective fun c => (Function.update j i c, i) := fun c c' h => by
      simpa using congrFun (congrArg Prod.fst h) i
    refine List.nodup_cons.2 ⟨fun hmem => ?_, ((nodup_challengePool C).erase _).map hinj⟩
    obtain ⟨c, hc, hce⟩ := List.mem_map.1 hmem
    have hci : c = j i := by simpa using congrFun (congrArg Prod.fst hce) i
    exact ((nodup_challengePool C).mem_erase_iff.1 hc).1 hci
  have h2 := (List.mapM_evalDistEq_map_mPi_of_lossless (m := ProbComp) g (fun _ => measure_univ) _
    hnd).bind_left
    (fun p => stepOf k (p.headD (none, 0)) p.tail)
  refine h1.trans ?_
  rw [hcj]
  simp only [List.mapM_cons, bind_assoc, pure_bind, List.headD_cons, List.tail_cons] at h2
  refine h2.trans ?_
  simp only [bind_map_left, List.map_cons, List.headD_cons, List.tail_cons, L, List.map_map]
  rfl

end

/-! ### The step under a change of tables -/

section

variable {R' W' : Type} [DecidableEq R] [DecidableEq R'] [DecidableEq C] [SampleableType C]

/-- A step on embedded tables is the step on the original tables with mapped outputs. -/
private theorem subextractorStep_map (e : (R' → C) → R → C) (ρ : R' → R)
    (hρ : Function.Injective ρ) (f : W' → W) (child : (R → C) → ProbComp (Option W × ℕ))
    (child' : (R' → C) → ProbComp (Option W' × ℕ))
    (hchild : ∀ g, child (e g) = (fun z => (z.1.map f, z.2)) <$> child' g)
    (idx : (R → C) → R) (idx' : (R' → C) → R') (hidx : ∀ g, idx (e g) = ρ (idx' g))
    (hupd : ∀ g r c, e (Function.update g r c) = Function.update (e g) (ρ r) c)
    (happ : ∀ g r, e g (ρ r) = g r) (γ k : ℕ) (g : R' → C) :
    subextractorStep child idx γ k (e g) =
      (fun z => (z.1.map (List.map f), z.2)) <$> subextractorStep child' idx' γ k g := by
  have hcol : (chargedChild fun c =>
      stepChild child idx γ (Function.update (e g) (idx (e g)) c) (idx (e g))) =
      fun c => Option.map f <$>
        chargedChild (fun c =>
          stepChild child' idx' γ (Function.update g (idx' g) c) (idx' g)) c := by
    funext c
    refine StateT.ext fun s => ?_
    simp only [chargedChild, StateT.run_mk, StateT.run_map, Functor.map_map]
    rw [hidx, ← hupd]
    unfold stepChild
    simp only [hidx, hρ.eq_iff]
    split_ifs
    · rw [hchild, Functor.map_map]
    · simp
  unfold subextractorStep
  rw [hchild, bind_map_left, map_bind]
  refine bind_congr fun z => ?_
  rcases z with ⟨_ | w, s⟩
  · simp
  · simp only [Option.map]
    rw [hcol, collectChildren_map_output _ _ _ _ _ _ rfl, StateT.run_map, bind_map_left, map_bind,
      hidx, happ]
    refine bind_congr fun t => ?_
    simp only [List.length_map, map_pure]
    split_ifs <;> simp

/-- The run `child` with its outputs forgotten. -/
private def forget (child : (R → C) → ProbComp (Option W × ℕ)) (j : R → C) :
    ProbComp (Option Unit × ℕ) :=
  (fun z => (z.1.map fun _ => (), z.2)) <$> child j

/-- The step on the runs with forgotten outputs is the step with its outputs forgotten. -/
private theorem step_forget (child : (R → C) → ProbComp (Option W × ℕ)) (idx : (R → C) → R)
    (γ k : ℕ) (j : R → C) :
    subextractorStep (forget child) idx γ k j =
      (fun z => (z.1.map (List.map fun _ => ()), z.2)) <$> subextractorStep child idx γ k j :=
  subextractorStep_map id id Function.injective_id (fun _ => ()) _ child (fun _ => rfl) idx idx
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) γ k j

end

section

variable [Fintype R] [DecidableEq R] [Fintype C] [SampleableType C]

/-- A function of one run per uniform table has the law of reading it off the drawn outcomes. -/
private theorem map_child_eager {β : Type}
    (child : (R → C) → ProbComp (Option W × ℕ)) (idx : (R → C) → R) (γ : ℕ)
    (h : Option W × ℕ → β) :
    ($ᵗ (R → C) >>= fun j => h <$> child j) =ᵈ
      (Fintype.mPi (fun p : (R → C) × R => stepChild child idx γ p.1 p.2) >>= fun Φ =>
        $ᵗ (R → C) >>= fun j => pure (h (Φ (j, idx j)))) := by
  let : MeasurableSpace (Option W × ℕ) := ⊤
  let g := fun p : (R → C) × R => stepChild child idx γ p.1 p.2
  refine (EvalDistEq.bind_right _ fun j => ?_).trans (EvalDistEq.bind_bind_swap _ _ _)
  have hmarg : (fun Φ : (R → C) × R → Option W × ℕ => Φ (j, idx j)) <$> Fintype.mPi g =ᵈ
      g (j, idx j) := by
    refine EvalDistEq.of_evalDist_eq ?_
    rw [evalDist_map _ (measurable_pi_apply (j, idx j))]
    exact evalDist_map_eval_mPi g (fun _ => measure_univ) (j, idx j)
  have hcj : child j = g (j, idx j) := by simp [g, stepChild]
  rw [hcj]
  refine (hmarg.symm.map h).trans ?_
  rw [Functor.map_map, map_eq_bind_pure_comp]
  exact EvalDistEq.refl _

end

section

variable [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [SampleableType C]

/-- Reading the drawn outcomes, the step succeeds as the sampling game of their verdicts finds
`k` entries. -/
private theorem prEvent_tableStep (child : (R → C) → ProbComp (Option W × ℕ))
    (idx : (R → C) → R) (γ : ℕ) {k : ℕ} (hk : 1 ≤ k) {Φ : (R → C) × R → Option W × ℕ}
    (hΦ : Φ ∈ support (Fintype.mPi fun p : (R → C) × R => stepChild child idx γ p.1 p.2)) :
    Pr{let j ← $ᵗ (R → C); let z ← tableStep idx k Φ j}[z.1.isSome] =
      Pr{let z ← samplingGame (verdictOf idx Φ) k}[z.1.length = k] := by
  let : MeasurableSpace (R → C) := ⊤
  rw [samplingGame_eq_drawUntil, map_bind, prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  refine lintegral_congr fun j => ?_
  have hacc := accept_eq child idx γ hΦ j
  unfold tableStep stepOf
  cases hz : (Φ (j, idx j)).1 with
  | none =>
      have hv : (verdictOf idx Φ j).1 = false := by simp [verdictOf, hz]
      simp [hv, show (0 : ℕ) ≠ k by omega]
  | some w =>
      have hv : (verdictOf idx Φ j).1 = true := by simp [verdictOf, hz]
      have hv2 : (verdictOf idx Φ j).2 = idx j := rfl
      simp only [hv, hv2, ite_true]
      rw [ProbComp.drawUntil_map _ _ _ _ _ rfl, hacc]
      simp only [Functor.map_map]
      congr 2
      funext d
      have hlen : (List.filterMap Prod.fst (List.map
          (fun c => Φ (Function.update j (idx j) c, idx j)) d)).length =
          (d.filter fun c => decide (verdictOf idx Φ (Function.update j (idx j) c) =
            (true, idx j))).length := by
        rw [List.filterMap_map, List.length_filterMap_eq_countP, List.countP_eq_length_filter,
          ← hacc]
        rfl
      simp only [hlen]
      apply propext
      constructor <;> intro h <;> split_ifs at h ⊢ <;> simp_all
      omega

/-- The success bound of one step, for countable outputs. -/
private theorem step_success_of_countable [Countable W]
    (child : (R → C) → ProbComp (Option W × ℕ)) (idx : (R → C) → R) (γ : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (Q : ℕ) (S : (R → C) → Finset R)
    (hS : ∀ j, (S j).card ≤ Q)
    (hidx : ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → idx j' = idx j) :
    Pr{let j ← $ᵗ (R → C); let z ← child j}[z.1.isSome] ≤
      (Q + 1) * (((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C) +
        (1 - ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C) *
          Pr{let j ← $ᵗ (R → C); let z ← subextractorStep child idx γ k j}[z.1.isSome] := by
  classical
  let : MeasurableSpace (Option W × ℕ) := ⊤
  let g := fun p : (R → C) × R => stepChild child idx γ p.1 p.2
  set κ := ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C
  let : MeasurableSpace ((R → C) × R → Option W × ℕ) := ⊤
  let : MeasurableSpace (R → C) := ⊤
  let μ := 𝒟[Fintype.mPi g]
  have hA : Pr{let j ← $ᵗ (R → C); let z ← child j}[z.1.isSome] =
      ∫⁻ Φ, Pr{let j ← $ᵗ (R → C)}[(verdictOf idx Φ j).1 = true] ∂μ := by
    have h1 : (do let j ← $ᵗ (R → C); (fun z : Option W × ℕ => z.1.isSome = true) <$> child j) =ᵈ
        (do let Φ ← Fintype.mPi g; let j ← $ᵗ (R → C); pure ((verdictOf idx Φ j).1 = true)) :=
      map_child_eager child idx γ _
    calc Pr{let j ← $ᵗ (R → C); let z ← child j}[z.1.isSome]
        = prEvent ($ᵗ (R → C) >>= fun j =>
            (fun z : Option W × ℕ => z.1.isSome = true) <$> child j) := rfl
      _ = _ := by
          rw [prEvent_eq_of_evalDistEq h1, prEvent_bind_of_discrete]
          refine lintegral_congr fun Φ => ?_
          simp only [bind_pure_comp]
  have hB : Pr{let j ← $ᵗ (R → C); let z ← subextractorStep child idx γ k j}[z.1.isSome] =
      ∫⁻ Φ, Pr{let z ← samplingGame (verdictOf idx Φ) k}[z.1.length = k] ∂μ := by
    have hstep : ($ᵗ (R → C) >>= fun j =>
        (fun z : Option (List W) × ℕ => z.1.isSome = true) <$> subextractorStep child idx γ k j) =ᵈ
        (Fintype.mPi g >>= fun Φ => $ᵗ (R → C) >>= fun j =>
          (fun z : Option (List W) × ℕ => z.1.isSome = true) <$> tableStep idx k Φ j) := by
      refine (EvalDistEq.bind_right _ fun j => ?_).trans (EvalDistEq.bind_bind_swap _ _ _)
      have h := (step_eager child idx γ k j).map (fun z : Option (List W) × ℕ => z.1.isSome = true)
      rwa [map_bind] at h
    calc Pr{let j ← $ᵗ (R → C); let z ← subextractorStep child idx γ k j}[z.1.isSome]
        = prEvent ($ᵗ (R → C) >>= fun j =>
            (fun z : Option (List W) × ℕ => z.1.isSome = true) <$>
              subextractorStep child idx γ k j) := rfl
      _ = _ := by
          rw [prEvent_eq_of_evalDistEq hstep, prEvent_bind_of_discrete]
          refine lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
            MeasurableSet.of_discrete fun Φ hΦ => ?_)
          exact prEvent_tableStep child idx γ hk hΦ
  rw [hA, hB]
  calc ∫⁻ Φ, Pr{let j ← $ᵗ (R → C)}[(verdictOf idx Φ j).1 = true] ∂μ
      ≤ ∫⁻ Φ, ((Q + 1) * κ + (1 - κ) * Pr{let z ← samplingGame (verdictOf idx Φ) k}[z.1.length = k])
          ∂μ :=
        lintegral_mono fun Φ =>
          samplingGame_success_of_local (verdictOf idx Φ) hk Q S hS fun j j' h => hidx j j' h
    _ = (Q + 1) * κ + (1 - κ) * ∫⁻ Φ, Pr{let z ← samplingGame (verdictOf idx Φ) k}[z.1.length = k]
          ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ Measurable.of_discrete]

/-- Reading the drawn outcomes, the step's cost is the weighted cost of the sampling game of their
verdicts, each table charged its run's cost. -/
private theorem cost_tableStep (child : (R → C) → ProbComp (Option W × ℕ)) (idx : (R → C) → R)
    (γ k : ℕ) {Φ : (R → C) × R → Option W × ℕ}
    (hΦ : Φ ∈ support (Fintype.mPi fun p : (R → C) × R => stepChild child idx γ p.1 p.2)) :
    ($ᵗ (R → C) >>= fun j =>
        (fun z : Option (List W) × ℕ => (z.2 : ℝ≥0∞)) <$> tableStep idx k Φ j) =
      samplingGameCost (verdictOf idx Φ) (fun t => ((Φ (t, idx t)).2 : ℝ≥0∞)) γ k := by
  rw [samplingGameCost]
  refine bind_congr fun j => ?_
  have hacc := accept_eq child idx γ hΦ j
  have hv2 : (verdictOf idx Φ j).2 = idx j := rfl
  unfold tableStep stepOf
  cases hz : (Φ (j, idx j)).1 with
  | none =>
      have hv : (verdictOf idx Φ j).1 = false := by simp [verdictOf, hz]
      simp [hv]
  | some w =>
      have hv : (verdictOf idx Φ j).1 = true := by simp [verdictOf, hz]
      simp only [hv, hv2, ite_true]
      rw [ProbComp.drawUntil_map _ _ _ _ _ rfl, hacc]
      simp only [Functor.map_map]
      congr 1
      funext d
      have hentry : ∀ c, ((Φ (Function.update j (idx j) c, idx j)).2 : ℝ≥0∞) =
          entryCost (verdictOf idx Φ) (fun t => ((Φ (t, idx t)).2 : ℝ≥0∞)) γ j (idx j) c := by
        intro c
        by_cases h : idx (Function.update j (idx j) c) = idx j
        · simp [entryCost, verdictOf, h]
        · simp [entryCost, verdictOf, h, abort_of_mem_support child idx γ hΦ h]
      simp only [Nat.cast_add, Nat.cast_list_sum, List.map_map]
      congr 2
      exact List.map_congr_left fun c _ => hentry c

end

/-- The cost bound of one step, for countable outputs. -/
private theorem step_expectedCalls_of_countable [Fintype R] [DecidableEq R] [DecidableEq C]
    [SampleableType C] [Countable W] (child : (R → C) → ProbComp (Option W × ℕ))
    (idx : (R → C) → R) (γ : ℕ) {k : ℕ} (hk : 1 ≤ k) (Q : ℕ) (S : (R → C) → Finset R)
    (hS : ∀ j, (S j).card ≤ Q)
    (hidx : ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → idx j' = idx j) :
    expectedCalls ($ᵗ (R → C) >>= subextractorStep child idx γ k) ≤
      k * expectedCalls ($ᵗ (R → C) >>= child) + ((k - 1 : ℕ) : ℝ≥0∞) * Q * γ := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let : MeasurableSpace (Option W × ℕ) := ⊤
  let g := fun p : (R → C) × R => stepChild child idx γ p.1 p.2
  let : MeasurableSpace ((R → C) × R → Option W × ℕ) := ⊤
  let μ := 𝒟[Fintype.mPi g]
  let Γ : ((R → C) × R → Option W × ℕ) → (R → C) → ℝ≥0∞ := fun Φ t => ((Φ (t, idx t)).2 : ℝ≥0∞)
  have hA : expectedCalls ($ᵗ (R → C) >>= child) =
      ∫⁻ Φ, ∫⁻ x, x ∂𝒟[Γ Φ <$> ($ᵗ (R → C))] ∂μ := by
    have h1 : ((fun z : Option W × ℕ => (z.2 : ℝ≥0∞)) <$> ($ᵗ (R → C) >>= child)) =ᵈ
        (Fintype.mPi g >>= fun Φ => $ᵗ (R → C) >>= fun j => pure (Γ Φ j)) := by
      rw [map_bind]
      exact map_child_eager child idx γ _
    rw [expectedCalls_eq_lintegral_id, h1.evalDist_eq,
      lintegral_evalDist_bind_of_discrete _ _ measurable_id']
    refine lintegral_congr fun Φ => ?_
    simp only [bind_pure_comp]
  have hB : expectedCalls ($ᵗ (R → C) >>= subextractorStep child idx γ k) =
      ∫⁻ Φ, ∫⁻ x, x ∂𝒟[samplingGameCost (verdictOf idx Φ) (Γ Φ) γ k] ∂μ := by
    have h2 : ((fun z : Option (List W) × ℕ => (z.2 : ℝ≥0∞)) <$>
        ($ᵗ (R → C) >>= subextractorStep child idx γ k)) =ᵈ
        (Fintype.mPi g >>= fun Φ => $ᵗ (R → C) >>= fun j =>
          (fun z : Option (List W) × ℕ => (z.2 : ℝ≥0∞)) <$> tableStep idx k Φ j) := by
      rw [map_bind]
      refine (EvalDistEq.bind_right _ fun j => ?_).trans (EvalDistEq.bind_bind_swap _ _ _)
      have h := (step_eager child idx γ k j).map (fun z : Option (List W) × ℕ => (z.2 : ℝ≥0∞))
      rwa [map_bind] at h
    rw [expectedCalls_eq_lintegral_id, h2.evalDist_eq,
      lintegral_evalDist_bind_of_discrete _ _ measurable_id']
    refine lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _
      MeasurableSet.of_discrete fun Φ hΦ => ?_)
    dsimp only
    rw [cost_tableStep child idx γ k hΦ]
  rw [hA, hB]
  calc ∫⁻ Φ, ∫⁻ x, x ∂𝒟[samplingGameCost (verdictOf idx Φ) (Γ Φ) γ k] ∂μ
      ≤ ∫⁻ Φ, (k * (∫⁻ x, x ∂𝒟[Γ Φ <$> ($ᵗ (R → C))]) + ((k - 1 : ℕ) : ℝ≥0∞) * Q * γ) ∂μ := by
        refine lintegral_mono fun Φ => (samplingGameCost_le _ _ _ hk).trans ?_
        gcongr
        exact missMass_le (verdictOf idx Φ) Q S hS fun j j' h => hidx j j' h
    _ = k * (∫⁻ Φ, ∫⁻ x, x ∂𝒟[Γ Φ <$> ($ᵗ (R → C))] ∂μ) + ((k - 1 : ℕ) : ℝ≥0∞) * Q * γ := by
        rw [lintegral_add_left Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete,
          lintegral_const, measure_univ, mul_one]

section

variable [Fintype R] [DecidableEq R] [DecidableEq C] [SampleableType C]

/-- **One subextractor step, success** (AFK, Lemmas 2 and 3). For `1 ≤ k` and an index that
depends only on the entries in `S j`, at most `Q` of them, the child succeeds on a uniform table
with probability at most `(Q + 1)·(k − 1)/N + (1 − (k − 1)/N)·Pr[the step succeeds]`. -/
theorem subextractorStep_success [Fintype C] (child : (R → C) → ProbComp (Option W × ℕ))
    (idx : (R → C) → R) (γ : ℕ) {k : ℕ} (hk : 1 ≤ k) (Q : ℕ) (S : (R → C) → Finset R)
    (hS : ∀ j, (S j).card ≤ Q)
    (hidx : ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → idx j' = idx j) :
    Pr{let j ← $ᵗ (R → C); let z ← child j}[z.1.isSome] ≤
      (Q + 1) * (((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C) +
        (1 - ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C) *
          Pr{let j ← $ᵗ (R → C); let z ← subextractorStep child idx γ k j}[z.1.isSome] := by
  have h := step_success_of_countable (forget child) idx γ hk Q S hS hidx
  simpa only [forget, step_forget, Functor.map_map, Function.comp_def, Option.isSome_map]
    using h

/-- **One subextractor step, cost** (AFK, Lemmas 5 and 6). For `1 ≤ k` and an index that depends
only on the entries in `S j`, at most `Q` of them, the step's expected cost on a uniform table is
at most `k` times the child's plus `(k − 1)·Q·γ`. -/
theorem subextractorStep_expectedCalls_le (child : (R → C) → ProbComp (Option W × ℕ))
    (idx : (R → C) → R) (γ : ℕ) {k : ℕ} (hk : 1 ≤ k) (Q : ℕ) (S : (R → C) → Finset R)
    (hS : ∀ j, (S j).card ≤ Q)
    (hidx : ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → idx j' = idx j) :
    expectedCalls ($ᵗ (R → C) >>= subextractorStep child idx γ k) ≤
      k * expectedCalls ($ᵗ (R → C) >>= child) + ((k - 1 : ℕ) : ℝ≥0∞) * Q * γ := by
  have h := step_expectedCalls_of_countable (forget child) idx γ hk Q S hS hidx
  have e1 : expectedCalls ($ᵗ (R → C) >>= subextractorStep (forget child) idx γ k) =
      expectedCalls ($ᵗ (R → C) >>= subextractorStep child idx γ k) := by
    refine expectedCalls_congr_snd ?_
    simp only [map_bind, step_forget, Functor.map_map]
    exact EvalDistEq.refl _
  have e2 : expectedCalls ($ᵗ (R → C) >>= forget child) =
      expectedCalls ($ᵗ (R → C) >>= child) := by
    refine expectedCalls_congr_snd ?_
    simp only [map_bind, forget, Functor.map_map]
    exact EvalDistEq.refl _
  rwa [e1, e2] at h

end

/-! ### The recursion (AFK, Fig. 4 and Proposition 2) -/

section

variable [DecidableEq R] [DecidableEq C] [SampleableType C]

/-- The subextractor for the rounds `Fin n` (AFK, Fig. 4). Round `0` is the outermost step, with
index `idx 0` and threshold `k 0`; its runs are subextractors for the remaining rounds, and an
early abort is charged `γ = 1`, one run of the prover in AFK's Proposition 2. With no rounds it is
`base`. The outputs found on the table `j` are combined by `node j`. -/
@[expose] def subextractor (base : (R → C) → ProbComp (Option W × ℕ))
    (node : (R → C) → List W → W) :
    (n : ℕ) → (Fin n → (R → C) → R) → (Fin n → ℕ) → (R → C) → ProbComp (Option W × ℕ)
  | 0, _, _ => base
  | n + 1, idx, k => fun j =>
      (fun z => (z.1.map (node j), z.2)) <$>
        subextractorStep (subextractor base node n (fun i => idx i.succ) (fun i => k i.succ))
          (idx 0) 1 (k 0) j

end

section

variable {R' W' : Type} [DecidableEq R] [DecidableEq R'] [DecidableEq C] [SampleableType C]

/-- **The subextractor under a change of tables.** If the tables `e g` embed the tables `g` along
an injective map `ρ` of indices, and the base, the combination of outputs and the indices on
`e g` are those on `g` up to a map `f` of the outputs, then the subextractor on `e g` is the
subextractor on `g` with its output mapped by `f`. -/
theorem subextractor_map (e : (R' → C) → R → C) (ρ : R' → R) (hρ : Function.Injective ρ)
    (f : W' → W) (base : (R → C) → ProbComp (Option W × ℕ))
    (base' : (R' → C) → ProbComp (Option W' × ℕ)) (node : (R → C) → List W → W)
    (node' : (R' → C) → List W' → W')
    (hbase : ∀ g, base (e g) = (fun z => (z.1.map f, z.2)) <$> base' g)
    (hnode : ∀ g ws, node (e g) (ws.map f) = f (node' g ws))
    (hupd : ∀ g r c, e (Function.update g r c) = Function.update (e g) (ρ r) c)
    (happ : ∀ g r, e g (ρ r) = g r) :
    ∀ (n : ℕ) (idx : Fin n → (R → C) → R) (idx' : Fin n → (R' → C) → R') (k : Fin n → ℕ),
      (∀ i g, idx i (e g) = ρ (idx' i g)) → ∀ g,
      subextractor base node n idx k (e g) =
        (fun z => (z.1.map f, z.2)) <$> subextractor base' node' n idx' k g := by
  intro n
  induction n with
  | zero => intro idx idx' k _ g; exact hbase g
  | succ n ih =>
      intro idx idx' k hidx g
      simp only [subextractor]
      rw [subextractorStep_map e ρ hρ f _ _ (fun g => ih _ _ _ (fun i g => hidx i.succ g) g)
        (idx 0) (idx' 0) (hidx 0) hupd happ, Functor.map_map, Functor.map_map]
      congr 1
      funext z
      rcases z with ⟨_ | ws, s⟩ <;> simp [hnode]

end

section

variable [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [SampleableType C]

/-- **Proposition 2, success** (AFK). If every index depends only on at most `Q` entries of the
table and `1 ≤ k i ≤ N`, then `Pr[base succeeds] ≤ (Q + 1)·κ + (1 − κ)·Pr[subextractor succeeds]`
for the knowledge error `κ = 1 − ∏ᵢ (1 − (k i − 1)/N)`. -/
theorem subextractor_success (base : (R → C) → ProbComp (Option W × ℕ))
    (node : (R → C) → List W → W)
    {n : ℕ} (idx : Fin n → (R → C) → R) (k : Fin n → ℕ)
    (hk : ∀ i, 1 ≤ k i ∧ k i ≤ Fintype.card C) (Q : ℕ) (S : (R → C) → Finset R)
    (hS : ∀ j, (S j).card ≤ Q)
    (hidx : ∀ i, ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → idx i j' = idx i j) :
    Pr{let j ← $ᵗ (R → C); let z ← base j}[z.1.isSome] ≤
      (Q + 1) * thresholdError (fun _ : Fin n => C) k +
        (1 - thresholdError (fun _ : Fin n => C) k) *
          Pr{let j ← $ᵗ (R → C); let z ← subextractor base node n idx k j}[z.1.isSome] := by
  induction n with
  | zero => simp [thresholdError, subextractor]
  | succ n ih =>
      have hin := ih (fun i => idx i.succ) (fun i => k i.succ) (fun i => hk i.succ)
        (fun i => hidx i.succ)
      set inner := subextractor base node n (fun i => idx i.succ) (fun i => k i.succ)
      have hstep := subextractorStep_success inner (idx 0) 1 (hk 0).1 Q S hS (hidx 0)
      set step := subextractorStep inner (idx 0) 1 (k 0)
      have hmap :
          Pr{let j ← $ᵗ (R → C); let z ← subextractor base node (n + 1) idx k j}[z.1.isSome] =
            Pr{let j ← $ᵗ (R → C); let z ← step j}[z.1.isSome] := by
        simp only [subextractor, inner, step, Functor.map_map, Option.isSome_map]
      have hcons := thresholdError_cons (fun _ : Fin (n + 1) => C) k (hk 0).1 (hk 0).2
      rw [hmap, hcons]
      exact affine_error_compose_mul (thresholdError_ratio_le_one (hk 0).1 (hk 0).2)
        (thresholdError_le_one _ _) (hin.trans (add_le_add le_rfl (mul_le_mul' le_rfl hstep)))

end

/-- **Proposition 2, cost** (AFK). If every index depends only on at most `Q` entries of the
table and every threshold is positive, the subextractor's expected cost is at most `K` times the
base's plus `Q·(K − 1)`, for `K = ∏ᵢ k i`. An early abort costs one, so this counts runs of the
prover when `base` charges one per run (as `Rewinding.acceptRun` does). -/
theorem subextractor_expectedCalls_le [Fintype R] [DecidableEq R] [DecidableEq C]
    [SampleableType C] (base : (R → C) → ProbComp (Option W × ℕ))
    (node : (R → C) → List W → W) {n : ℕ} (idx : Fin n → (R → C) → R) (k : Fin n → ℕ)
    (hk : ∀ i, 1 ≤ k i) (Q : ℕ) (S : (R → C) → Finset R) (hS : ∀ j, (S j).card ≤ Q)
    (hidx : ∀ i, ∀ j j' : R → C, (∀ r ∈ S j, j' r = j r) → idx i j' = idx i j) :
    expectedCalls ($ᵗ (R → C) >>= subextractor base node n idx k) ≤
      ((∏ i, k i : ℕ) : ℝ≥0∞) * expectedCalls ($ᵗ (R → C) >>= base) +
        Q * ((∏ i, k i) - 1 : ℕ) := by
  induction n with
  | zero => simp [subextractor]
  | succ n ih =>
      have hin := ih (fun i => idx i.succ) (fun i => k i.succ) (fun i => hk i.succ)
        (fun i => hidx i.succ)
      have hstep := subextractorStep_expectedCalls_le
        (subextractor base node n (fun i => idx i.succ) (fun i => k i.succ)) (idx 0) 1
        (hk 0) Q S hS (hidx 0)
      have hmap : expectedCalls ($ᵗ (R → C) >>= subextractor base node (n + 1) idx k) =
          expectedCalls ($ᵗ (R → C) >>= subextractorStep
            (subextractor base node n (fun i => idx i.succ) (fun i => k i.succ)) (idx 0) 1
              (k 0)) := by
        refine expectedCalls_congr_snd ?_
        simp only [subextractor, map_bind, Functor.map_map]
        exact EvalDistEq.refl _
      set K := ∏ i : Fin n, k i.succ
      have hK : 1 ≤ K := Finset.one_le_prod fun i _ => hk i.succ
      have hprod : ∏ i, k i = k 0 * K := Fin.prod_univ_succ k
      have hnat : k 0 * (K - 1) + (k 0 - 1) = k 0 * K - 1 := by
        obtain ⟨a, ha⟩ : ∃ a, k 0 = a + 1 := ⟨k 0 - 1, by have := hk 0; omega⟩
        obtain ⟨b, hb⟩ : ∃ b, K = b + 1 := ⟨K - 1, by omega⟩
        rw [ha, hb]
        simp only [Nat.add_sub_cancel]
        ring_nf
        omega
      rw [hmap, hprod]
      calc _ ≤ (k 0 : ℝ≥0∞) * expectedCalls ($ᵗ (R → C) >>=
              subextractor base node n (fun i => idx i.succ) (fun i => k i.succ)) +
            ((k 0 - 1 : ℕ) : ℝ≥0∞) * Q * ((1 : ℕ) : ℝ≥0∞) := hstep
        _ ≤ (k 0 : ℝ≥0∞) * ((K : ℝ≥0∞) * expectedCalls ($ᵗ (R → C) >>= base) +
              Q * ((K - 1 : ℕ) : ℝ≥0∞)) + ((k 0 - 1 : ℕ) : ℝ≥0∞) * Q * ((1 : ℕ) : ℝ≥0∞) := by
            gcongr
        _ = ((k 0 * K : ℕ) : ℝ≥0∞) * expectedCalls ($ᵗ (R → C) >>= base) +
              Q * ((k 0 * K - 1 : ℕ) : ℝ≥0∞) := by
            rw [← hnat]
            push_cast
            ring

/-! ### Soundness (AFK, Proposition 1) -/

/-- A finite tree with an entry of type `T` at every leaf and every node; a node has a list of
subtrees. -/
inductive TableTree (T : Type) where
  | leaf : T → TableTree T
  | node : T → List (TableTree T) → TableTree T

/-- The table at the root of a tree. -/
@[expose] def TableTree.root {T : Type} : TableTree T → T
  | .leaf t => t
  | .node t _ => t

/-- Apply `f` to every entry of a tree. -/
@[expose] def TableTree.map {T U : Type} (f : T → U) : TableTree T → TableTree U
  | .leaf t => .leaf (f t)
  | .node t ws => .node (f t) (ws.map (TableTree.map f))

/-- Mapping a leaf maps its entry. -/
@[simp] theorem TableTree.map_leaf {T U : Type} (f : T → U) (t : T) :
    (TableTree.leaf t).map f = .leaf (f t) := by
  rw [TableTree.map]

/-- Mapping a node maps its entry and its subtrees. -/
@[simp] theorem TableTree.map_node {T U : Type} (f : T → U) (t : T) (ws : List (TableTree T)) :
    (TableTree.node t ws).map f = .node (f t) (ws.map (TableTree.map f)) := by
  rw [TableTree.map]

/-- The root of a mapped tree is the image of the root. -/
theorem TableTree.root_map {T U : Type} (f : T → U) (t : TableTree T) :
    (t.map f).root = f t.root := by
  cases t <;> simp [TableTree.root]

/-- The children of a node; a leaf has none. -/
@[expose] def TableTree.children {T : Type} : TableTree T → List (TableTree T)
  | .leaf _ => []
  | .node _ ws => ws

/-- Every entry of a tree, the root first. -/
@[expose] def TableTree.entries {T : Type} : TableTree T → List T
  | .leaf t => [t]
  | .node t ws => t :: ws.attach.flatMap fun w => w.1.entries
  termination_by t => sizeOf t
  decreasing_by
    have := List.sizeOf_lt_of_mem w.2
    simp_wf
    omega

/-- The entries of a node: its own, then those of its children. -/
theorem TableTree.mem_entries_node {T : Type} (t s : T) (ws : List (TableTree T)) :
    s ∈ (TableTree.node t ws).entries ↔ s = t ∨ ∃ w ∈ ws, s ∈ w.entries := by
  rw [TableTree.entries]
  simp only [List.mem_cons, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists,
    exists_prop]

/-- One run of a deterministic acceptance test `acc` on the table `j`, of cost `1`: it returns the
leaf `j` if `j` is accepted. -/
@[expose] def acceptRun (acc : (R → C) → Bool) (j : R → C) :
    ProbComp (Option (TableTree (R → C)) × ℕ) :=
  pure (if acc j then some (.leaf j) else none, 1)

section

variable [DecidableEq R]

/-- A `(k 0, …, k (n - 1))`-tree of accepted tables (AFK, Section 6.1): with no rounds, a leaf on
an accepted table; otherwise a node on a table `j` with `k 0` children whose tables differ from
`j` only at `idx 0 j`, have distinct entries there, have index `idx 0 j` themselves, and are
trees for the remaining rounds. It constrains the children of each node for that node's round
only: below a child, the indices of earlier rounds may change. Under a prefix hypothesis on the
indices it gives the indices of the common trunk (`Rewinding.TableTree.Accepting.trunk`). -/
@[expose] def TableTree.Accepting (acc : (R → C) → Bool) :
    (n : ℕ) → (Fin n → (R → C) → R) → (Fin n → ℕ) → TableTree (R → C) → Prop
  | 0, _, _, t => ∃ j, t = .leaf j ∧ acc j = true
  | n + 1, idx, k, t => ∃ j ws, t = .node j ws ∧ ws.length = k 0 ∧
      (ws.map fun w => w.root (idx 0 j)).Nodup ∧
      ∀ w ∈ ws, (∃ c, w.root = Function.update j (idx 0 j) c) ∧ idx 0 w.root = idx 0 j ∧
        Accepting acc n (fun i => idx i.succ) (fun i => k i.succ) w

variable [DecidableEq C] [SampleableType C]

/-- **One subextractor step, soundness.** If every success of `child` on a table `t` is an output
with root `t` satisfying `P`, every success of the step on `j` is a list of `k` such outputs on
tables that differ from `j` only at `i = idx j`, with distinct entries at `i` and index `i`. -/
theorem subextractorStep_sound (child : (R → C) → ProbComp (Option W × ℕ))
    (idx : (R → C) → R) (γ : ℕ) {k : ℕ} (hk : 1 ≤ k) (root : W → R → C) (P : W → Prop)
    (hchild : ∀ t, ∀ z ∈ support (child t), ∀ w, z.1 = some w → root w = t ∧ P w)
    (j : R → C) : ∀ z ∈ support (subextractorStep child idx γ k j), ∀ ws, z.1 = some ws →
      ws.length = k ∧ (ws.map fun w => root w (idx j)).Nodup ∧
        ∀ w ∈ ws, (∃ c, root w = Function.update j (idx j) c) ∧ idx (root w) = idx j ∧ P w := by
  intro z hz ws hws
  unfold subextractorStep at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨⟨_ | w₀, s⟩, h₀, hz⟩ := hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz
    simp [hz] at hws
  dsimp only at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨⟨vs, s'⟩, hc, hz⟩ := hz
  simp only [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  split_ifs at hws with hlen
  · cases hws
    obtain ⟨hr₀, hP₀⟩ := hchild j _ h₀ w₀ rfl
    let pool := (challengePool C).erase (j (idx j))
    have hpool : pool.Nodup := (nodup_challengePool C).erase _
    let ch := chargedChild fun c => stepChild child idx γ (Function.update j (idx j) c) (idx j)
    have hch : ∀ c s w s', (some w, s') ∈ support ((ch c).run s) →
        root w (idx j) = c ∧ ((∃ c, root w = Function.update j (idx j) c) ∧
          idx (root w) = idx j ∧ P w) := by
      intro c s w s' h
      simp only [ch, chargedChild, StateT.run_mk, support_map, Set.mem_image] at h
      obtain ⟨y, hy, hyw⟩ := h
      simp only [Prod.mk.injEq] at hyw
      unfold stepChild at hy
      split_ifs at hy with hi
      · obtain ⟨hr, hP⟩ := hchild _ y hy w hyw.1
        rw [hr]
        exact ⟨by simp, ⟨c, rfl⟩, hi, hP⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hy
        simp [hy] at hyw
    obtain ⟨hnd, hmem⟩ := sound_collectChildren_run _ ch (fun w => root w (idx j)) _ hch _
      (k - 1) pool rfl hpool _ _ _ hc
    refine ⟨by simp only [List.length_cons, hlen]; omega, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨fun hm => ?_, hnd⟩
      obtain ⟨v, hv, hve⟩ := List.mem_map.1 hm
      have hkey := (hmem v hv).1
      rw [hve] at hkey
      simp only [hr₀] at hkey
      exact ((nodup_challengePool C).mem_erase_iff.1 hkey).1 rfl
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨⟨j (idx j), by rw [hr₀, Function.update_eq_self]⟩, by rw [hr₀], hP₀⟩
      · exact (hmem w hw).2

/-- **The table-level part of AFK, Proposition 1.** Every success of the subextractor run with one
acceptance test per table on `j` is a `(k 0, …, k (n - 1))`-tree of accepted tables with root
`j`. -/
theorem subextractor_sound (acc : (R → C) → Bool) {n : ℕ} (idx : Fin n → (R → C) → R)
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i) (j : R → C) :
    ∀ z ∈ support (subextractor (acceptRun acc) TableTree.node n idx k j), ∀ t, z.1 = some t →
      t.root = j ∧ TableTree.Accepting acc n idx k t := by
  induction n generalizing j with
  | zero =>
      intro z hz t ht
      simp only [subextractor, acceptRun, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      split_ifs at ht with h
      cases ht
      exact ⟨rfl, by rw [TableTree.Accepting]; exact ⟨j, rfl, h⟩⟩
  | succ n ih =>
      intro z hz t ht
      simp only [subextractor, support_map, Set.mem_image] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.1 ht
      obtain ⟨hlen, hnd, hmem⟩ := subextractorStep_sound _ (idx 0) 1 (hk 0) TableTree.root
        (TableTree.Accepting acc n (fun i => idx i.succ) (fun i => k i.succ))
        (fun t => ih (fun i => idx i.succ) (fun i => k i.succ) (fun i => hk i.succ) t) j z' hz'
        ws hws
      exact ⟨rfl, by rw [TableTree.Accepting]; exact ⟨j, ws, rfl, hlen, hnd, hmem⟩⟩

/-- The indices of the common trunk of AFK, Proposition 1: every table of the tree has the root's
index of round `0`, and the subtree of every child has them for the remaining rounds. So every
table below a node has the node's indices of its own round and of all earlier rounds. The trunk of
Proposition 1 also fixes the earlier challenges; that part is not stated here. -/
@[expose] def TableTree.Trunk : (n : ℕ) → (Fin n → (R → C) → R) → TableTree (R → C) → Prop
  | 0, _, _ => True
  | n + 1, idx, t => (∀ s ∈ t.entries, idx 0 s = idx 0 t.root) ∧
      ∀ w ∈ t.children, Trunk n (fun i => idx i.succ) w

omit [DecidableEq C] [SampleableType C] in
/-- **The indices of the common trunk of AFK, Proposition 1.** If the index of every round is
determined by the index of every later round (as Fiat–Shamir indices `(a₁, …, aₘ)` are prefixes of
one another), a `(k 0, …, k (n - 1))`-tree of accepted tables has the indices of the common trunk
(`TableTree.Trunk`). -/
theorem TableTree.Accepting.trunk (acc : (R → C) → Bool) {n : ℕ} (idx : Fin n → (R → C) → R)
    (k : Fin n → ℕ)
    (hprefix : ∀ i m : Fin n, i < m → ∀ t t' : R → C, idx m t = idx m t' → idx i t = idx i t')
    (t : TableTree (R → C)) (h : TableTree.Accepting acc n idx k t) : TableTree.Trunk n idx t := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
      rw [TableTree.Accepting] at h
      obtain ⟨j, ws, rfl, -, -, hws⟩ := h
      have hsub : ∀ w ∈ ws, TableTree.Trunk n (fun i => idx i.succ) w := fun w hw =>
        ih (fun i => idx i.succ) (fun i => k i.succ)
          (fun i m him t t' h => hprefix i.succ m.succ (Fin.succ_lt_succ_iff.2 him) t t' h) w
          (hws w hw).2.2
      refine ⟨fun s hs => ?_, fun w hw => hsub w hw⟩
      rcases (TableTree.mem_entries_node j s ws).1 hs with rfl | ⟨w, hw, hs⟩
      · rfl
      · obtain ⟨-, hidx, hacc⟩ := hws w hw
        change idx 0 s = idx 0 j
        rw [← hidx]
        cases n with
        | zero =>
            rw [TableTree.Accepting] at hacc
            obtain ⟨j', rfl, -⟩ := hacc
            simp only [TableTree.entries, List.mem_singleton] at hs
            rw [hs]
            rfl
        | succ n =>
            exact hprefix 0 1 Fin.zero_lt_one s w.root ((hsub w hw).1 s hs)

/-- **AFK, Proposition 1, for the indices.** Under the prefix hypothesis on the indices, every
success of the subextractor on `j` is a `(k 0, …, k (n - 1))`-tree of accepted tables with root
`j` and the indices of the common trunk (`TableTree.Trunk`). -/
theorem subextractor_sound_trunk (acc : (R → C) → Bool) {n : ℕ} (idx : Fin n → (R → C) → R)
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hprefix : ∀ i m : Fin n, i < m → ∀ t t' : R → C, idx m t = idx m t' → idx i t = idx i t')
    (j : R → C) :
    ∀ z ∈ support (subextractor (acceptRun acc) TableTree.node n idx k j), ∀ t, z.1 = some t →
      t.root = j ∧ TableTree.Accepting acc n idx k t ∧ TableTree.Trunk n idx t := by
  intro z hz t ht
  obtain ⟨hroot, hacc⟩ := subextractor_sound acc idx k hk j z hz t ht
  exact ⟨hroot, hacc, TableTree.Accepting.trunk acc idx k hprefix t hacc⟩

end

end Rewinding
