/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.Collision
public import VCVio.CryptoFoundations.GroupModel.Cost
public import VCVio.CryptoFoundations.GroupModel.Instances
public import VCVio.OracleComp.Constructions.SampleableType.SchwartzZippel
public import VCVio.EvalDist.MeasureTVDist.Bind
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.List.GetD

/-!
# Polynomial group models: degree invariants and the master bound

Equality under evaluation at a hidden point is compared with exact polynomial equality.
Zero defaults for out-of-range handles are included in the collision event.

The master bound T3, `measureETVDist_runGen_symbolic_le`, is Shoup's generic-group argument:
the run that compares evaluations at the hidden point agrees with the run that compares
polynomials until two distinct entries, or an entry and zero, evaluate equally, and each such
pair has a nonzero difference of bounded degree. The root probability is a hypothesis;
Schwartz–Zippel supplies it for uniform points in `measureETVDist_runGen_symbolic_uniform_le`.
Scalars form a commutative ring; only the Schwartz–Zippel specialization needs a domain.

The sorted master bound T3ₛ holds for every signature whose degree bounds are closed under its
structure maps (`Sig.DegreeClosed`), with one root bound for each sort.
`measureETVDist_runGen_symbolic_le_of_support` takes a bound on the sorted collision sum of every
reachable exact output, and `measureETVDist_runGen_symbolic_le_of_target` derives one from
per-sort append budgets. T3 is the case of independent sorts with one total budget. The event
forms are `prEvent_runGen_symbolic_le_add_of_support`, `prEvent_runGen_symbolic_le_add_of_target`
and `prEvent_runGen_symbolic_le_add`.

The computational master theorem T8, `prEvent_runGen_symbolic_le_add_of_polynomial`, bounds a
success event that forces a nonzero bounded-degree output polynomial to vanish at the hidden
point: the collision bound plus one root bound for that polynomial.

## References

* V. Shoup, *Lower Bounds for Discrete Logarithms and Related Problems*, EUROCRYPT 1997.
* J. T. Schwartz, *Fast probabilistic algorithms for verification of polynomial identities*,
  J. ACM 27 (1980).
* R. Zippel, *Probabilistic algorithms for sparse polynomials*, EUROSAM 1979.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace GroupModel

variable {F S ι : Type}

/-! ## Degree invariants -/

/-- The degree bounds are preserved by every linear and bilinear structure map. -/
@[expose] def Sig.DegreeClosed (σ : Sig S) (D : S → ℕ) : Prop :=
  (∀ o, D (σ.lsrc o) ≤ D (σ.ltgt o)) ∧
    (∀ o, D (σ.src₁ o) + D (σ.src₂ o) ≤ D (σ.tgt o))

/-- Independent sorts allow every choice of degree bounds. -/
theorem degreeClosed_discreteSig (D : S → ℕ) : (discreteSig S).DegreeClosed D :=
  ⟨fun o => o.elim, fun o => o.elim⟩

/-- Type 3 degree bounds are closed exactly when the target bound is at least the sum of the
source bounds. -/
theorem pairingSig_degreeClosed_iff (D : PSort → ℕ) :
    pairingSig.DegreeClosed D ↔ D .g₁ + D .g₂ ≤ D .gₜ :=
  ⟨fun h => h.2 (), fun h => ⟨fun o => o.elim, fun _ => h⟩⟩

/-- Raising a target bound to the sum of the source bounds closes Type 3 degree bounds. By
`pairingSig_degreeClosed_iff`, `max dₜ (d₁ + d₂)` is the least closed target bound above `dₜ`. -/
theorem degreeClosed_pairingSig (d₁ d₂ dₜ : ℕ) :
    pairingSig.DegreeClosed (fun | .g₁ => d₁ | .g₂ => d₂ | .gₜ => max dₜ (d₁ + d₂)) :=
  (pairingSig_degreeClosed_iff _).2 (Nat.le_max_right _ _)

/-- Every polynomial stored in the table has total degree at most `D s` in sort `s`. -/
@[expose] def DegreeLE [CommSemiring F] (D : S → ℕ) (tbl : Tbl (fun _ : S => MvPolynomial ι F)) :
    Prop := ∀ s p, p ∈ tbl s → p.totalDegree ≤ D s

private theorem lookup_mem {A : Type} [Zero A] (tbl : Tbl (fun _ : S => A)) (s : S) (a : Handle) :
    lookup tbl s a ∈ tbl s ++ [0] := by
  grind [lookup]

/-- Reading a degree-bounded table, including the zero default, preserves the bound. -/
theorem DegreeLE.lookup [CommSemiring F] {D : S → ℕ} {tbl : Tbl (fun _ : S => MvPolynomial ι F)}
    (h : DegreeLE D tbl) (s : S) (a : Handle) : (lookup tbl s a).totalDegree ≤ D s := by
  obtain hm | hm := List.mem_append.mp (lookup_mem tbl s a)
  · exact h s _ hm
  · simp [List.mem_singleton.mp hm]

private theorem degreeLE_append [CommSemiring F] [DecidableEq S] {D : S → ℕ}
    {tbl : Tbl (fun _ : S => MvPolynomial ι F)} (h : DegreeLE D tbl)
    (s : S) (p : MvPolynomial ι F) (hp : p.totalDegree ≤ D s) : DegreeLE D (append tbl s p) := by
  intro t v hv
  rw [append, Function.update_apply] at hv
  grind [DegreeLE]

/-- One symbolic group query preserves the degree bound, for any observation. -/
theorem impl_degreeLE [CommSemiring F] [DecidableEq S]
    {σ : Sig S} {D : S → ℕ} (hD : σ.DegreeClosed D)
    {U : S → Type} [∀ s, DecidableEq (U s)]
    (obs : (s : S) → MvPolynomial ι F → U s) (t : Query F σ)
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (htbl : DegreeLE D tbl)
    (z : spec F σ t × Tbl (fun _ : S => MvPolynomial ι F))
    (hz : z ∈ support ((impl (symbolic F σ ι) obs ProbComp t).run tbl)) :
    DegreeLE D z.2 := by
  cases t <;> obtain rfl := (mem_support_pure_iff _ _).mp hz
  case add s a b => exact degreeLE_append htbl s _ ((MvPolynomial.totalDegree_add _ _).trans
    (max_le (htbl.lookup s a) (htbl.lookup s b)))
  case smul s c a => exact degreeLE_append htbl s _ ((MvPolynomial.totalDegree_smul_le c _).trans
    (htbl.lookup s a))
  case eq => exact htbl
  case lin o a => exact degreeLE_append htbl _ _ (by
    simpa only [symbolic_lin_apply] using (htbl.lookup _ a).trans (hD.1 o))
  case bil o a b => exact degreeLE_append htbl _ _ (by
    simpa only [symbolic_bil_apply] using (MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add (htbl.lookup _ a) (htbl.lookup _ b)).trans (hD.2 o)))

/-- Every reachable table of a symbolic generic run has the initial degree bound. -/
theorem runGen_degreeLE [CommSemiring F] [DecidableEq S]
    {σ : Sig S} {D : S → ℕ} (hD : σ.DegreeClosed D)
    {U : S → Type} [∀ s, DecidableEq (U s)]
    (obs : (s : S) → MvPolynomial ι F → U s) {α : Type}
    (oa : OracleComp (genSpec F σ) α)
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (htbl : DegreeLE D tbl)
    (z : α × Tbl (fun _ : S => MvPolynomial ι F))
    (hz : z ∈ support (runGen (symbolic F σ ι) obs oa tbl)) :
    DegreeLE D z.2 := by
  refine simulateQ_run_preserves_inv_of_query _ (DegreeLE D) ?_ oa tbl htbl z hz
  rintro (t | t) tbl htbl w hw
  · exact impl_degreeLE hD obs t tbl htbl w hw
  · exact (preservesTbl_coins t tbl w hw).symm ▸ htbl

/-! ## Collisions in the final table -/

/-- A table collision includes distinct entries or the zero default in one sort. -/
@[expose] def TableCollision {A B : Type} [Zero A] (obs : S → A → B) (tbl : Tbl (fun _ : S => A)) :
    Prop :=
  ∃ s p, p ∈ tbl s ++ [0] ∧ ∃ q, q ∈ tbl s ++ [0] ∧ p ≠ q ∧ obs s p = obs s q

private theorem tableCollision_mono {A B : Type} [Zero A] {obs : S → A → B}
    {tbl tbl' : Tbl (fun _ : S => A)} (hp : ∀ s, tbl s <+: tbl' s)
    (h : TableCollision obs tbl) : TableCollision obs tbl' := by
  obtain ⟨s, p, hp', q, hq, hne, he⟩ := h
  have hs : tbl s ++ [0] ⊆ tbl' s ++ [0] := ((hp s).sublist.append_right [0]).subset
  exact ⟨s, p, hs hp', q, hs hq, hne, he⟩

private theorem isCollision_tableCollision {A B : Type} [Zero A] {σ : Sig S}
    {K : Type} {obs : S → A → B} {tbl : Tbl (fun _ : S => A)} {t : Query K σ}
    (h : IsCollision obs tbl t) : TableCollision obs tbl := by
  match t, h with
  | .eq s a b, h => exact ⟨s, _, lookup_mem tbl s a, _, lookup_mem tbl s b, h⟩

private theorem runFlag_tableCollision {K A B : Type} [CommSemiring K] [DecidableEq S]
    [AddCommMonoid A] [Module K A] [DecidableEq A] [DecidableEq B] {σ : Sig S}
    (M : Model K σ (fun _ => A)) (obs : S → A → B) {α : Type}
    (oa : OracleComp (genSpec K σ) α) (st : Tbl (fun _ : S => A) × Bool)
    (hst : st.2 = true → TableCollision obs st.1)
    (z : α × Tbl (fun _ : S => A) × Bool)
    (hz : z ∈ support (runFlag M obs (fun _ => id)
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Tbl (fun _ : S => A)) ProbComp))
      oa st)) : z.2.2 = true → TableCollision obs z.2.1 := by
  refine simulateQ_run_preserves_inv_of_query _
    (fun st => st.2 = true → TableCollision obs st.1) ?_ oa st hst z hz
  rintro (t | t) st hst w hw hb
  · rw [QueryImpl.add_apply_inl, flagHandler, QueryImpl.mem_support_extendState_run_iff] at hw
    rw [hw.2, Bool.or_eq_true, decide_eq_true_iff] at hb
    exact tableCollision_mono (impl_prefix M _ t st.1 _ hw.1)
      (hb.elim hst isCollision_tableCollision)
  · rw [QueryImpl.add_apply_inr, liftGameFlag, QueryImpl.mem_support_extendState_run_iff] at hw
    rw [show w.2.1 = st.1 from preservesTbl_coins t st.1 _ hw.1]
    exact hst (hw.2 ▸ hb)

/-- A collision during exact comparison implies a collision among final entries and zero.
This bound includes equality queries whose handles are out of range. -/
theorem collisionProbGen_le_tableCollision {K A B : Type} [CommSemiring K] [DecidableEq S]
    [AddCommMonoid A] [Module K A] [DecidableEq A] [DecidableEq B] {σ : Sig S}
    (M : Model K σ (fun _ => A)) (obs : S → A → B) {α : Type}
    (oa : OracleComp (genSpec K σ) α) (tbl : Tbl (fun _ : S => A)) :
    collisionProbGen M obs oa tbl ≤
      Pr{let z ← runGen M (fun _ => id) oa tbl}[TableCollision obs z.2] := by
  rw [runGen, ← runFlag_project M obs (fun _ => id) _ oa (tbl, false), Functor.map_map]
  exact prEvent_mono_of_support _ _ _ (runFlag_tableCollision M obs oa (tbl, false) (by simp))

/-! ## Counting polynomial collisions -/

private def ListCollision [CommSemiring F] (ps : List (MvPolynomial ι F)) (x : ι → F) :
    Prop := ∃ p ∈ ps, ∃ q ∈ ps, p ≠ q ∧ MvPolynomial.eval x p = MvPolynomial.eval x q

private theorem pair_collision_le [CommRing F] (xs : ProbComp (ι → F)) {d : ℕ} {ε : ℝ≥0∞}
    (hε : ∀ f : MvPolynomial ι F, f ≠ 0 → f.totalDegree ≤ d →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε)
    (p q : MvPolynomial ι F) (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    Pr{let x ← xs}[p ≠ q ∧ MvPolynomial.eval x p = MvPolynomial.eval x q] ≤ ε := by
  by_cases h : p = q
  · simp [h]
  · refine (prEvent_mono xs _ (fun x => MvPolynomial.eval x (p - q) = 0) fun x hx => ?_).trans
      (hε (p - q) (sub_ne_zero.mpr h)
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le hp hq)))
    rw [map_sub, hx.2, sub_self]

private theorem list_collision_le [CommRing F] (xs : ProbComp (ι → F)) {d : ℕ} {ε : ℝ≥0∞}
    (hε : ∀ f : MvPolynomial ι F, f ≠ 0 → f.totalDegree ≤ d →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε)
    (ps : List (MvPolynomial ι F)) (hd : ∀ p ∈ ps, p.totalDegree ≤ d) :
    Pr{let x ← xs}[ListCollision ps x] ≤ (ps.length.choose 2 : ℝ≥0∞) * ε := by
  classical
  induction ps with
  | nil => simp [prEvent_eq_zero_of_forall_not, ListCollision]
  | cons p ps ih =>
    have hu : Pr{let x ← xs}[∃ q ∈ ps, p ≠ q ∧
        MvPolynomial.eval x p = MvPolynomial.eval x q] ≤ (ps.length : ℝ≥0∞) * ε := by
      have h := prEvent_exists_finset_le_card_mul ps.toFinset xs
        (fun q x => p ≠ q ∧ MvPolynomial.eval x p = MvPolynomial.eval x q)
        (fun q hq => pair_collision_le xs hε p q (hd p (by simp))
          (hd q (List.mem_cons_of_mem p (List.mem_toFinset.mp hq))))
      simp only [List.mem_toFinset] at h
      grw [h, List.toFinset_card_le]
    have hm : Pr{let x ← xs}[ListCollision (p :: ps) x] ≤
        Pr{let x ← xs}[(∃ q ∈ ps, p ≠ q ∧
          MvPolynomial.eval x p = MvPolynomial.eval x q) ∨ ListCollision ps x] := by
      apply prEvent_mono
      rintro x ⟨a, ha, b, hb, hn, he⟩
      grind [ListCollision]
    rw [List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_mul]
    exact (hm.trans (prEvent_or_le xs _ _)).trans
      (add_le_add hu (ih fun q hq => hd q (List.mem_cons_of_mem p hq)))

/-- A root bound for each sort controls collisions among its entries and its zero default. -/
theorem tableCollision_prob_le [CommRing F] [Fintype S]
    (xs : ProbComp (ι → F)) {D : S → ℕ} {ε : S → ℝ≥0∞}
    (hε : ∀ s (f : MvPolynomial ι F), f ≠ 0 → f.totalDegree ≤ D s →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε s)
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (hd : DegreeLE D tbl) :
    Pr{let x ← xs}[TableCollision (fun _ p => MvPolynomial.eval x p) tbl] ≤
      ∑ s, (((tbl s).length + 1).choose 2 : ℝ≥0∞) * ε s := by
  refine (prEvent_exists_le xs (fun s x => ListCollision (tbl s ++ [0]) x)).trans
    (Finset.sum_le_sum fun s _ => ?_)
  have h := list_collision_le xs (hε s) (tbl s ++ [0]) (by simpa [or_imp, forall_and] using hd s)
  simpa only [List.length_append, List.length_singleton] using h

private theorem sum_choose_succ_le (m : S → ℕ) (t : Finset S) :
    ∑ s ∈ t, (m s + 1).choose 2 ≤ ((∑ s ∈ t, m s) + 1).choose 2 := by
  refine Finset.le_sum_of_subadditive (N := ℕᵒᵈ) (fun k => .toDual ((k + 1).choose 2)) le_rfl
    (fun a b => ?_) t m
  change (a + 1).choose 2 + (b + 1).choose 2 ≤ (a + b + 1).choose 2
  induction b with
  | zero => simp
  | succ b ih => grind [Nat.choose_succ_succ', Nat.choose_one_right]

/-! ## Joint total variation and event bounds -/

/-- **T3ₛ.** A bound on the sorted collision sum of every exact output bounds joint total
variation, including the hidden point and the full output table. -/
theorem measureETVDist_runGen_symbolic_le_of_support [CommRing F] [DecidableEq F] [DecidableEq ι]
    [Fintype S] [DecidableEq S] {α : Type} {σ : Sig S}
    [MeasurableSpace ((ι → F) × (α × Tbl (fun _ : S => MvPolynomial ι F)))]
    (xs : ProbComp (ι → F)) {D : S → ℕ} {ε : S → ℝ≥0∞} {B : ℝ≥0∞}
    (hD : σ.DegreeClosed D)
    (hε : ∀ s (f : MvPolynomial ι F), f ≠ 0 → f.totalDegree ≤ D s →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε s)
    (oa : OracleComp (genSpec F σ) α)
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (hd : DegreeLE D tbl)
    (hB : ∀ z ∈ support (runGen (symbolic F σ ι) (fun _ => id) oa tbl),
      ∑ s, (((z.2 s).length + 1).choose 2 : ℝ≥0∞) * ε s ≤ B) :
    measureETVDist
      (do let x ← xs
          let z ← runGen (symbolic F σ ι) (fun _ p => MvPolynomial.eval x p) oa tbl
          pure (x, z))
      (do let x ← xs
          let z ← runGen (symbolic F σ ι) (fun _ => id) oa tbl
          pure (x, z)) ≤
      B := by
  let : MeasurableSpace (ι → F) := ⊤
  let : MeasurableSpace (α × Tbl (fun _ : S => MvPolynomial ι F)) := ⊤
  simp only [bind_pure_comp]
  refine (measureETVDist_bind_bind_le_lintegral xs _ _ .of_discrete .of_discrete _
    (.of_forall fun x => (measureETVDist_map_le _ _ _ .of_discrete).trans
      ((measureETVDist_runGen_le_collisionProbGen _ _ oa tbl).trans
        (collisionProbGen_le_tableCollision _ _ oa tbl)))).trans ?_
  rw [← prEvent_bind_bind_eq_lintegral_of_discrete xs
    (fun _ => runGen (symbolic F σ ι) (fun _ => id) oa tbl)
    (fun x z => TableCollision (fun _ p => MvPolynomial.eval x p) z.2), prEvent_bind_map_swap]
  exact prEvent_bind_le_of_support fun z hz =>
    (tableCollision_prob_le xs hε z.2 (runGen_degreeLE hD _ oa tbl hd z hz)).trans (hB z hz)

/-- Per-sort append budgets bound the sorted collision sum of every reachable exact output. -/
private theorem sum_choose_mul_le_of_target [CommRing F] [DecidableEq F] [DecidableEq ι]
    [Fintype S] [DecidableEq S] {α : Type} {σ : Sig S} {n : S → ℕ} (ε : S → ℝ≥0∞)
    (oa : OracleComp (genSpec F σ) α) (hn : ∀ s, IsQueryBoundP oa (appendsTo s) (n s))
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (z : α × Tbl (fun _ : S => MvPolynomial ι F))
    (hz : z ∈ support (runGen (symbolic F σ ι) (fun _ => id) oa tbl)) :
    ∑ s, (((z.2 s).length + 1).choose 2 : ℝ≥0∞) * ε s ≤
      ∑ s, (((tbl s).length + n s + 1).choose 2 : ℝ≥0∞) * ε s := by
  gcongr with s
  exact runGen_length_le_of_target _ _ s (hn s) tbl z hz

/-- **T3ₛ.** Per-sort operation budgets bound joint total variation with the hidden point
and the full output table. -/
theorem measureETVDist_runGen_symbolic_le_of_target [CommRing F] [DecidableEq F] [DecidableEq ι]
    [Fintype S] [DecidableEq S] {α : Type} {σ : Sig S}
    [MeasurableSpace ((ι → F) × (α × Tbl (fun _ : S => MvPolynomial ι F)))]
    (xs : ProbComp (ι → F)) {D : S → ℕ} {ε : S → ℝ≥0∞} {n : S → ℕ}
    (hD : σ.DegreeClosed D)
    (hε : ∀ s (f : MvPolynomial ι F), f ≠ 0 → f.totalDegree ≤ D s →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε s)
    (oa : OracleComp (genSpec F σ) α)
    (hn : ∀ s, IsQueryBoundP oa (appendsTo s) (n s))
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (hd : DegreeLE D tbl) :
    measureETVDist
      (do let x ← xs
          let z ← runGen (symbolic F σ ι) (fun _ p => MvPolynomial.eval x p) oa tbl
          pure (x, z))
      (do let x ← xs
          let z ← runGen (symbolic F σ ι) (fun _ => id) oa tbl
          pure (x, z)) ≤
      ∑ s, (((tbl s).length + n s + 1).choose 2 : ℝ≥0∞) * ε s :=
  measureETVDist_runGen_symbolic_le_of_support xs hD hε oa tbl hd
    (sum_choose_mul_le_of_target ε oa hn tbl)

/-- One total operation budget at independent sorts bounds the sorted collision sum of every
reachable exact output with one root bound. -/
private theorem sum_choose_mul_le_of_total [CommRing F] [DecidableEq F] [DecidableEq ι]
    [Fintype S] [DecidableEq S] {α : Type} {q : ℕ} (ε : ℝ≥0∞)
    (oa : OracleComp (genSpec F (discreteSig S)) α)
    (hq : IsQueryBoundP oa (fun i => isGroupOp i = true) q)
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (z : α × Tbl (fun _ : S => MvPolynomial ι F))
    (hz : z ∈ support (runGen (symbolic F (discreteSig S) ι) (fun _ => id) oa tbl)) :
    ∑ s, (((z.2 s).length + 1).choose 2 : ℝ≥0∞) * ε ≤
      (((∑ s, (tbl s).length) + q + 1).choose 2 : ℝ≥0∞) * ε := by
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  grw [sum_choose_succ_le (fun s => (z.2 s).length) Finset.univ,
    runGen_sum_length_le _ _ hq tbl z hz]

/-- **T3, the master bound** (Shoup 1997). Evaluated and exact equality differ in total
variation by at most `choose (initial size + operation budget + 1) 2 * ε`, jointly with the hidden
point and full output/table pair. The joint output may carry any measurable space; the proof uses
local discrete spaces on the point and intermediate table outputs. -/
theorem measureETVDist_runGen_symbolic_le [CommRing F] [DecidableEq F] [DecidableEq ι]
    [Fintype S] [DecidableEq S] {α : Type}
    [MeasurableSpace ((ι → F) × (α × Tbl (fun _ : S => MvPolynomial ι F)))]
    (xs : ProbComp (ι → F)) {d q : ℕ} {ε : ℝ≥0∞}
    (hε : ∀ f : MvPolynomial ι F, f ≠ 0 → f.totalDegree ≤ d →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε)
    (oa : OracleComp (genSpec F (discreteSig S)) α)
    (hq : IsQueryBoundP oa (fun i => isGroupOp i = true) q)
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (hd : DegreeLE (fun _ => d) tbl) :
    measureETVDist
      (do let x ← xs
          let z ← runGen (symbolic F (discreteSig S) ι) (fun _ p => MvPolynomial.eval x p) oa tbl
          pure (x, z))
      (do let x ← xs
          let z ← runGen (symbolic F (discreteSig S) ι) (fun _ => id) oa tbl
          pure (x, z)) ≤
      (((∑ s, (tbl s).length) + q + 1).choose 2 : ℝ≥0∞) * ε :=
  measureETVDist_runGen_symbolic_le_of_support xs (degreeClosed_discreteSig _)
    (fun _ => hε) oa tbl hd (sum_choose_mul_le_of_total ε oa hq tbl)

/-- Event form of T3ₛ over reachable outputs: if the sorted collision sum of every reachable
exact output is at most `B`, then every measurable event on the hidden point and the full run
output has evaluated and exact probabilities within `B` of each other, in both directions. -/
theorem prEvent_runGen_symbolic_le_add_of_support [CommRing F] [DecidableEq F] [DecidableEq ι]
    [Fintype S] [DecidableEq S] {α : Type} {σ : Sig S}
    [MeasurableSpace ((ι → F) × (α × Tbl (fun _ : S => MvPolynomial ι F)))]
    (xs : ProbComp (ι → F)) {D : S → ℕ} {ε : S → ℝ≥0∞} {B : ℝ≥0∞}
    (hD : σ.DegreeClosed D)
    (hε : ∀ s (f : MvPolynomial ι F), f ≠ 0 → f.totalDegree ≤ D s →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε s)
    (oa : OracleComp (genSpec F σ) α)
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (hd : DegreeLE D tbl)
    (hB : ∀ z ∈ support (runGen (symbolic F σ ι) (fun _ => id) oa tbl),
      ∑ s, (((z.2 s).length + 1).choose 2 : ℝ≥0∞) * ε s ≤ B)
    (E : Set ((ι → F) × (α × Tbl (fun _ : S => MvPolynomial ι F))))
    (hE : MeasurableSet E) :
    (Pr{let x ← xs; let z ← (runGen (symbolic F σ ι)
          (fun _ p => MvPolynomial.eval x p) oa tbl)}[
          (x, z) ∈ E] ≤
      Pr{let x ← xs; let z ← (runGen (symbolic F σ ι)
          (fun _ => id) oa tbl)}[(x, z) ∈ E] +
      B) ∧
    (Pr{let x ← xs; let z ← (runGen (symbolic F σ ι)
          (fun _ => id) oa tbl)}[(x, z) ∈ E] ≤
      Pr{let x ← xs; let z ← (runGen (symbolic F σ ι)
          (fun _ p => MvPolynomial.eval x p) oa tbl)}[
          (x, z) ∈ E] +
      B) := by
  have h := measureETVDist_runGen_symbolic_le_of_support xs hD hε oa tbl hd hB
  have h' := h
  rw [measureETVDist_comm] at h'
  simpa only [map_bind, map_pure, bind_pure_comp, Functor.map_map, Function.comp_def] using
    And.intro ((prEvent_le_prEvent_add_measureETVDist _ _ (· ∈ E) hE.mem).trans
        (add_le_add_right h _))
      ((prEvent_le_prEvent_add_measureETVDist _ _ (· ∈ E) hE.mem).trans (add_le_add_right h' _))

/-- Event form of T3ₛ with per-sort budgets: with at most `n s` appends to each sort `s`, every
measurable event on the hidden point and the full run output has evaluated and exact
probabilities within `∑ s, choose (initial size of s + n s + 1) 2 * ε s` of each other, in both
directions. -/
theorem prEvent_runGen_symbolic_le_add_of_target [CommRing F] [DecidableEq F] [DecidableEq ι]
    [Fintype S] [DecidableEq S] {α : Type} {σ : Sig S}
    [MeasurableSpace ((ι → F) × (α × Tbl (fun _ : S => MvPolynomial ι F)))]
    (xs : ProbComp (ι → F)) {D : S → ℕ} {ε : S → ℝ≥0∞} {n : S → ℕ}
    (hD : σ.DegreeClosed D)
    (hε : ∀ s (f : MvPolynomial ι F), f ≠ 0 → f.totalDegree ≤ D s →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε s)
    (oa : OracleComp (genSpec F σ) α)
    (hn : ∀ s, IsQueryBoundP oa (appendsTo s) (n s))
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (hd : DegreeLE D tbl)
    (E : Set ((ι → F) × (α × Tbl (fun _ : S => MvPolynomial ι F))))
    (hE : MeasurableSet E) :
    (Pr{let x ← xs; let z ← (runGen (symbolic F σ ι)
          (fun _ p => MvPolynomial.eval x p) oa tbl)}[
          (x, z) ∈ E] ≤
      Pr{let x ← xs; let z ← (runGen (symbolic F σ ι)
          (fun _ => id) oa tbl)}[(x, z) ∈ E] +
      (∑ s, (((tbl s).length + n s + 1).choose 2 : ℝ≥0∞) * ε s)) ∧
    (Pr{let x ← xs; let z ← (runGen (symbolic F σ ι)
          (fun _ => id) oa tbl)}[(x, z) ∈ E] ≤
      Pr{let x ← xs; let z ← (runGen (symbolic F σ ι)
          (fun _ p => MvPolynomial.eval x p) oa tbl)}[
          (x, z) ∈ E] +
      (∑ s, (((tbl s).length + n s + 1).choose 2 : ℝ≥0∞) * ε s)) :=
  prEvent_runGen_symbolic_le_add_of_support xs hD hε oa tbl hd
    (sum_choose_mul_le_of_target ε oa hn tbl) E hE

/-- Event form of T3 at independent sorts with one total budget: with at most `q` group
operations, every measurable event on the hidden point and the full run output has evaluated and
exact probabilities within `choose (initial size + q + 1) 2 * ε` of each other, in both
directions. -/
theorem prEvent_runGen_symbolic_le_add [CommRing F] [DecidableEq F] [DecidableEq ι]
    [Fintype S] [DecidableEq S] {α : Type}
    [MeasurableSpace ((ι → F) × (α × Tbl (fun _ : S => MvPolynomial ι F)))]
    (xs : ProbComp (ι → F)) {d q : ℕ} {ε : ℝ≥0∞}
    (hε : ∀ f : MvPolynomial ι F, f ≠ 0 → f.totalDegree ≤ d →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε)
    (oa : OracleComp (genSpec F (discreteSig S)) α)
    (hq : IsQueryBoundP oa (fun i => isGroupOp i = true) q)
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (hd : DegreeLE (fun _ => d) tbl)
    (E : Set ((ι → F) × (α × Tbl (fun _ : S => MvPolynomial ι F))))
    (hE : MeasurableSet E) :
    (Pr{let x ← xs; let z ← (runGen (symbolic F (discreteSig S) ι)
          (fun _ p => MvPolynomial.eval x p) oa tbl)}[
          (x, z) ∈ E] ≤
      Pr{let x ← xs; let z ← (runGen (symbolic F (discreteSig S) ι)
          (fun _ => id) oa tbl)}[(x, z) ∈ E] +
      (((∑ s, (tbl s).length) + q + 1).choose 2 : ℝ≥0∞) * ε) ∧
    (Pr{let x ← xs; let z ← (runGen (symbolic F (discreteSig S) ι)
          (fun _ => id) oa tbl)}[(x, z) ∈ E] ≤
      Pr{let x ← xs; let z ← (runGen (symbolic F (discreteSig S) ι)
          (fun _ p => MvPolynomial.eval x p) oa tbl)}[
          (x, z) ∈ E] +
      (((∑ s, (tbl s).length) + q + 1).choose 2 : ℝ≥0∞) * ε) :=
  prEvent_runGen_symbolic_le_add_of_support xs (degreeClosed_discreteSig _) (fun _ => hε) oa
    tbl hd (sum_choose_mul_le_of_total ε oa hq tbl) E hE

/-! ## Computational master theorem -/

/-- **T8.** If success forces a nonzero bounded-degree output polynomial to vanish, the
hidden-point success probability is at most the collision bound plus its root bound. -/
theorem prEvent_runGen_symbolic_le_add_of_polynomial_of_support
    [CommRing F] [DecidableEq F] [DecidableEq ι]
    [Fintype S] [DecidableEq S] {α : Type} {σ : Sig S}
    (xs : ProbComp (ι → F)) {D : S → ℕ} {ε : S → ℝ≥0∞} {B ε' : ℝ≥0∞}
    (hD : σ.DegreeClosed D)
    (hε : ∀ s (f : MvPolynomial ι F), f ≠ 0 → f.totalDegree ≤ D s →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε s)
    (oa : OracleComp (genSpec F σ) α)
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (hd : DegreeLE D tbl)
    (hB : ∀ z ∈ support (runGen (symbolic F σ ι) (fun _ => id) oa tbl),
      ∑ s, (((z.2 s).length + 1).choose 2 : ℝ≥0∞) * ε s ≤ B)
    (W : α × Tbl (fun _ : S => MvPolynomial ι F) → MvPolynomial ι F) (k : ℕ)
    (hW : ∀ z ∈ support (runGen (symbolic F σ ι) (fun _ => id) oa tbl),
      (W z).totalDegree ≤ k)
    (E : (ι → F) → (α × Tbl (fun _ : S => MvPolynomial ι F)) → Prop)
    (hE : ∀ x z, z ∈ support (runGen (symbolic F σ ι) (fun _ => id) oa tbl) →
      E x z → W z ≠ 0 ∧ MvPolynomial.eval x (W z) = 0)
    (hroot : ∀ f : MvPolynomial ι F, f ≠ 0 → f.totalDegree ≤ k →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε') :
    Pr{let x ← xs; let z ← (runGen (symbolic F σ ι)
      (fun _ p => MvPolynomial.eval x p) oa tbl)}[E x z] ≤ B + ε' := by
  classical
  let : MeasurableSpace ((ι → F) × (α × Tbl (fun _ : S => MvPolynomial ι F))) := ⊤
  have hm := (prEvent_runGen_symbolic_le_add_of_support xs hD hε oa tbl hd hB
    {w | E w.1 w.2} MeasurableSet.of_discrete).1
  have hs : Pr{let x ← xs; let z ← (runGen (symbolic F σ ι)
      (fun _ => id) oa tbl)}[E x z] ≤ ε' := by
    rw [prEvent_bind_map_swap]
    refine prEvent_bind_le_of_support fun z hz => ?_
    by_cases hw : W z = 0
    · simp [prEvent_eq_zero_of_forall_not xs _ fun x hx => (hE x z hz hx).1 hw]
    · exact (prEvent_mono xs _ _ fun x hx => (hE x z hz hx).2).trans (hroot (W z) hw (hW z hz))
  exact hm.trans ((add_le_add_left hs _).trans_eq (add_comm _ _))

/-- **T8 with per-sort budgets.** The collision sum uses the budget and degree of each sort;
the output polynomial contributes one further root-probability bound. -/
theorem prEvent_runGen_symbolic_le_add_of_polynomial [CommRing F] [DecidableEq F] [DecidableEq ι]
    [Fintype S] [DecidableEq S] {α : Type} {σ : Sig S}
    (xs : ProbComp (ι → F)) {D : S → ℕ} {ε : S → ℝ≥0∞} {ε' : ℝ≥0∞} {n : S → ℕ}
    (hD : σ.DegreeClosed D)
    (hε : ∀ s (f : MvPolynomial ι F), f ≠ 0 → f.totalDegree ≤ D s →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε s)
    (oa : OracleComp (genSpec F σ) α)
    (hn : ∀ s, IsQueryBoundP oa (appendsTo s) (n s))
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (hd : DegreeLE D tbl)
    (W : α × Tbl (fun _ : S => MvPolynomial ι F) → MvPolynomial ι F) (k : ℕ)
    (hW : ∀ z ∈ support (runGen (symbolic F σ ι) (fun _ => id) oa tbl),
      (W z).totalDegree ≤ k)
    (E : (ι → F) → (α × Tbl (fun _ : S => MvPolynomial ι F)) → Prop)
    (hE : ∀ x z, z ∈ support (runGen (symbolic F σ ι) (fun _ => id) oa tbl) →
      E x z → W z ≠ 0 ∧ MvPolynomial.eval x (W z) = 0)
    (hroot : ∀ f : MvPolynomial ι F, f ≠ 0 → f.totalDegree ≤ k →
      Pr{let x ← xs}[MvPolynomial.eval x f = 0] ≤ ε') :
    Pr{let x ← xs; let z ← (runGen (symbolic F σ ι)
      (fun _ p => MvPolynomial.eval x p) oa tbl)}[E x z] ≤
      (∑ s, (((tbl s).length + n s + 1).choose 2 : ℝ≥0∞) * ε s) + ε' :=
  prEvent_runGen_symbolic_le_add_of_polynomial_of_support xs hD hε oa tbl hd
    (sum_choose_mul_le_of_target ε oa hn tbl) W k hW E hE hroot

/-- Uniform hidden points over a finite field give the Schwartz–Zippel specialization
`choose (initial size + operation budget + 1) 2 * (d / card F)` of the joint master bound
`measureETVDist_runGen_symbolic_le`. -/
theorem measureETVDist_runGen_symbolic_uniform_le [CommRing F] [IsDomain F] [DecidableEq F]
    [Fintype F] [Finite ι] [DecidableEq ι] [SampleableType (ι → F)]
    [Fintype S] [DecidableEq S] {α : Type}
    [MeasurableSpace ((ι → F) × (α × Tbl (fun _ : S => MvPolynomial ι F)))]
    {d q : ℕ} (oa : OracleComp (genSpec F (discreteSig S)) α)
    (hq : IsQueryBoundP oa (fun i => isGroupOp i = true) q)
    (tbl : Tbl (fun _ : S => MvPolynomial ι F)) (hd : DegreeLE (fun _ => d) tbl) :
    measureETVDist
      (do let x ← $ᵗ (ι → F)
          let z ← runGen (symbolic F (discreteSig S) ι) (fun _ p => MvPolynomial.eval x p) oa tbl
          pure (x, z))
      (do let x ← $ᵗ (ι → F)
          let z ← runGen (symbolic F (discreteSig S) ι) (fun _ => id) oa tbl
          pure (x, z)) ≤
      (((∑ s, (tbl s).length) + q + 1).choose 2 : ℝ≥0∞) *
        ((d : ℝ≥0∞) / Fintype.card F) :=
  measureETVDist_runGen_symbolic_le ($ᵗ (ι → F)) prEvent_eval_eq_zero_univ_le_div oa hq tbl hd

end GroupModel
