/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.ObservationBatch
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.MapLens
import VCVio.OracleComp.QueryTracking.RandomOracle.TableProjection
import VCVio.OracleComp.EvalDist.Sum

/-!
# Shared physical replies

A client reads a logical cell by projecting the persistent answer at its physical
address. A permutation certificate for the joint projection at each address
characterizes exact bounded observation for finite uniform answers.
The resulting lens routes a bounded client to the physical lazy oracle.
-/

public section
open OracleSpec
open scoped ENNReal
namespace OracleComp.RandomOracleRouting

variable {A B R S : Type}

/-- Logical answer table obtained by reading a field of each physical response. -/
@[expose] def view (address : A → B) (field : A → S → R) (table : B → S) (a : A) :=
  field a (table (address a))

/-- Any two assignments on a small set of logical requests have equipotent preimages
at each physical address. A witness permutes that one cell's answer space. -/
@[expose] def Balanced (q : ℕ) (address : A → B) (field : A → S → R) : Prop :=
  ∀ (s : Finset A), s.card ≤ q → ∀ (x y : s → R) (b : B), ∃ e : Equiv.Perm S, ∀ u,
    (∀ i : s, address i.val = b → field i.val (e u) = y i) ↔
    (∀ i : s, address i.val = b → field i.val u = x i)

private theorem exists_perm_iff_card_filter_eq [Fintype S] (p r : S → Prop)
    [DecidablePred p] [DecidablePred r] :
    (∃ e : Equiv.Perm S, ∀ u, r (e u) ↔ p u) ↔
      (Finset.univ.filter p).card = (Finset.univ.filter r).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  constructor
  · rintro ⟨e, he⟩
    exact Fintype.card_congr (e.subtypeEquiv fun u => (he u).symm)
  · intro h
    let e : {u // p u} ≃ {u // r u} := Fintype.equivOfCardEq h
    exact ⟨e.extendSubtype, fun u =>
      ⟨fun hu => by_contra fun hn => e.extendSubtype_not_mem u hn hu,
        e.extendSubtype_mem u⟩⟩

/-- Count the physical replies realizing each requested assignment at an address.
For small finite layouts, rewriting by this criterion lets `decide` check balance. -/
theorem balanced_iff_card_filter_eq [DecidableEq B] [DecidableEq R] [Fintype S]
    {q : ℕ} (address : A → B) (field : A → S → R) :
    Balanced q address field ↔
      ∀ (s : Finset A), s.card ≤ q → ∀ (x y : s → R) (b : B),
        (Finset.univ.filter fun u => ∀ i : s, address i.val = b → field i.val u = x i).card =
        (Finset.univ.filter fun u => ∀ i : s, address i.val = b → field i.val u = y i).card := by
  simp only [Balanced, ← exists_perm_iff_card_filter_eq]

private theorem flat_mass {X : Type} [Finite X] (m : ProbComp X)
    (h : ∀ x y, Pr{let z ← m}[z = x] = Pr{let z ← m}[z = y]) (x : X) :
    Pr{let z ← m}[z = x] = (Nat.card X : ℝ≥0∞)⁻¹ := by
  let := Fintype.ofFinite X
  have hsum := tsum_prEvent_eq_one m
  rw [tsum_fintype] at hsum
  have hc : (Nat.card X : ℝ≥0∞) * Pr{let z ← m}[z = x] = 1 := by
    simpa only [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      using (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h x i)).trans hsum
  have hn : (Nat.card X : ℝ≥0∞) ≠ 0 := fun he => by rw [he, zero_mul] at hc; exact zero_ne_one hc
  calc
    _ = ((Nat.card X : ℝ≥0∞)⁻¹ * Nat.card X) * Pr{let z ← m}[z = x] := by
      rw [ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]
    _ = _ := by rw [mul_assoc, hc, mul_one]

variable [SampleableType (B → S)] [SampleableType (A → R)] [Finite R]

private theorem equal_mass {T X : Type} [SampleableType T] (read : T → X) (x y : X)
    (e : Equiv.Perm T) (he : ∀ t, read (e t) = y ↔ read t = x) :
    Pr{let z ← (read <$> ($ᵗ T : ProbComp T))}[z = x] =
    Pr{let z ← (read <$> ($ᵗ T : ProbComp T))}[z = y] := by
  rw [prEvent_map, prEvent_map, ← SampleableType.prEvent_uniformSample_equiv e
    (fun t => read t = y)]
  simp only [he]

/-- Per-address balance suffices for every bounded adaptive reader, via
`AgreeOnRestrictions.loggedRun`. The same physical cell may serve many logical keys. -/
theorem Balanced.agreeOnRestrictions {q : ℕ} {address : A → B} {field : A → S → R}
    (h : Balanced q address field) :
    AgreeOnRestrictions (R := fun _ : A => R) q
      (view address field <$> ($ᵗ (B → S))) ($ᵗ (A → R)) := by
  classical
  intro s hs
  rw [Functor.map_map]
  refine evalDistEq_of_forall_prEvent_eq_output fun z => ?_
  refine (flat_mass _ ?_ z).trans (flat_mass _ ?_ z).symm
  · intro x y
    choose e he using h s hs x y
    apply equal_mass _ x y (Equiv.piCongrRight e)
    intro t
    constructor
    · intro eq
      funext i
      exact ((he (address i.val) _).mp (fun j hj => by
        have hval := congrFun eq j
        change field j.val (e (address j.val) (t (address j.val))) = y j at hval
        rwa [hj] at hval)) i rfl
    · intro eq
      funext i
      exact ((he (address i.val) _).mpr (fun j hj => by
        have hval := congrFun eq j
        change field j.val (t (address j.val)) = x j at hval
        rwa [hj] at hval)) i rfl
  · intro x y
    let e (a : A) := if ha : a ∈ s then Equiv.swap (x ⟨a, ha⟩) (y ⟨a, ha⟩) else Equiv.refl R
    apply equal_mass _ x y (Equiv.piCongrRight e)
    intro t
    change (fun i : s => e i.val (t i.val)) = y ↔ (fun i : s => t i.val) = x
    rw [funext_iff, funext_iff]
    apply forall_congr'
    intro i
    have he : e i.val (x i) = y i := by simp [e, i.property]
    exact iff_of_eq (by rw [← he, (e i.val).injective.eq_iff])

private theorem uniform_apply [SampleableType S] (b : B) :
    (fun t => t b) <$> ($ᵗ (B → S) : ProbComp _) =ᵈ ($ᵗ S : ProbComp _) := by
  classical
  refine evalDistEq_of_forall_prEvent_eq_output fun z => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard]
  apply flat_mass
  intro x y
  apply equal_mass _ x y (Equiv.piCongrRight fun _ => Equiv.swap x y)
  intro t
  change Equiv.swap x y (t b) = y ↔ t b = x
  exact ⟨fun h => (Equiv.swap x y).injective (h.trans (Equiv.swap_apply_left x y).symm),
    fun h => by rw [h, Equiv.swap_apply_left]⟩

private theorem perm_of_equal_mass [SampleableType S] (p r : S → Prop)
    (h : Pr{let u ← $ᵗ S}[p u] = Pr{let u ← $ᵗ S}[r u]) :
    ∃ e : Equiv.Perm S, ∀ u, r (e u) ↔ p u := by
  classical
  let := Fintype.ofFinite S
  apply (exists_perm_iff_card_filter_eq p r).mpr
  apply (SampleableType.prEvent_uniformSample_eq_div_iff _).mp
  rw [h, SampleableType.prEvent_uniformSample]

/-- With finite uniform physical answers the per-address test is exact. Each
address can be probed using just the logical keys above it. -/
theorem balanced_iff_agreeOnRestrictions [SampleableType S] {q : ℕ}
    (address : A → B) (field : A → S → R) :
    Balanced q address field ↔ AgreeOnRestrictions (R := fun _ : A => R) q
      (view address field <$> ($ᵗ (B → S))) ($ᵗ (A → R)) := by
  classical
  refine ⟨Balanced.agreeOnRestrictions, ?_⟩
  intro h s hs x y b
  let E (z : s → R) (v : s → R) := ∀ i : s, address i.val = b → v i = z i
  have observe (z : s → R) :
      Pr{let u ← $ᵗ S}[∀ i : s, address i.val = b → field i.val u = z i] =
        Pr{let t ← $ᵗ (A → R)}[E z (fun i => t i.val)] := by
    have eq := (h s hs).prEvent_eq (E z)
    rw [prEvent_map, prEvent_map, prEvent_map] at eq
    refine Eq.trans ?_ eq
    rw [← (uniform_apply (S := S) b).prEvent_eq
      (fun u => ∀ i : s, address i.val = b → field i.val u = z i), prEvent_map]
    apply congrArg (fun p : (B → S) → Prop => Pr{let u ← $ᵗ (B → S)}[p u])
    funext t
    apply propext
    exact forall_congr' fun i => imp_congr_right fun hi => by simp [view, hi]
  apply perm_of_equal_mass (fun u => ∀ i : s, address i.val = b → field i.val u = x i)
    (fun u => ∀ i : s, address i.val = b → field i.val u = y i)
  rw [observe x, observe y]
  let e (a : A) := if ha : a ∈ s then Equiv.swap (x ⟨a, ha⟩) (y ⟨a, ha⟩) else Equiv.refl R
  rw [← SampleableType.prEvent_uniformSample_equiv (Equiv.piCongrRight e)
    (fun t => E y (fun i => t i.val))]
  apply congrArg (fun p : (A → R) → Prop => Pr{let u ← $ᵗ (A → R)}[p u])
  funext t
  apply propext
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  have he : e i.val (x i) = y i := by simp [e, i.property]
  change t i.val = x i ↔ e i.val (t i.val) = y i
  rw [← he, (e i.val).injective.eq_iff]

/-- Route the oracle calls and leave the client's private randomness untouched. -/
@[expose] def sharedLens (address : A → B) (field : A → S → R) :
    PFunctor.Lens (unifSpec + (A →ₒ R)).toPFunctor (unifSpec + (B →ₒ S)).toPFunctor :=
  PFunctor.Lens.sumMap (PFunctor.Lens.id unifSpec.toPFunctor)
    (⟨address, field⟩ : PFunctor.Lens (A →ₒ R).toPFunctor (B →ₒ S).toPFunctor)

omit [SampleableType (B → S)] [SampleableType (A → R)] [Finite R] in
/-- Simulating a routed client against a fixed table reads exactly its logical view. -/
theorem simulateQ_sharedLens (address : A → B) (field : A → S → R) (f : B → S)
    {X : Type} (p : OracleComp (unifSpec + (A →ₒ R)) X) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn f)) (p.mapLens (sharedLens address field)) =
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (view address field f))) p := by
  rw [simulateQ_mapLens]
  congr 1
  ext (n | i)
  · change id <$> _ = _
    rw [id_map]
    rfl
  · change field i <$> (pure (f (address i)) : ProbComp S) = _
    rw [map_pure]
    rfl

/-- A balanced layout implements the logical lazy oracle for every bounded client.
Only the output is compared here. The two caches have different key and reply types. -/
theorem Balanced.evalDistEq_run'_shared [Finite A] [Finite B] [DecidableEq A] [DecidableEq B]
    [SampleableType R] [SampleableType S] {q : ℕ} {address : A → B} {field : A → S → R}
    (h : Balanced q address field) {X : Type} (p : OracleComp (unifSpec + (A →ₒ R)) X)
    (hp : ReadsAtMost (R := fun _ : A => R) q p) :
    (simulateQ (B →ₒ S).romImpl (p.mapLens (sharedLens address field))).run' ∅ =ᵈ
      (simulateQ (A →ₒ R).romImpl p).run' ∅ := by
  let : MeasurableSpace X := ⊤
  have project (f : A → R) :
      (fun z => z.1.1) <$> fixedTableLoggedRun (R := fun _ => R) p f ∅ =
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn f)) p := by
    simpa only [completeTable_empty] using
      fixedTableLoggedRun_completeTable_project (R := fun _ => R) p ∅ f
  have hrun := (h.agreeOnRestrictions.loggedRun hp).map (fun z => z.1.1)
  simp only [map_bind, bind_map_left, project] at hrun
  refine (EvalDistEq.of_evalDist_eq (evalDist_simulateQ_romImpl_run'_eq_completeTable
    (p.mapLens (sharedLens address field)) ∅)).trans ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_romImpl_run'_eq_completeTable p ∅)).symm
  simp only [completeTable_empty, simulateQ_sharedLens]
  exact hrun

end OracleComp.RandomOracleRouting
