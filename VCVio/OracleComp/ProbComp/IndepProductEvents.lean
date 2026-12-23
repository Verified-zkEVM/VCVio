/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.EvalDist.IndepProductMeasure
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.ProbComp.Basic
import VCVio.EvalDist.Monad.Measure

/-!
# Events on a Tuple of Independent Uniform Draws

`AnswerTape.answerTape α q` draws `q` independent uniform values of `α` and collects them as a
tuple `Fin q → α`. Its measure is the `q`-fold product of the uniform measure. This file bounds
the probability of events whose shape the product structure makes easy to bound.

The basic shape is a *coordinatewise* event: for each `i < k`, coordinate `p i` of the tuple
satisfies the condition `S i`. When `p` is injective, each coordinate carries one condition and
the probability is at most the product `∏ ε i` of the uniform masses of the conditions. When it
is not, the conditions that share a coordinate are charged jointly. An adversary that picks where
to place its conditions produces a union of coordinatewise events over a finite set of choices,
and a union bound sums the per-choice bounds. The *adapted* form lets the condition on
coordinate `i` depend on the coordinates before `i`.

## Main definitions

* `AnswerTape.answerTape α q`: `q` independent uniform draws from `α`, as a tuple.
* `AnswerTape.piOfAssign p S`: the condition on coordinate `j`, the conjunction of the
  conditions `S i` with `p i = j`.

## Main statements

* `AnswerTape.evalDistEq_answerTape_uniformSample`: the tape is a uniform tuple.
* `AnswerTape.evalDist_answerTape`: the measure of the tape is the product of uniform measures.
* `AnswerTape.evalDist_answerTape_setOf_forall_mem_le_prod_image`: a coordinatewise event has
  probability at most the product, over the coordinates that `p` uses, of the mass of the
  conjunction of the conditions placed there. It needs no assumption on `p`.
* `AnswerTape.evalDist_answerTape_setOf_forall_mem_le_prod`: for injective `p`, the bound is the
  product `∏ ε i` of the masses of the individual conditions.
* `AnswerTape.evalDist_answerTape_le_sum_of_subset_biUnion`: an event covered by a union over a
  finite set of choices has probability at most the sum of the per-choice bounds.
* `AnswerTape.evalDist_answerTape_append`: two independent tapes concatenated with `Fin.append`
  have the law of one tape over the summed index. An event on two separately drawn blocks of
  answers is then an event on one tape, and the bounds above apply to it with the two blocks
  picked out by `Fin.castAdd` and `Fin.natAdd`.
* `AnswerTape.evalDist_answerTape_setOf_forall_mem_le_prod_adapted`: the adapted product bound,
  where the condition on coordinate `i` may depend on the coordinates strictly before `i`.
* `evalDist_bind_apply_le_of_forall_mem_support_notMem_eq_zero`: if the continuation of a bind
  reaches `E` only from draws in `G` among the possible outputs of the first stage, the bind
  reaches `E` with probability at most the mass of `G`.

## Implementation notes

The adapted form is what a retroactive event needs: an event of the shape "the answer at position
`i` lies in the list of inputs assembled at some position `j < i`". Such an event constrains a
fresh answer by data that only the earlier answers determine, and no predicate on the answer
cache alone expresses it. The inequality must be strict: a condition allowed to read coordinate
`i` itself is not bounded by its own uniform mass. The adapted form is proved by induction on the
tuple length, not through `Measure.pi`. The proof uses `evalDist_bind_apply_le_mul_of_forall` and
`evalDist_bind_apply_le_of_forall_notMem_eq_zero`, two bounds that localize the mass of a bind to
a set of draws of its first stage. A caller whose hypothesis holds only for the draws that can
occur needs the support-restricted `evalDist_bind_apply_le_of_forall_mem_support_notMem_eq_zero`
instead, of which `evalDist_bind_apply_le_of_forall_notMem_eq_zero` is a corollary.

The union form of the adapted bound,
`AnswerTape.prEvent_answerTape_exists_project_mem_le_tickets`, is in
`VCVio/OracleComp/ProbComp/IndepProductEvents/AdaptedUnion.lean`. Suppose the target sets at each
coordinate depend only on the coordinates strictly before it, each projection of a uniform draw
takes any one value with probability at most `ε`, and the target sets of every tape have at most
`B` elements in total. Then some coordinate's projection lands in its target set with probability
at most `B * ε`.

Every statement here is about `ProbComp`, which is why this file is at the `ProbComp` layer. The
product law it rests on, `evalDist_mOfFn`, is stated for a general monad in
`VCVio/EvalDist/IndepProductMeasure.lean`.
-/

public section

open MeasureTheory
open scoped ENNReal

/-! ## Localizing a bind to a set of first-stage draws -/

/-- A continuation bounded on a set of draws, and impossible off it, bounds the bind by the
product of that set's mass and the bound. -/
theorem evalDist_bind_apply_le_mul_of_forall {α β : Type} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] (mx : ProbComp α) (f : α → ProbComp β)
    {E : Set β} (hE : MeasurableSet E) {G : Set α} (hG : MeasurableSet G) (c : ℝ≥0∞)
    (hin : ∀ x ∈ G, 𝒟[f x] E ≤ c) (hout : ∀ x ∉ G, 𝒟[f x] E = 0) :
    𝒟[mx >>= f] E ≤ 𝒟[mx] G * c := by
  rw [evalDist_bind_of_discrete, Measure.bind_apply hE Measurable.of_discrete.aemeasurable]
  calc ∫⁻ x, 𝒟[f x] E ∂𝒟[mx]
      ≤ ∫⁻ x, Set.indicator G (fun _ => c) x ∂𝒟[mx] := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ G
        · simpa [Set.indicator_of_mem hx] using hin x hx
        · simp [Set.indicator_of_notMem hx, hout x hx]
    _ = 𝒟[mx] G * c := by rw [lintegral_indicator_const hG, mul_comm]

/-- A continuation that can only reach `E` from a set `G` of *reachable* draws bounds the bind
by `G`'s mass. Restricting the hypothesis to the support is what lets a caller use a fact about
the draws that actually occur, such as the shape or size of a value the first stage produced. -/
theorem evalDist_bind_apply_le_of_forall_mem_support_notMem_eq_zero {α β : Type}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] (mx : ProbComp α)
    (f : α → ProbComp β) {E : Set β} (hE : MeasurableSet E) {G : Set α} (hG : MeasurableSet G)
    (h : ∀ x ∈ support mx, x ∉ G → 𝒟[f x] E = 0) : 𝒟[mx >>= f] E ≤ 𝒟[mx] G := by
  rw [evalDist_bind_of_discrete, Measure.bind_apply hE Measurable.of_discrete.aemeasurable]
  calc ∫⁻ x, 𝒟[f x] E ∂𝒟[mx]
      ≤ ∫⁻ x, Set.indicator G (fun _ => 1) x ∂𝒟[mx] := by
        refine lintegral_mono_ae ?_
        filter_upwards [evalDist.ae_of_forall_mem_support mx
          (fun x => x ∉ G → 𝒟[f x] E = 0) MeasurableSet.of_discrete h] with x hx
        by_cases hxG : x ∈ G
        · simp [Set.indicator_of_mem hxG]
        · simp [Set.indicator_of_notMem hxG, hx hxG]
    _ = 𝒟[mx] G := by rw [lintegral_indicator_const hG, mul_comm, mul_one]

/-- A continuation that can only reach `E` from a set `G` of draws bounds the bind by `G`'s
mass. -/
theorem evalDist_bind_apply_le_of_forall_notMem_eq_zero {α β : Type} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] (mx : ProbComp α) (f : α → ProbComp β)
    {E : Set β} (hE : MeasurableSet E) {G : Set α} (hG : MeasurableSet G)
    (h : ∀ x ∉ G, 𝒟[f x] E = 0) : 𝒟[mx >>= f] E ≤ 𝒟[mx] G :=
  evalDist_bind_apply_le_of_forall_mem_support_notMem_eq_zero mx f hE hG fun x _ hx => h x hx

namespace AnswerTape

/-! ## Coordinatewise conditions of an assignment -/

section Assign

variable {α : Type} {q : ℕ}

/-- The coordinatewise conditions of an assignment `p`: coordinate `j` must satisfy every
condition whose role `p` places at `j`. -/
def piOfAssign {k : ℕ} (p : Fin k → Fin q) (S : Fin k → Set α) : Fin q → Set α :=
  fun j => ⋂ i ∈ ({i | p i = j} : Set (Fin k)), S i

/-- The event that every role's coordinate satisfies that role's condition is the
coordinatewise event of `piOfAssign`. -/
theorem setOf_forall_mem_eq_univPi {k : ℕ} (p : Fin k → Fin q) (S : Fin k → Set α) :
    {v : Fin q → α | ∀ i, v (p i) ∈ S i} = Set.univ.pi (piOfAssign p S) := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, piOfAssign, Set.mem_iInter]
  exact ⟨fun h j i hi => hi ▸ h i, fun h i => h (p i) i rfl⟩

/-- A coordinate satisfies its coordinatewise condition exactly when it satisfies every
condition the assignment places there. -/
theorem mem_piOfAssign {k : ℕ} {p : Fin k → Fin q} {S : Fin k → Set α} {j : Fin q} {x : α} :
    x ∈ piOfAssign p S j ↔ ∀ i, p i = j → x ∈ S i := by
  simp [piOfAssign]

/-- At a coordinate that an injective assignment uses, the coordinatewise condition is exactly
the condition of the single role placed there. -/
theorem piOfAssign_apply_of_injective {k : ℕ} {p : Fin k → Fin q} (hp : Function.Injective p)
    (S : Fin k → Set α) (i : Fin k) : piOfAssign p S (p i) = S i := by
  have h : ({i' | p i' = p i} : Set (Fin k)) = {i} := by
    ext i'; exact ⟨fun h => hp h, fun h => by simp_all⟩
  rw [piOfAssign, h, Set.biInter_singleton]

end Assign

/-! ## The tape draw -/

/-- `q` independent uniform draws from `α`, collected as a tuple. -/
noncomputable def answerTape (α : Type) [SampleableType α] (q : ℕ) : ProbComp (Fin q → α) :=
  ProbComp.sampleIID q ($ᵗ α)

/-- Uniform tapes specialize independent sampling to the uniform sampler. -/
theorem answerTape_eq_sampleIID (α : Type) [SampleableType α] (q : ℕ) :
    answerTape α q = ProbComp.sampleIID q ($ᵗ α) := by rw [answerTape]

variable {α : Type} [SampleableType α] {q : ℕ}

/-- A tape of zero draws is the empty tuple. -/
@[simp] theorem answerTape_zero : answerTape α 0 = pure Fin.elim0 := by
  simp [answerTape, ProbComp.sampleIID, Fin.mOfFn]

/-- A tape of `n + 1` draws is one draw followed by a tape of `n`. -/
theorem answerTape_succ (n : ℕ) :
    answerTape α (n + 1) =
      (do let x ← ($ᵗ α : ProbComp α)
          let rest ← answerTape α n
          return (Fin.cons x rest : Fin (n + 1) → α)) := by
  simp [answerTape, ProbComp.sampleIID, Fin.mOfFn]

/-- Independent uniform draws give the uniform distribution on words of that length. -/
theorem evalDistEq_answerTape_uniformSample (α : Type) [SampleableType α] (n : ℕ) :
    answerTape α n =ᵈ ($ᵗ (Fin n → α) : ProbComp _) := by
  induction n with
  | zero =>
    apply EvalDistEq.of_forall_prEvent_eq
    intro p
    have hp : p = fun _ => p Fin.elim0 := funext fun _ => congrArg p (Subsingleton.elim _ _)
    rw [hp, answerTape_zero]
    by_cases h : p Fin.elim0 <;> simp [h]
  | succ n ih =>
    rw [answerTape_succ]
    refine (EvalDistEq.bind_right _ fun _ => ih.bind_left _).trans ?_
    apply SampleableType.evalDistEq_uniformSample_pair_of_bijective (f := fun a t => Fin.cons a t)
    exact (Fin.consEquiv fun _ : Fin (n + 1) => α).bijective

section Product

variable [MeasurableSpace α]

/-- The tape denotes the product of `q` copies of the uniform measure. -/
theorem evalDist_answerTape :
    𝒟[answerTape α q] = Measure.pi (fun _ : Fin q => 𝒟[($ᵗ α : ProbComp α)]) := by
  rw [answerTape, ProbComp.sampleIID, evalDist_mOfFn]

/-- A coordinatewise event on the tape has the product of the coordinate masses. -/
theorem evalDist_answerTape_univPi (S : Fin q → Set α) :
    𝒟[answerTape α q] (Set.univ.pi S) = ∏ i, 𝒟[($ᵗ α : ProbComp α)] (S i) := by
  rw [evalDist_answerTape, Measure.pi_pi]

/-- **The product bound at an arbitrary assignment.** The bound is a product over the
coordinates the assignment uses, of the mass of the *conjunction* of the conditions placed
there; coordinates the assignment does not use contribute nothing. No injectivity is required,
so a coordinate carrying several conditions is charged for their conjunction once rather than
for each condition separately. -/
theorem evalDist_answerTape_setOf_forall_mem_le_prod_image {k : ℕ} (p : Fin k → Fin q)
    (S : Fin k → Set α) (δ : Fin q → ℝ≥0∞)
    (hδ : ∀ j ∈ Finset.univ.image p, 𝒟[($ᵗ α : ProbComp α)] (piOfAssign p S j) ≤ δ j) :
    𝒟[answerTape α q] {v | ∀ i, v (p i) ∈ S i} ≤ ∏ j ∈ Finset.univ.image p, δ j := by
  classical
  rw [setOf_forall_mem_eq_univPi, evalDist_answerTape_univPi]
  have hsplit : ∏ j, 𝒟[($ᵗ α : ProbComp α)] (piOfAssign p S j) ≤
      ∏ j ∈ Finset.univ.image p, 𝒟[($ᵗ α : ProbComp α)] (piOfAssign p S j) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image p))]
    exact mul_le_of_le_one_left' (Finset.prod_le_one fun j _ => measure_le_one _ _)
  exact hsplit.trans (Finset.prod_le_prod hδ)

/-- **The product bound at an injective assignment.** If the coordinates `p 0, …, p (k - 1)` are
distinct and the `i`-th condition has uniform mass at most `ε i`, then the tape event that every
listed coordinate satisfies its condition has mass at most `∏ ε i`.

Distinctness is what makes the per-condition masses multiply; without it the conditions sharing
a coordinate must be charged jointly, which is
`evalDist_answerTape_setOf_forall_mem_le_prod_image`. -/
theorem evalDist_answerTape_setOf_forall_mem_le_prod {k : ℕ} {p : Fin k → Fin q}
    (hp : Function.Injective p) (S : Fin k → Set α) (ε : Fin k → ℝ≥0∞)
    (hS : ∀ i, 𝒟[($ᵗ α : ProbComp α)] (S i) ≤ ε i) :
    𝒟[answerTape α q] {v | ∀ i, v (p i) ∈ S i} ≤ ∏ i, ε i := by
  classical
  refine (evalDist_answerTape_setOf_forall_mem_le_prod_image p S
    (fun j => ∏ i ∈ Finset.univ.filter (fun i => p i = j), ε i) fun j hj => ?_).trans
    (le_of_eq (Finset.prod_fiberwise_of_maps_to
      (fun i _ => Finset.mem_image_of_mem p (Finset.mem_univ i)) ε))
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
  have hfil : Finset.univ.filter (fun i' => p i' = p i) = {i} := by
    ext i'; simp [hp.eq_iff]
  rw [hfil, Finset.prod_singleton, piOfAssign_apply_of_injective hp]
  exact hS i

/-- **`k` conditions of uniform mass at most `ε`, at distinct coordinates, cost `ε ^ k`.** -/
theorem evalDist_answerTape_setOf_forall_mem_le_pow {k : ℕ} {p : Fin k → Fin q}
    (hp : Function.Injective p) (S : Fin k → Set α) (ε : ℝ≥0∞)
    (hS : ∀ i, 𝒟[($ᵗ α : ProbComp α)] (S i) ≤ ε) :
    𝒟[answerTape α q] {v | ∀ i, v (p i) ∈ S i} ≤ ε ^ k := by
  simpa using evalDist_answerTape_setOf_forall_mem_le_prod hp S (fun _ => ε) hS

/-- **The union over a finite set of choices.** An event covered by the choices `c ∈ C` costs at
most the sum of the per-choice bounds. -/
theorem evalDist_answerTape_le_sum_of_subset_biUnion {γ : Type} (C : Finset γ)
    (E : Set (Fin q → α)) (F : γ → Set (Fin q → α)) (b : γ → ℝ≥0∞)
    (hsub : E ⊆ ⋃ c ∈ C, F c) (hb : ∀ c ∈ C, 𝒟[answerTape α q] (F c) ≤ b c) :
    𝒟[answerTape α q] E ≤ ∑ c ∈ C, b c :=
  (measure_mono hsub).trans <| (measure_biUnion_finset_le C F).trans <| Finset.sum_le_sum hb

/-! ### Two tapes as one -/

/-- **Two independent tapes are one tape over the summed index.** Drawing `p` answers, then `q`
answers, and concatenating them with `Fin.append` has the law of a single tape of `p + q`
answers. This is what lets an event that constrains two separately drawn blocks of answers be
bounded by the single-tape product bounds above, with the two blocks picked out by
`Fin.castAdd` and `Fin.natAdd`. -/
theorem evalDist_answerTape_append (p q : ℕ) :
    𝒟[do let u ← answerTape α p
         let v ← answerTape α q
         (pure (Fin.append u v) : ProbComp (Fin (p + q) → α))] = 𝒟[answerTape α (p + q)] := by
  have hmeas : Measurable
      (fun z : (Fin p → α) × (Fin q → α) => (Fin.append z.1 z.2 : Fin (p + q) → α)) := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left, Function.comp_def] using
        (measurable_pi_apply i).comp measurable_fst
    · simpa only [Fin.append_right, Function.comp_def] using
        (measurable_pi_apply i).comp measurable_snd
  calc 𝒟[do let u ← answerTape α p
            let v ← answerTape α q
            (pure (Fin.append u v) : ProbComp (Fin (p + q) → α))]
      = 𝒟[(fun z : (Fin p → α) × (Fin q → α) => (Fin.append z.1 z.2 : Fin (p + q) → α)) <$>
            (do let u ← answerTape α p; let v ← answerTape α q; pure (u, v))] := by
        simp [map_eq_bind_pure_comp, bind_assoc]
    _ = (𝒟[answerTape α p].prod 𝒟[answerTape α q]).map
          (fun z : (Fin p → α) × (Fin q → α) => (Fin.append z.1 z.2 : Fin (p + q) → α)) := by
        rw [evalDist_map _ hmeas, evalDist_pair]
    _ = Measure.pi fun _ : Fin (p + q) => 𝒟[($ᵗ α : ProbComp α)] := by
        refine (Measure.pi_eq fun s hs => ?_).symm
        rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
        have hpre : (fun z : (Fin p → α) × (Fin q → α) =>
              (Fin.append z.1 z.2 : Fin (p + q) → α)) ⁻¹' Set.univ.pi s =
            (Set.univ.pi fun i => s (Fin.castAdd q i)) ×ˢ
              (Set.univ.pi fun i => s (Fin.natAdd p i)) := by
          ext z
          simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
          refine ⟨fun h => ⟨fun i => by simpa only [Fin.append_left] using h (Fin.castAdd q i),
            fun i => by simpa only [Fin.append_right] using h (Fin.natAdd p i)⟩, ?_⟩
          rintro ⟨h1, h2⟩ i
          refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · simpa only [Fin.append_left] using h1 i
          · simpa only [Fin.append_right] using h2 i
        rw [hpre, Measure.prod_prod, evalDist_answerTape, evalDist_answerTape,
          Measure.pi_pi, Measure.pi_pi]
        exact (Fin.prod_univ_add (M := ℝ≥0∞) fun i => 𝒟[($ᵗ α : ProbComp α)] (s i)).symm
    _ = 𝒟[answerTape α (p + q)] := evalDist_answerTape.symm

end Product

/-! ## The adapted product bound -/

section Adapted

variable [MeasurableSpace α] [DiscreteMeasurableSpace α] [Nonempty α]

/-- **The adapted product bound.** `S i v` is the condition on coordinate `i`, allowed to depend
on the coordinates strictly before `i`. If each condition has uniform mass at most `ε i`
whatever the earlier coordinates, the event that every coordinate satisfies its own condition
has mass at most `∏ ε i`. -/
theorem evalDist_answerTape_setOf_forall_mem_le_prod_adapted :
    ∀ (n : ℕ) (S : Fin n → (Fin n → α) → Set α) (ε : Fin n → ℝ≥0∞),
      (∀ (i : Fin n) (v w : Fin n → α), (∀ j : Fin n, (j : ℕ) < (i : ℕ) → v j = w j) →
        S i v = S i w) →
      (∀ (i : Fin n) (v : Fin n → α), 𝒟[($ᵗ α : ProbComp α)] (S i v) ≤ ε i) →
      𝒟[answerTape α n] {v | ∀ i, v i ∈ S i v} ≤ ∏ i, ε i := by
  intro n
  induction n with
  | zero => intro S ε _ _; simp
  | succ n ih =>
    intro S ε hadapt hS
    set d : Fin (n + 1) → α := fun _ => Classical.arbitrary α with hd
    set G : Set α := S 0 d with hG
    have hS0 : ∀ v : Fin (n + 1) → α, S 0 v = G := fun v =>
      hadapt 0 v d fun j hj => absurd hj (by simp)
    set S' : α → Fin n → (Fin n → α) → Set α :=
      fun x i rest => S i.succ (Fin.cons x rest) with hS'
    have hadapt' : ∀ (x : α) (i : Fin n) (v w : Fin n → α),
        (∀ j : Fin n, (j : ℕ) < (i : ℕ) → v j = w j) → S' x i v = S' x i w := by
      intro x i v w hvw
      refine hadapt i.succ _ _ fun j => ?_
      refine Fin.cases (fun _ => by simp) (fun j' hj => ?_) j
      simp only [Fin.val_succ] at hj
      simpa only [Fin.cons_succ] using hvw j' (by omega)
    have hmem : ∀ (x : α) (rest : Fin n → α),
        ((Fin.cons x rest : Fin (n + 1) → α) ∈ {v | ∀ i, v i ∈ S i v}) ↔
          (x ∈ G ∧ ∀ i, rest i ∈ S' x i rest) := by
      intro x rest
      refine ⟨fun hv => ⟨by simpa [hS0] using hv 0, fun i => by simpa [hS'] using hv i.succ⟩, ?_⟩
      rintro ⟨hx, hrest⟩ i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa [hS0] using hx
      · simpa [hS'] using hrest i'
    have hpre : ∀ x : α, 𝒟[answerTape α n >>= fun rest =>
          (pure (Fin.cons x rest) : ProbComp (Fin (n + 1) → α))] {v | ∀ i, v i ∈ S i v} =
        𝒟[answerTape α n]
          ((fun rest : Fin n → α => (Fin.cons x rest : Fin (n + 1) → α)) ⁻¹'
            {v | ∀ i, v i ∈ S i v}) := fun x => by
      rw [bind_pure_comp, evalDist_map_of_discrete,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    rw [answerTape_succ, Fin.prod_univ_succ]
    refine le_trans (evalDist_bind_apply_le_mul_of_forall ($ᵗ α)
      (fun x => answerTape α n >>= fun rest =>
        (pure (Fin.cons x rest) : ProbComp (Fin (n + 1) → α)))
      (E := {v | ∀ i, v i ∈ S i v}) MeasurableSet.of_discrete
      (G := G) MeasurableSet.of_discrete (∏ i : Fin n, ε i.succ)
      (fun x hx => ?_) (fun x hx => ?_)) (by gcongr; exact hS 0 d)
    · rw [hpre x]
      refine le_trans (le_of_eq (congrArg _ ?_))
        (ih (S' x) (fun i => ε i.succ) (hadapt' x) (fun i v => hS i.succ _))
      ext rest
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun hv => ((hmem x rest).mp hv).2, fun hr => (hmem x rest).mpr ⟨hx, hr⟩⟩
    · rw [hpre x]
      have hempty : (fun rest : Fin n → α => (Fin.cons x rest : Fin (n + 1) → α)) ⁻¹'
          {v | ∀ i, v i ∈ S i v} = ∅ := by
        ext rest
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hv => hx ((hmem x rest).mp hv).1
      rw [hempty, measure_empty]

end Adapted

end AnswerTape
