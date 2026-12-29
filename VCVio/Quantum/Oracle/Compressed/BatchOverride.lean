/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.BatchQuery
public import VCVio.Quantum.Oracle.Compressed.Override

/-!
# Batch comparison with hidden overrides

On a fixed address tuple the actual answers may differ from the reference
answers whenever any lane hits a hidden coordinate. The hidden register starts
in a uniform product with the query and table state. A hit costs at most four,
while on the complement we use the deficit of the distinct cells in the tuple.
-/

public section

namespace Quantum
open Matrix
open scoped Kronecker ComplexOrder
namespace AllowedTable.Parallel
noncomputable section
variable {X W Y C G : Type}

section
variable [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]
  [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [AddCommGroup W]
  [Fintype G] [DecidableEq G]
  (A : C → Finset Y) (S : X → Finset C) (read : (C → Y) → X → W)
  (actual : G → (C → Y) → X → W) (bad : G → X → Bool)

/-- Difference between embedding before the actual query with hidden value `g`
and embedding after the reference query. -/
@[expose] def difference (g : G) :=
  let J := (1 : Matrix (X × W) (X × W) ℂ) ⊗ₖ embed A
  tableOracle (actual g) * J - J * tableOracle read

omit [AddCommGroup W] in
/-- Embedding the table with spectator registers does not increase the vector norm. -/
theorem embed_contract (v : EuclideanSpace ℂ ((X × W) × (C → Y))) :
    ‖((1 : Matrix (X × W) (X × W) ℂ) ⊗ₖ embed A) •ᵥ v‖ ≤ ‖v‖ := by
  have hP : IsStarProjection ((1 : Matrix (X × W) (X × W) ℂ) ⊗ₖ allowedProj A) := by
    constructor
    · rw [IsIdempotentElem, one_kronecker_mul_one_kronecker, allowedProj_mul_self]
    · rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_one_kronecker,
        conjTranspose_allowedProj]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_applyVec, conjTranspose_one_kronecker, one_kronecker_mul_one_kronecker,
    conjTranspose_embed_mul_embed, ← norm_sq_applyVec_of_isStarProjection
      hP]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_applyVec_le_of_isStarProjection hP _) 2

omit [Fintype G] [DecidableEq G] in
/-- For a fixed hidden value, each input contributes at most four times its mass on a hit.
Otherwise the same bound gains a factor equal to the forbidden fraction. -/
theorem difference_sq_le_joint (ha : ∀ c, (A c).Nonempty) (hr : LocalRead S read)
    (ok : ∀ g x, bad g x = false → ∀ f, actual g f x = read f x)
    (g : G) (v : EuclideanSpace ℂ ((X × W) × (C → Y))) :
    ‖difference A read actual g •ᵥ v‖ ^ 2 ≤
      ∑ x, inputMass v x *
        ((if bad g x then 4 - 4 * forbiddenMass A (S x) else 0) + 4 * forbiddenMass A (S x)) := by
  let J := (1 : Matrix (X × W) (X × W) ℂ) ⊗ₖ embed A
  have hd : InputDiagonal J := inputDiagonal_one_kronecker _
  have hu : InputDiagonal (difference A read actual g) :=
    ((inputDiagonal_tableOracle _).mul hd).sub (hd.mul (inputDiagonal_tableOracle _))
  rw [norm_sq_eq_sum_inputMass]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← norm_sq_restrictInput, ← hu.applyVec_restrictInput]
  by_cases h : bad g x = true
  · let r := restrictInput v x
    have hb : ‖difference A read actual g •ᵥ r‖ ≤ ‖r‖ + ‖r‖ := by
      unfold difference
      dsimp only
      rw [sub_applyVec, mul_applyVec, mul_applyVec]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_applyVec_of_isometry (conjTranspose_tableOracle_mul_self _)]
        exact embed_contract A _
      · exact (embed_contract A _).trans_eq
          (norm_applyVec_of_isometry (conjTranspose_tableOracle_mul_self _) _)
    rw [← norm_sq_restrictInput, ite_eq_left h]
    refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
    change (‖r‖ + ‖r‖) ^ 2 ≤ ‖r‖ ^ 2 * _
    exact le_of_eq (by ring)
  · have he : difference A read actual g •ᵥ restrictInput v x =
        batchDiff A read •ᵥ restrictInput v x := by
      change (tableOracle (actual g) * J - J * tableOracle read) •ᵥ _ =
        (tableOracle read * J - J * tableOracle read) •ᵥ _
      rw [sub_applyVec, sub_applyVec, mul_applyVec, mul_applyVec, mul_applyVec,
        hd.applyVec_restrictInput,
        tableOracle_applyVec_restrictInput (ok g x (Bool.not_eq_true _ |>.mp h))]
    rw [he, ite_eq_right h, zero_add]
    refine (batch_sq_le_forbidden A S read ha hr _).trans_eq ?_
    simp [inputMass_restrictInput]

/-- A hit pays four in total. Only the remaining weight pays the forbidden fraction. -/
theorem override_trace_le_joint (ha : ∀ c, (A c).Nonempty) (hr : LocalRead S read)
    (ok : ∀ g x, bad g x = false → ∀ f, actual g f x = read f x)
    (δ : X → ℝ)
    (hδ : ∀ x, ((Finset.univ.filter fun g => bad g x = true).card : ℝ) / Fintype.card G ≤ δ x)
    {ρ : Matrix ((X × W) × (C → Y)) ((X × W) × (C → Y)) ℂ} (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read actual) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace.re ≤
      ∑ x, inputTrace ρ x *
        (4 * (δ x + (1 - δ x) * forbiddenMass A (S x))) := by
  refine re_trace_conj_le_sum_inputTrace _ _ (fun v => ?_) hρ
  rw [mul_applyVec, tensorColumn_applyVec, norm_sq_blockDiagonal_applyVec_tensorVec]
  simp only [norm_sq_ofLp_uniformState]
  let cost := fun x => 4 * forbiddenMass A (S x)
  have hcost0 (x : X) : 0 ≤ cost x := mul_nonneg (by norm_num) (forbiddenMass_nonneg _ _)
  have hrow := fun g => difference_sq_le_joint A S read actual bad ha hr ok g v
  calc ∑ g, (Fintype.card G : ℝ)⁻¹ * ‖difference A read actual g •ᵥ v‖ ^ 2
      ≤ ∑ g, (Fintype.card G : ℝ)⁻¹ *
          ∑ x, inputMass v x * ((if bad g x then 4 - cost x else 0) + cost x) :=
        Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left (hrow g) (by positivity)
    _ = ∑ x, inputMass v x *
          ((4 - cost x) *
            (((Finset.univ.filter fun g ↦ bad g x = true).card : ℝ) / Fintype.card G) +
            (Fintype.card G : ℝ) / Fintype.card G * cost x) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ∑ x, inputMass v x *
        (4 * (δ x + (1 - δ x) * forbiddenMass A (S x))) := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (inputMass_nonneg v x)
        have hG : (Fintype.card G : ℝ) / Fintype.card G ≤ 1 := div_self_le_one _
        have hc : 0 ≤ 4 - cost x := by
          unfold cost forbiddenMass
          nlinarith only [sq_nonneg (∏ c ∈ S x, overlap (A c))]
        have e := mul_le_mul_of_nonneg_left (hδ x) hc
        have f := mul_le_mul_of_nonneg_right hG (hcost0 x)
        dsimp only [cost] at e f ⊢
        linarith only [e, f]


omit [Fintype G] [DecidableEq G] in
/-- For a fixed hidden value, the squared difference costs at most four times the sum of the hit
indicator and the forbidden fraction, weighted by input mass. -/
theorem difference_sq_le_forbidden (ha : ∀ c, (A c).Nonempty) (hr : LocalRead S read)
    (ok : ∀ g x, bad g x = false → ∀ f, actual g f x = read f x)
    (g : G) (v : EuclideanSpace ℂ ((X × W) × (C → Y))) :
    ‖difference A read actual g •ᵥ v‖ ^ 2 ≤
      ∑ x, inputMass v x * ((if bad g x then 4 else 0) + 4 * forbiddenMass A (S x)) := by
  refine (difference_sq_le_joint A S read actual bad ha hr ok g v).trans ?_
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (inputMass_nonneg v x)
  split <;> linarith only [forbiddenMass_nonneg A (S x)]

/-- For a uniform hidden value and a positive semidefinite input, each input trace has coefficient
at most four times the sum of the hit rate and the forbidden fraction. -/
theorem override_trace_le_forbidden (ha : ∀ c, (A c).Nonempty) (hr : LocalRead S read)
    (ok : ∀ g x, bad g x = false → ∀ f, actual g f x = read f x)
    (δ : X → ℝ)
    (hδ : ∀ x, ((Finset.univ.filter fun g => bad g x = true).card : ℝ) / Fintype.card G ≤ δ x)
    {ρ : Matrix ((X × W) × (C → Y)) ((X × W) × (C → Y)) ℂ} (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read actual) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace.re ≤
      ∑ x, inputTrace ρ x * (4 * δ x + 4 * forbiddenMass A (S x)) := by
  refine (override_trace_le_joint A S read actual bad ha hr ok δ hδ hρ).trans ?_
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (inputTrace_nonneg hρ x)
  have hd : 0 ≤ δ x := le_trans (by positivity) (hδ x)
  linarith only [mul_nonneg hd (forbiddenMass_nonneg A (S x))]

omit [Fintype G] [DecidableEq G] in
/-- The squared error per unit of input mass is at most four times the hit indicator plus eight
times the overlap deficit. -/
theorem difference_sq_le (ha : ∀ c, (A c).Nonempty) (hr : LocalRead S read)
    (ok : ∀ g x, bad g x = false → ∀ f, actual g f x = read f x)
    (g : G) (v : EuclideanSpace ℂ ((X × W) × (C → Y))) :
    ‖difference A read actual g •ᵥ v‖ ^ 2 ≤
      ∑ x, inputMass v x * ((if bad g x then 4 else 0) + 8 * deficit A (S x)) := by
  refine (difference_sq_le_forbidden A S read actual bad ha hr ok g v).trans ?_
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (inputMass_nonneg v x)
  linarith only [forbiddenMass_le A (S x)]

/-- For a uniform hidden value, each input trace contributes at most four times its hit rate plus
eight times its overlap deficit per unit of trace. -/
theorem override_trace_le (ha : ∀ c, (A c).Nonempty) (hr : LocalRead S read)
    (ok : ∀ g x, bad g x = false → ∀ f, actual g f x = read f x)
    (δ : X → ℝ)
    (hδ : ∀ x, ((Finset.univ.filter fun g => bad g x = true).card : ℝ) / Fintype.card G ≤ δ x)
    {ρ : Matrix ((X × W) × (C → Y)) ((X × W) × (C → Y)) ℂ} (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read actual) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace.re ≤
      ∑ x, inputTrace ρ x * (4 * δ x + 8 * deficit A (S x)) := by
  refine (override_trace_le_forbidden A S read actual bad ha hr ok δ hδ hρ).trans ?_
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (inputTrace_nonneg hρ x)
  linarith only [forbiddenMass_le A (S x)]

end

variable {k : ℕ} (A : C → Finset Y) (route : X → Fin k → C ⊕ Y)

section
variable [Fintype Y]

/-- Overlap loss of the cell read by lane `i`. A constant lane contributes zero. -/
@[expose] def laneLoss (x : X) (i : Fin k) : ℝ :=
  Sum.elim (fun c => 1 - overlap (A c)) (fun _ => 0) (route x i)

/-- Forbidden fraction at a routed lane, with zero cost for constants. -/
@[expose] def laneForbidden (x : X) (i : Fin k) : ℝ :=
  Sum.elim (fun c => 1 - overlap (A c) ^ 2) (fun _ => 0) (route x i)

theorem laneForbidden_eq (x : X) (i : Fin k) :
    laneForbidden A route x i = 2 * laneLoss A route x i - laneLoss A route x i ^ 2 := by
  unfold laneForbidden laneLoss
  cases route x i <;> simp; ring

theorem laneForbidden_le (x : X) (i : Fin k) {p : ℝ} (hp : p ≤ 1)
    (hl : laneLoss A route x i ≤ p) : laneForbidden A route x i ≤ 2 * p - p ^ 2 := by
  rw [laneForbidden_eq]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ 2 - p - laneLoss A route x i by linarith)]

end

variable [DecidableEq Y] [Fintype C] [DecidableEq C]
private theorem sum_le_lanes (x : X) (d : C → ℝ) (hd : ∀ c, 0 ≤ d c) :
    ∑ c ∈ footprint route x, d c ≤ ∑ i, Sum.elim d (fun _ => 0) (route x i) := by
  let t (c : C) (i : Fin k) := if route x i = .inl c then d c else 0
  have ht (c : C) (i : Fin k) : 0 ≤ t c i := by
    unfold t
    split
    · exact hd c
    · exact le_rfl
  calc
    _ ≤ ∑ c ∈ footprint route x, ∑ i, t c i := by
      refine Finset.sum_le_sum fun c hc => ?_
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hc).2
      exact (show d c = t c i by simp [t, hi]).le.trans
        (Finset.single_le_sum (fun j _ => ht c j) (Finset.mem_univ i))
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      cases he : route x i with
      | inl c =>
        have hc : c ∈ footprint route x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, he⟩
        simp [t, he, hc]
      | inr y => simp [t, he]

variable [Fintype Y]

theorem deficit_le_lanes (x : X) :
    deficit A (footprint route x) ≤ ∑ i, laneLoss A route x i := by
  exact sum_le_lanes route x (fun c => 1 - overlap (A c))
    (fun _ => sub_nonneg.mpr (overlap_mem _).2)

theorem forbiddenMass_le_lanes (x : X) :
    forbiddenMass A (footprint route x) ≤ ∑ i, laneForbidden A route x i := by
  have hn (c : C) : 0 ≤ 1 - overlap (A c) ^ 2 := by
    obtain ⟨h, h'⟩ := overlap_mem (A c)
    nlinarith
  refine le_trans ?_ (sum_le_lanes route x (fun c => 1 - overlap (A c) ^ 2) hn)
  generalize footprint route x = s
  induction s using Finset.induction_on with
  | empty => simp [forbiddenMass]
  | @insert c s hc ih =>
    have h := mul_nonneg (hn c) (forbiddenMass_nonneg A s)
    unfold forbiddenMass at *
    rw [Finset.prod_insert hc, mul_pow, Finset.sum_insert hc]
    linarith only [ih, h]

variable [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [AddCommGroup W]
  [Fintype G] [DecidableEq G]

/-- Weight the lane prices by the input trace of each address tuple.
The input can have coherence between tuples with different lane prices. -/
theorem weighted_lanes_trace_le_forbidden (ha : ∀ c, (A c).Nonempty)
    (read : (C → Y) → X → Fin k → W) (locality : LocalRead (footprint route) read)
    (real : G → (C → Y) → X → Fin k → W) (hit : G → X → Fin k → Bool)
    (ok : ∀ g x i, hit g x i = false → ∀ f, real g f x i = read f x i)
    (a : X → Fin k → ℝ) (charge : ∀ x i,
      4 * (((Finset.univ.filter fun g => hit g x i = true).card : ℝ) / Fintype.card G) +
        4 * laneForbidden A route x i ≤ a x i)
    {ρ : Matrix ((X × (Fin k → W)) × (C → Y)) ((X × (Fin k → W)) × (C → Y)) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read real) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace.re ≤
      ∑ x, inputTrace ρ x * ∑ i, a x i := by
  let B (x : X) (i : Fin k) := Finset.univ.filter fun g => hit g x i = true
  let T (x : X) := Finset.univ.biUnion (B x)
  let event (g : G) (x : X) := decide (g ∈ T x)
  let δ (x : X) := ∑ i, ((B x i).card : ℝ) / Fintype.card G
  have hok : ∀ g x, event g x = false → ∀ f, real g f x = read f x := by
    intro g x h f
    funext i
    apply ok
    by_contra! e
    have hg : g ∈ T x := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using e⟩⟩
    simp [event, hg] at h
  have hδ (x : X) : ((Finset.univ.filter fun g => event g x = true).card : ℝ) /
      Fintype.card G ≤ δ x := by
    have he : (Finset.univ.filter fun g => event g x = true) = T x := by ext; simp [event]
    unfold δ
    rw [he, ← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show (T x).card ≤ ∑ i, (B x i).card from Finset.card_biUnion_le)
  refine (override_trace_le_forbidden A _ _ real event ha locality hok δ hδ hρ).trans ?_
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (inputTrace_nonneg hρ x)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (forbiddenMass_le_lanes A route x)
    (by norm_num : (0 : ℝ) ≤ 4))).trans ?_
  unfold δ
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => charge x i

/-- Weight the linear overlap prices by the input trace of each address tuple.
The input can have coherence between tuples with different lane prices. -/
theorem weighted_lanes_trace_le (ha : ∀ c, (A c).Nonempty)
    (read : (C → Y) → X → Fin k → W) (locality : LocalRead (footprint route) read)
    (real : G → (C → Y) → X → Fin k → W) (hit : G → X → Fin k → Bool)
    (ok : ∀ g x i, hit g x i = false → ∀ f, real g f x i = read f x i)
    (a : X → Fin k → ℝ) (charge : ∀ x i,
      4 * (((Finset.univ.filter fun g => hit g x i = true).card : ℝ) / Fintype.card G) +
        8 * laneLoss A route x i ≤ a x i)
    {ρ : Matrix ((X × (Fin k → W)) × (C → Y)) ((X × (Fin k → W)) × (C → Y)) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read real) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace.re ≤
      ∑ x, inputTrace ρ x * ∑ i, a x i := by
  refine weighted_lanes_trace_le_forbidden A route ha read locality real hit ok a ?_ hρ
  intro x i
  rw [laneForbidden_eq]
  linarith only [charge x i, sq_nonneg (laneLoss A route x i)]

/-- Per-lane charges add within one batch. The hidden exceptions of different
lanes can be arbitrarily correlated under the common uniform hidden register. -/
theorem lanes_trace_le_of_localRead (ha : ∀ c, (A c).Nonempty)
    (read : (C → Y) → X → Fin k → W) (locality : LocalRead (footprint route) read)
    (real : G → (C → Y) → X → Fin k → W) (hit : G → X → Fin k → Bool)
    (ok : ∀ g x i, hit g x i = false → ∀ f, real g f x i = read f x i)
    (a : ℝ) (charge : ∀ x i,
      4 * (((Finset.univ.filter fun g => hit g x i = true).card : ℝ) / Fintype.card G) +
        8 * laneLoss A route x i ≤ a)
    {ρ : Matrix ((X × (Fin k → W)) × (C → Y)) ((X × (Fin k → W)) × (C → Y)) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read real) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace.re ≤ ρ.trace.re * (k * a) := by
  refine (weighted_lanes_trace_le A route ha read locality real hit ok
    (fun _ _ => a) charge hρ).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, sum_inputTrace]

/-- Per-lane charges for the tuple of unmodified routed answers add within one batch.
The hidden exceptions of different
lanes can be arbitrarily correlated under the common uniform hidden register. -/
theorem lanes_trace_le [AddCommGroup Y] (ha : ∀ c, (A c).Nonempty)
    (real : G → (C → Y) → X → Fin k → Y) (hit : G → X → Fin k → Bool)
    (ok : ∀ g x i, hit g x i = false → ∀ f, real g f x i = answers route f x i)
    (a : ℝ) (charge : ∀ x i,
      4 * (((Finset.univ.filter fun g => hit g x i = true).card : ℝ) / Fintype.card G) +
        8 * laneLoss A route x i ≤ a)
    {ρ : Matrix ((X × (Fin k → Y)) × (C → Y)) ((X × (Fin k → Y)) × (C → Y)) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A (answers route) real) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace.re ≤ ρ.trace.re * (k * a) :=
  lanes_trace_le_of_localRead A route ha (answers route) (answers_local route) real hit
    ok a charge hρ

end
end AllowedTable.Parallel

end Quantum
