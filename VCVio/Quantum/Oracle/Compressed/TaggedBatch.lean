/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.BatchOverride

/-!
# Coherent batch queries with public user tags

Each lane of an address tuple can match a finite set of users. We weight a user's
hidden exception rate by the trace of the lanes that can reach that user. Summing
these weights counts the multiplicity of the address tags. For distinct public
tags the total is at most the batch width times the incoming trace.

The decomposition is applied to a bound on the squared comparison error.
It requires no measurement of the address tuple and no independence between
hidden exceptions in different lanes.
-/

public section

namespace Quantum.AllowedTable.Parallel

open Matrix
open scoped ComplexOrder

noncomputable section

variable {U X T V : Type} {k : ℕ}

/-- Users whose public tags match the lane's address. -/
@[expose] def tagOwners [Fintype U] [DecidableEq T] (tag : U → T) (addr : X → Fin k → T)
    (x : X) (i : Fin k) : Finset U :=
  Finset.univ.filter fun u => tag u = addr x i

/-- A public tag can select at most one user when the tags are distinct. -/
theorem card_tagOwners_le_one [Fintype U] [DecidableEq T] {tag : U → T}
    (ht : Function.Injective tag) (addr : X → Fin k → T) (x : X) (i : Fin k) :
    (tagOwners tag addr x i).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun _ hu _ hv => ht ?_
  exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm

section Mass

variable [Fintype X] [Fintype V] [Fintype T] [DecidableEq U]
  (owners : X → Fin k → Finset U)
  (ρ : Matrix ((X × V) × T) ((X × V) × T) ℂ)

/-- Trace-weighted count of the lanes reaching a given user. Repeated lanes
contribute separately, and a lane without owners contributes nothing. -/
@[expose] def ownerMass (u : U) : ℝ :=
  ∑ x, inputTrace ρ x * ∑ i, if u ∈ owners x i then (1 : ℝ) else 0

/-- Rearrange the bound by user after charging each lane of each tuple. -/
theorem sum_ownerMass_mul [Fintype U] (price : U → ℝ) :
    ∑ u, ownerMass owners ρ u * price u =
      ∑ x, inputTrace ρ x * ∑ i, ∑ u ∈ owners x i, price u := by
  unfold ownerMass
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [ite_mul]

/-- If each lane reaches at most `d` users, total charged mass is bounded by
the width times `d` times the incoming trace. -/
theorem sum_ownerMass_le [Fintype U] {d : ℕ} (hd : ∀ x i, (owners x i).card ≤ d)
    (hρ : ρ.PosSemidef) :
    ∑ u, ownerMass owners ρ u ≤ ρ.trace.re * (k * (d : ℝ)) := by
  have he := sum_ownerMass_mul owners ρ (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at he
  rw [he, ← sum_inputTrace, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (inputTrace_nonneg hρ x)
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (Nat.cast_le.mpr (hd x i) : ((owners x i).card : ℝ) ≤ d))).trans_eq (by simp)

end Mass

section Hidden

variable {G : Type} [Fintype G]

/-- A test of one user's hidden coordinate on a uniform product has exactly
the single-coordinate probability, independently of the number of users. -/
theorem coordinate_hit_fraction [Fintype U] [DecidableEq U] [Nonempty G]
    (u : U) (hit : G → Bool) :
    ((Finset.univ.filter fun f : U → G => hit (f u) = true).card : ℝ) /
        Fintype.card (U → G) =
      ((Finset.univ.filter fun g => hit g = true).card : ℝ) / Fintype.card G := by
  let R := {v // v ≠ u} → G
  let e := Equiv.funSplitAt u G
  have hc : Fintype.card (U → G) = Fintype.card G * Fintype.card R :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have he : ((Finset.univ.filter fun f : U → G => hit (f u) = true).card : ℝ) =
      ((Finset.univ.filter fun g => hit g = true).card : ℝ) * Fintype.card R := by
    rw [← Finset.sum_boole, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [e, funSplitAt_symm_apply_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_boole]
    exact mul_comm _ _
  rw [he, hc, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by positivity : (Fintype.card R : ℝ) ≠ 0)

end Hidden

section Batch

variable {Y C W G : Type} [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]
  [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [AddCommGroup W]
  [Fintype G] [DecidableEq G] [Fintype U] [DecidableEq U]
  (A : C → Finset Y) (route : X → Fin k → C ⊕ Y)

/-- Charge a user's hidden exceptions only on lanes reaching that user.
The common hidden register may correlate the users. The allowance for the
table embedding is charged once per lane, even when several users match. -/
theorem owners_trace_le_forbidden (ha : ∀ c, (A c).Nonempty)
    (read : (C → Y) → X → Fin k → W) (locality : LocalRead (footprint route) read)
    (real : G → (C → Y) → X → Fin k → W) (owners : X → Fin k → Finset U)
    (hit : U → G → X → Fin k → Bool)
    (ok : ∀ g x i, (∀ u ∈ owners x i, hit u g x i = false) → ∀ f, real g f x i = read f x i)
    (δ : U → ℝ) (rate : ∀ x i u, u ∈ owners x i →
      ((Finset.univ.filter fun g => hit u g x i = true).card : ℝ) / Fintype.card G ≤ δ u)
    {ρ : Matrix ((X × (Fin k → W)) × (C → Y)) ((X × (Fin k → W)) × (C → Y)) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read real) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace.re ≤
      4 * (∑ u, ownerMass owners ρ u * δ u) +
        4 * ∑ x, inputTrace ρ x * ∑ i, laneForbidden A route x i := by
  let H (x : X) (i : Fin k) (u : U) := Finset.univ.filter fun g => hit u g x i = true
  let B (x : X) (i : Fin k) := (owners x i).biUnion (H x i)
  let event (g : G) (x : X) (i : Fin k) := decide (g ∈ B x i)
  have agree : ∀ g x i, event g x i = false → ∀ f, real g f x i = read f x i := by
    intro g x i h
    apply ok
    intro u hu
    by_contra! he
    have hg : g ∈ B x i := Finset.mem_biUnion.mpr
      ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using he⟩⟩
    simp [event, hg] at h
  let cost (x : X) (i : Fin k) := 4 * (∑ u ∈ owners x i, δ u) + 4 * laneForbidden A route x i
  refine (weighted_lanes_trace_le_forbidden A route ha read locality real event
    agree cost ?_ hρ).trans_eq ?_
  · intro x i
    have he : (Finset.univ.filter fun g => event g x i = true) = B x i := by
      ext; simp [event]
    rw [he]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans ?_ (Finset.sum_le_sum (rate x i))
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show (B x i).card ≤ ∑ u ∈ owners x i, (H x i u).card from
      Finset.card_biUnion_le)
  · rw [sum_ownerMass_mul]
    simp only [cost, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    simp only [Finset.mul_sum, mul_left_comm (4 : ℝ)]

/-- The linear form in overlap loss follows by dropping the squared correction. -/
theorem owners_trace_le (ha : ∀ c, (A c).Nonempty)
    (read : (C → Y) → X → Fin k → W) (locality : LocalRead (footprint route) read)
    (real : G → (C → Y) → X → Fin k → W) (owners : X → Fin k → Finset U)
    (hit : U → G → X → Fin k → Bool)
    (ok : ∀ g x i, (∀ u ∈ owners x i, hit u g x i = false) → ∀ f, real g f x i = read f x i)
    (δ : U → ℝ) (rate : ∀ x i u, u ∈ owners x i →
      ((Finset.univ.filter fun g => hit u g x i = true).card : ℝ) / Fintype.card G ≤ δ u)
    {ρ : Matrix ((X × (Fin k → W)) × (C → Y)) ((X × (Fin k → W)) × (C → Y)) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read real) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace.re ≤
      4 * (∑ u, ownerMass owners ρ u * δ u) +
        8 * ∑ x, inputTrace ρ x * ∑ i, laneLoss A route x i := by
  refine (owners_trace_le_forbidden A route ha read locality real owners hit ok δ rate hρ).trans ?_
  apply add_le_add_right
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm, mul_left_comm (8 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (inputTrace_nonneg hρ x)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [laneForbidden_eq]
  linarith only [sq_nonneg (laneLoss A route x i)]

omit [Fintype U] [DecidableEq U] in
/-- A common exception rate costs only the maximum number of matching
users per lane. This permits noninjective tags and arbitrary shared randomness. -/
theorem owners_trace_le_of_multiplicity_forbidden [Finite U] (ha : ∀ c, (A c).Nonempty)
    (read : (C → Y) → X → Fin k → W) (locality : LocalRead (footprint route) read)
    (real : G → (C → Y) → X → Fin k → W) (owners : X → Fin k → Finset U)
    (hit : U → G → X → Fin k → Bool)
    (ok : ∀ g x i, (∀ u ∈ owners x i, hit u g x i = false) → ∀ f, real g f x i = read f x i)
    {d : ℕ} (hd : ∀ x i, (owners x i).card ≤ d)
    {δ p : ℝ} (hδ : 0 ≤ δ) (rate : ∀ x i u, u ∈ owners x i →
      ((Finset.univ.filter fun g => hit u g x i = true).card : ℝ) / Fintype.card G ≤ δ)
    (loss : ∀ x i, laneForbidden A route x i ≤ p)
    {ρ : Matrix ((X × (Fin k → W)) × (C → Y)) ((X × (Fin k → W)) × (C → Y)) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read real) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace.re ≤
      ρ.trace.re * (k * (4 * d * δ + 4 * p)) := by
  classical
  let : Fintype U := Fintype.ofFinite U
  refine (owners_trace_le_forbidden A route ha read locality real owners hit ok
    (fun _ => δ) rate hρ).trans ?_
  have hl : (∑ x, inputTrace ρ x * ∑ i, laneForbidden A route x i) ≤ ρ.trace.re * (k * p) := by
    rw [← sum_inputTrace, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (inputTrace_nonneg hρ x)
    exact (Finset.sum_le_sum fun i _ => loss x i).trans_eq (by simp)
  rw [← Finset.sum_mul]
  have hm := mul_le_mul_of_nonneg_right (sum_ownerMass_le owners ρ hd hρ) hδ
  linarith only [hl, hm]

omit [Fintype U] [DecidableEq U] in
/-- Multiplicity bound with linear overlap loss. -/
theorem owners_trace_le_of_multiplicity [Finite U] (ha : ∀ c, (A c).Nonempty)
    (read : (C → Y) → X → Fin k → W) (locality : LocalRead (footprint route) read)
    (real : G → (C → Y) → X → Fin k → W) (owners : X → Fin k → Finset U)
    (hit : U → G → X → Fin k → Bool)
    (ok : ∀ g x i, (∀ u ∈ owners x i, hit u g x i = false) → ∀ f, real g f x i = read f x i)
    {d : ℕ} (hd : ∀ x i, (owners x i).card ≤ d)
    {δ p : ℝ} (hδ : 0 ≤ δ) (rate : ∀ x i u, u ∈ owners x i →
      ((Finset.univ.filter fun g => hit u g x i = true).card : ℝ) / Fintype.card G ≤ δ)
    (loss : ∀ x i, laneLoss A route x i ≤ p)
    {ρ : Matrix ((X × (Fin k → W)) × (C → Y)) ((X × (Fin k → W)) × (C → Y)) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read real) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace.re ≤
      ρ.trace.re * (k * (4 * d * δ + 8 * p)) := by
  rw [show 8 * p = 4 * (2 * p) by ring]
  refine owners_trace_le_of_multiplicity_forbidden A route ha read locality real owners hit ok
    hd hδ rate ?_ hρ
  intro x i
  rw [laneForbidden_eq]
  linarith only [loss x i, sq_nonneg (laneLoss A route x i)]

/-- For distinct public tags, a uniform tuple of hidden user values costs
the single-user rate per lane. The input state can mix or superpose users.
Each lane may depend on all hidden values on a hit. Outside the selected
user's hit event its answer must agree with the local reference read. -/
theorem tagged_trace_le_forbidden [Nonempty G]
    (ha : ∀ c, (A c).Nonempty)
    (read : (C → Y) → X → Fin k → W) (locality : LocalRead (footprint route) read)
    (real : (U → G) → (C → Y) → X → Fin k → W)
    {tag : U → T} (ht : Function.Injective tag) (addr : X → Fin k → T)
    (hit : U → G → X → Fin k → Bool)
    (ok : ∀ g x i, (∀ u, tag u = addr x i → hit u (g u) x i = false) →
      ∀ f, real g f x i = read f x i)
    {δ p : ℝ} (hδ : 0 ≤ δ) (rate : ∀ x i u, tag u = addr x i →
      ((Finset.univ.filter fun z => hit u z x i = true).card : ℝ) / Fintype.card G ≤ δ)
    (loss : ∀ x i, laneForbidden A route x i ≤ p)
    {ρ : Matrix ((X × (Fin k → W)) × (C → Y)) ((X × (Fin k → W)) × (C → Y)) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read real) *
      tensorColumn (AllowedTable.uniformState (U → G)).ofLp) ρ).trace.re ≤
      ρ.trace.re * (k * (4 * δ + 4 * p)) := by
  classical
  refine (owners_trace_le_of_multiplicity_forbidden A route ha read locality real
    (tagOwners tag addr)
    (fun u g => hit u (g u)) ?_ (card_tagOwners_le_one ht addr) hδ ?_ loss hρ).trans_eq ?_
  · intro g x i h
    exact ok g x i fun u hu => h u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
  · intro x i u hu
    exact (coordinate_hit_fraction u (fun z => hit u z x i)).le.trans
      (rate x i u (Finset.mem_filter.mp hu).2)
  · simp

/-- Distinct-tag bound with linear overlap loss. -/
theorem tagged_trace_le [Nonempty G]
    (ha : ∀ c, (A c).Nonempty)
    (read : (C → Y) → X → Fin k → W) (locality : LocalRead (footprint route) read)
    (real : (U → G) → (C → Y) → X → Fin k → W)
    {tag : U → T} (ht : Function.Injective tag) (addr : X → Fin k → T)
    (hit : U → G → X → Fin k → Bool)
    (ok : ∀ g x i, (∀ u, tag u = addr x i → hit u (g u) x i = false) →
      ∀ f, real g f x i = read f x i)
    {δ p : ℝ} (hδ : 0 ≤ δ) (rate : ∀ x i u, tag u = addr x i →
      ((Finset.univ.filter fun z => hit u z x i = true).card : ℝ) / Fintype.card G ≤ δ)
    (loss : ∀ x i, laneLoss A route x i ≤ p)
    {ρ : Matrix ((X × (Fin k → W)) × (C → Y)) ((X × (Fin k → W)) × (C → Y)) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read real) *
      tensorColumn (AllowedTable.uniformState (U → G)).ofLp) ρ).trace.re ≤
      ρ.trace.re * (k * (4 * δ + 8 * p)) := by
  rw [show 8 * p = 4 * (2 * p) by ring]
  refine tagged_trace_le_forbidden A route ha read locality real ht addr hit ok hδ rate ?_ hρ
  intro x i
  rw [laneForbidden_eq]
  linarith only [loss x i, sq_nonneg (laneLoss A route x i)]

omit [Fintype U] [DecidableEq U] in
/-- A common hidden hit bound for each owner, with table loss paid only off the hit.
The effective lane rate is the maximum multiplicity times the owner rate. -/
theorem owners_trace_le_of_multiplicity_joint (ha : ∀ c, (A c).Nonempty)
    (read : (C → Y) → X → Fin k → W) (locality : LocalRead (footprint route) read)
    (real : G → (C → Y) → X → Fin k → W) (owners : X → Fin k → Finset U)
    (hit : U → G → X → Fin k → Bool)
    (ok : ∀ g x i, (∀ u ∈ owners x i, hit u g x i = false) → ∀ f, real g f x i = read f x i)
    {d : ℕ} (hd : ∀ x i, (owners x i).card ≤ d)
    {δ p : ℝ} (hδ : 0 ≤ δ) (cap : d * δ ≤ 1)
    (rate : ∀ x i u, u ∈ owners x i →
      ((Finset.univ.filter fun g => hit u g x i = true).card : ℝ) / Fintype.card G ≤ δ)
    (loss : ∀ x i, laneForbidden A route x i ≤ p)
    {ρ : Matrix ((X × (Fin k → W)) × (C → Y)) ((X × (Fin k → W)) × (C → Y)) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read real) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace.re ≤
      ρ.trace.re * (k * (4 * (d * δ + (1 - d * δ) * p))) := by
  let H (x : X) (i : Fin k) (u : U) := Finset.univ.filter fun g => hit u g x i = true
  let B (x : X) (i : Fin k) := (owners x i).biUnion (H x i)
  let E (x : X) := Finset.univ.biUnion (B x)
  let event (g : G) (x : X) := decide (g ∈ E x)
  have agree : ∀ g x, event g x = false → ∀ f, real g f x = read f x := by
    intro g x miss f
    funext i
    apply ok
    intro u hu
    by_contra! he
    have hg : g ∈ E x := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨u, hu,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using he⟩⟩⟩
    simp [event, hg] at miss
  have bound (x : X) : ((Finset.univ.filter fun g => event g x = true).card : ℝ) /
      Fintype.card G ≤ k * (d * δ) := by
    have he : (Finset.univ.filter fun g => event g x = true) = E x := by ext; simp [event]
    rw [he, show (k : ℝ) * (d * δ) = ∑ _i : Fin k, (d : ℝ) * δ by simp]
    refine le_trans (b := ∑ i, ((B x i).card : ℝ) / Fintype.card G) ?_ ?_
    · rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show (E x).card ≤ ∑ i, (B x i).card from Finset.card_biUnion_le)
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (b := ∑ u ∈ owners x i, ((H x i u).card : ℝ) / Fintype.card G) ?_ ?_
    · rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show (B x i).card ≤ ∑ u ∈ owners x i, (H x i u).card from
        Finset.card_biUnion_le)
    refine (Finset.sum_le_sum (rate x i)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd x i) hδ
  refine (override_trace_le_joint A _ _ real event ha locality agree
    (fun _ => k * (d * δ)) bound hρ).trans ?_
  rw [← sum_inputTrace, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (inputTrace_nonneg hρ x)
  have hf : forbiddenMass A (footprint route x) ≤ k * p :=
    (forbiddenMass_le_lanes A route x).trans
      ((Finset.sum_le_sum fun i _ => loss x i).trans_eq (by simp))
  have h₁ := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr cap)
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero, zero_mul, sub_zero, one_mul, zero_add] at hf ⊢
    linarith only [hf]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have h₂ := mul_nonneg (sub_nonneg.mpr hk')
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hδ) (forbiddenMass_nonneg A (footprint route x)))
  linarith only [h₁, h₂]

/-- For distinct tags, the joint rate includes the table cost only on a miss. -/
theorem tagged_trace_le_joint [Nonempty G]
    (ha : ∀ c, (A c).Nonempty)
    (read : (C → Y) → X → Fin k → W) (locality : LocalRead (footprint route) read)
    (real : (U → G) → (C → Y) → X → Fin k → W)
    {tag : U → T} (ht : Function.Injective tag) (addr : X → Fin k → T)
    (hit : U → G → X → Fin k → Bool)
    (ok : ∀ g x i, (∀ u, tag u = addr x i → hit u (g u) x i = false) →
      ∀ f, real g f x i = read f x i)
    {δ p : ℝ} (hδ : 0 ≤ δ) (cap : δ ≤ 1) (rate : ∀ x i u, tag u = addr x i →
      ((Finset.univ.filter fun z => hit u z x i = true).card : ℝ) / Fintype.card G ≤ δ)
    (loss : ∀ x i, laneForbidden A route x i ≤ p)
    {ρ : Matrix ((X × (Fin k → W)) × (C → Y)) ((X × (Fin k → W)) × (C → Y)) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference A read real) *
      tensorColumn (AllowedTable.uniformState (U → G)).ofLp) ρ).trace.re ≤
      ρ.trace.re * (k * (4 * (δ + (1 - δ) * p))) := by
  classical
  refine (owners_trace_le_of_multiplicity_joint A route ha read locality real
    (tagOwners tag addr)
    (fun u g => hit u (g u)) ?_ (card_tagOwners_le_one ht addr) hδ
    (by simpa using cap) ?_ loss hρ).trans_eq ?_
  · intro g x i h
    exact ok g x i fun u hu => h u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
  · intro x i u hu
    exact (coordinate_hit_fraction u (fun z => hit u z x i)).le.trans
      (rate x i u (Finset.mem_filter.mp hu).2)
  · simp

end Batch

end
end Quantum.AllowedTable.Parallel
