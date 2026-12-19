/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.TaggedDepth

/-!
# Parallel search on a tagged oracle

The query is the table addition from the batch comparison. All other operations
are independent of the marked point. Conditional on any fixed hidden value, the
test orthogonal to uniform addresses has the same acceptance probability.
-/

public section
namespace Quantum.AllowedTable.Parallel.TaggedDepth

open Matrix Real Filter
open scoped ComplexOrder Kronecker Topology
noncomputable section

variable {n k : ℕ}

/-- The projection onto uniform addresses preserves the response and table. -/
@[expose] def uniformProj (n k : ℕ) : Matrix (Idx n k) (Idx n k) ℂ :=
  ((Matrix.of (fun _ _ : Addr n => (q n : ℂ))) ⊗ₖ (1 : Matrix (Bits k) (Bits k) ℂ)) ⊗ₖ
    (1 : Matrix (Empty → Unit) (Empty → Unit) ℂ)

theorem uniformProj_star (n k : ℕ) : (uniformProj n k)ᴴ = uniformProj n k := by
  unfold uniformProj
  rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one]
  congr 2
  ext
  simp

theorem uniformProj_sq (n k : ℕ) : uniformProj n k * uniformProj n k = uniformProj n k := by
  unfold uniformProj
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  congr 2
  ext
  simp [Matrix.mul_apply, q, Addr]
  have h : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  field_simp

/-- Address diffusion, applied once after each coherent batch. -/
@[expose] def diffusion (n k : ℕ) : Matrix (Idx n k) (Idx n k) ℂ :=
  uniformProj n k + uniformProj n k - 1

theorem diffusion_isometry (n k : ℕ) : (diffusion n k)ᴴ * diffusion n k = 1 := by
  simp only [diffusion, conjTranspose_sub, conjTranspose_add, uniformProj_star,
    conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    uniformProj_sq, Matrix.one_mul, Matrix.mul_one]
  abel

theorem project_apply (v : EuclideanSpace ℂ (Idx n k)) (x : Addr n)
    (b : Bits k) (f : Empty → Unit) :
    (uniformProj n k •ᵥ v).ofLp ((x, b), f) =
      q n * ∑ z, v.ofLp ((z, b), f) := by
  simp [uniformProj, mulVec, dotProduct, Fintype.sum_prod_type,
    kroneckerMap, Matrix.one_apply, ite_mul, mul_ite, Finset.mul_sum]

/-- Sign of the tensor product of minus responses. -/
@[expose] def sign (b : Bits k) : ℂ := if ∑ i, b i = 0 then 1 else -1

/-- All response bits are in minus states and the address starts uniform. -/
@[expose] def start (n k : ℕ) : EuclideanSpace ℂ (Idx n k) :=
  WithLp.toLp 2 fun p => sign p.1.2 * Quantum.cellAmp (Idx n k)

theorem start_norm (n k : ℕ) : ‖start n k‖ ^ 2 = 1 := by
  have h (p : Idx n k) : ‖(start n k).ofLp p‖ ^ 2 = (Fintype.card (Idx n k) : ℝ)⁻¹ := by
    have hs : ‖sign p.1.2‖ = 1 := by unfold sign; split <;> simp
    change ‖sign p.1.2 * Quantum.cellAmp (Idx n k)‖ ^ 2 = _
    rw [norm_mul, hs, one_mul]
    exact norm_sq_ofLp_uniformState p
  rw [EuclideanSpace.norm_sq_eq]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

/-- A state at angle φ from the initial address superposition. -/
@[expose] def state (k : ℕ) (a : Addr n) (φ : ℝ) : EuclideanSpace ℂ (Idx n k) :=
  WithLp.toLp 2 fun p => (wave a p.1.1 φ : ℂ) * (start n k).ofLp p

theorem state_zero (k : ℕ) (a : Addr n) : state k a 0 = start n k := by
  obtain ⟨hs,hc⟩ := nonzero n
  ext ⟨⟨x,b⟩,f⟩
  simp [state, wave, hs, hc]

theorem project_state (k : ℕ) (a : Addr n) (φ : ℝ) :
    uniformProj n k •ᵥ state k a φ = (cos φ : ℂ) • start n k := by
  ext ⟨⟨x,b⟩,f⟩
  rw [project_apply]
  change (q n : ℂ) * (∑ z, (wave a z φ : ℂ) * (sign b * Quantum.cellAmp (Idx n k))) =
    (cos φ : ℂ) * (sign b * Quantum.cellAmp (Idx n k))
  rw [← Finset.sum_mul, ← mul_assoc, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← avg_wave a φ]
  rfl

theorem diffusion_state (k : ℕ) (a : Addr n) (φ : ℝ) :
    diffusion n k •ᵥ state k a φ = state k a (-φ) := by
  have h (x : Addr n) : cos φ + cos φ - wave a x φ = wave a x (-φ) := by
    obtain ⟨hs,hc⟩ := nonzero n
    unfold wave
    split <;> rw [← sub_eq_add_neg] <;>
      simp only [sin_add, sin_sub, cos_add, cos_sub] <;> field_simp <;> ring
  rw [diffusion, sub_applyVec, add_applyVec, project_state, one_applyVec]
  ext p
  change (cos φ : ℂ) * (start n k).ofLp p + (cos φ : ℂ) * (start n k).ofLp p -
    (wave a p.1.1 φ : ℂ) * (start n k).ofLp p =
    (wave a p.1.1 (-φ) : ℂ) * (start n k).ofLp p
  rw [← h]
  push_cast
  ring

theorem read_sign (g : Addr n × Fin k) (f : Empty → Unit) (x : Addr n) (b : Bits k) :
    sign (b - read g f x) = if x = g.1 then -sign b else sign b := by
  rcases g with ⟨a,j⟩
  have bit : (∑ i, b i) = 0 ∨ (∑ i, b i) = 1 :=
    (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _
  by_cases hx : x = a
  · subst x
    rcases bit with h | h <;> simp [sign, read, Finset.sum_sub_distrib, h]
  · simp [sign, read, hx, Ne.symm hx]

/-- A single VCVio table query realizes the marked reflection in the invariant plane. -/
theorem query_state (g : Addr n × Fin k) (φ : ℝ) :
    tableOracle (read g) •ᵥ state k g.1 φ = state k g.1 (-(2 * angle n + φ)) := by
  ext ⟨⟨x,b⟩,f⟩
  rw [ofLp_applyVec, tableOracle_mulVec]
  change (wave g.1 x φ : ℂ) * (sign (b - read g f x) * Quantum.cellAmp (Idx n k)) =
    (wave g.1 x (-(2 * angle n + φ)) : ℂ) * (sign b * Quantum.cellAmp (Idx n k))
  rw [read_sign]
  have h : angle n + -(2 * angle n + φ) = -(angle n + φ) := by ring
  simp only [wave, h, Real.sin_neg, Real.cos_neg]
  by_cases hx : x = g.1 <;> simp [hx, neg_div, neg_mul]

/-- A single batch followed by address diffusion. -/
@[expose] def round (g : Addr n × Fin k) := diffusion n k * tableOracle (read g)

theorem round_isometry (g : Addr n × Fin k) : (round g)ᴴ * round g = 1 := by
  rw [round, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (diffusion n k)ᴴ,
    diffusion_isometry, Matrix.one_mul, conjTranspose_tableOracle_mul_self]

theorem pow_round_start (g : Addr n × Fin k) (d : ℕ) :
    (round g ^ d) •ᵥ start n k = state k g.1 (2 * d * angle n) := by
  induction d with
  | zero => simp [state_zero]
  | succ d ih =>
    rw [pow_succ', mul_applyVec, ih, round, mul_applyVec, query_state, diffusion_state, neg_neg,
      Nat.cast_succ]
    congr 1
    ring

/-- Acceptance of the complement of the uniform-address projector. -/
@[expose] def accept (v : EuclideanSpace ℂ (Idx n k)) := 1 - ‖uniformProj n k •ᵥ v‖ ^ 2

/-- After any number of rounds with the all-zero response table, acceptance is zero. -/
theorem accept_reference_eq_zero (n k d : ℕ) :
    let ref := diffusion n k * tableOracle
      (fun (_ : Empty → Unit) (_ : Addr n) => (0 : Bits k))
    accept ((ref ^ d) •ᵥ start n k) = 0 := by
  intro ref
  let a : Addr n := 0
  have fix : ref •ᵥ start n k = start n k := by
    have e : tableOracle (fun (_ : Empty → Unit) (_ : Addr n) => (0 : Bits k))
        •ᵥ start n k = start n k := by
      ext ⟨⟨x,b⟩,f⟩
      rw [ofLp_applyVec, tableOracle_mulVec]
      simp [tableOracleEquiv, oracleEquiv_symm_apply]
    rw [show ref = diffusion n k * _ from rfl, mul_applyVec, e, ← state_zero k a,
      diffusion_state, neg_zero]
  have same : (ref ^ d) •ᵥ start n k = start n k := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ', mul_applyVec, ih, fix]
  rw [same, accept, ← state_zero k a, project_state, cos_zero, Complex.ofReal_one, one_smul,
    start_norm, sub_self]

theorem accept_run (g : Addr n × Fin k) (d : ℕ) :
    accept ((round g ^ d) •ᵥ start n k) = sin (2 * d * angle n) ^ 2 := by
  rw [pow_round_start, accept, project_state, norm_smul, mul_pow, start_norm, mul_one,
    Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  linarith only [sin_sq_add_cos_sq (2 * d * angle n)]

/-- The success probability averaged over one uniform hidden point. The
same point controls all the oracle calls. -/
@[expose] def success (n k d : ℕ) : ℝ :=
  (Fintype.card (Addr n × Fin k) : ℝ)⁻¹ *
    ∑ g : Addr n × Fin k, accept ((round g ^ d) •ᵥ start n k)

theorem success_eq (n k d : ℕ) [NeZero k] :
    success n k d = ReflectionDepth.success d (angle n) := by
  rw [success, ReflectionDepth.success_eq]
  simp only [accept_run, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

/-- The price of a batch equals the cost of the corresponding plane reflection. -/
theorem rate_eq (n k : ℕ) [NeZero k] :
    k * rate n k = ReflectionDepth.cost (angle n) := by
  rw [rate, ReflectionDepth.cost_eq, sin_sq, q]
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

theorem angle_tendsto : Tendsto angle atTop (𝓝 0) := by
  have hq : Tendsto q atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => q n) atTop (𝓝 0)
    simpa [q] using (tendsto_add_atTop_iff_nat 2).2
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  change Tendsto (fun n => angle n) atTop (𝓝 0)
  simpa [angle, Function.comp_def] using
    (continuous_arcsin.tendsto _).comp (continuous_sqrt.continuousAt.tendsto.comp hq)

/-- The optimal coefficient for this finite family, with width k and depth d,
is d times the number k d of lane evaluations. The necessity already holds
for all sufficiently large address spaces. -/
theorem success_le_iff (k d : ℕ) [NeZero k] (K : ℝ) :
    (∀ᶠ n in atTop, success n k d ≤ K * rate n k) ↔
      (d : ℝ) * (k * d) ≤ K := by
  constructor
  · intro bound
    have hs (x : ℝ) : sin x = sinc x * x := by
      by_cases hx : x = 0
      · simp [hx]
      · rw [sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]
    have h : ∀ᶠ n in atTop,
        (sinc (2 * d * angle n) * d) ^ 2 * k ≤ K * sinc (angle n) ^ 2 := by
      filter_upwards [bound] with n hn
      have hc := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) k)
      rw [mul_assoc K, mul_comm (rate n k), rate_eq, success_eq, ReflectionDepth.success_eq,
        ReflectionDepth.cost_eq, hs (2 * d * angle n), hs (angle n)] at hc
      have hnz : angle n ≠ 0 := by
        intro hz
        exact (nonzero n).1 (by rw [hz, sin_zero])
      apply le_of_mul_le_mul_right _ (show 0 < 4 * angle n ^ 2 by positivity)
      convert hc using 1 <;> ring
    have h₁ := (continuous_sinc.tendsto _).comp
      (angle_tendsto.const_mul (2 * (d : ℝ)))
    have h₂ := (continuous_sinc.tendsto _).comp angle_tendsto
    have he := le_of_tendsto_of_tendsto (((h₁.mul_const (d : ℝ)).pow 2).mul_const (k : ℝ))
      ((h₂.pow 2).const_mul K) h
    convert he using 1 <;> simp; ring
  · intro h
    filter_upwards with n
    rw [success_eq]
    refine ((ReflectionDepth.success_le_iff d _).mpr le_rfl (angle n)).trans ?_
    rw [← rate_eq n k, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by convert h using 1; ring) (by unfold rate; positivity)

/-- A single public tag with a hidden address and lane. -/
abbrev Hidden (n k : ℕ) := Unit → Addr n × Fin k

/-- Born probability of the nonuniform-address outcome. A single uniform
hidden register controls every query. Diffusion and the final projection act
only on the public registers. -/
@[expose] def experiment (n k d : ℕ) (oracle : Hidden n k → (Empty → Unit) → Addr n → Bits k) : ℝ :=
  let I := (1 : Matrix (Hidden n k) (Hidden n k) ℂ)
  let step := (diffusion n k ⊗ₖ I) * blockDiagonal (fun g => tableOracle (oracle g))
  ‖(((1 - uniformProj n k) ⊗ₖ I) * step ^ d) •ᵥ
    (start n k ⊗ᵥ AllowedTable.uniformState (Hidden n k))‖ ^ 2

/-- Orthogonality of the acceptance and rejection outcomes. -/
theorem isStarProjection_uniformProj (n k : ℕ) : IsStarProjection (uniformProj n k) :=
  ⟨uniformProj_sq n k, uniformProj_star n k⟩

/-- Resolve the final norm by hidden blocks, with no intermediate measurement. -/
theorem experiment_eq (n k d : ℕ) [NeZero k]
    (oracle : Hidden n k → (Empty → Unit) → Addr n → Bits k) (p : ℝ)
    (each : ∀ g, accept (((diffusion n k * tableOracle (oracle g)) ^ d) •ᵥ start n k) = p) :
    experiment n k d oracle = p := by
  let M := fun g => diffusion n k * tableOracle (oracle g)
  have iso (g) : (M g)ᴴ * M g = 1 := by
    dsimp only [M]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (diffusion n k)ᴴ,
      diffusion_isometry, Matrix.one_mul, conjTranspose_tableOracle_mul_self]
  have unit (g) (i : ℕ) : ‖(M g ^ i) •ᵥ start n k‖ ^ 2 = 1 := by
    induction i with
    | zero => simp [start_norm]
    | succ i ih => rw [pow_succ' (M g) i, mul_applyVec, norm_applyVec_of_isometry (iso g), ih]
  have block (g) :
      ‖((1 - uniformProj n k) * M g ^ d) •ᵥ start n k‖ ^ 2 = p := by
    rw [mul_applyVec]
    have eq := norm_sq_applyVec_add_norm_sq_one_sub_applyVec (isStarProjection_uniformProj n k)
      ((M g ^ d) •ᵥ start n k)
    rw [unit] at eq
    exact (show _ = accept ((M g ^ d) •ᵥ start n k) by unfold accept; linarith only [eq]).trans
      (each g)
  unfold experiment
  dsimp only
  rw [kronecker_one_eq_blockDiagonal, kronecker_one_eq_blockDiagonal,
    ← blockDiagonal_mul, ← blockDiagonal_pow, ← blockDiagonal_mul,
    norm_sq_blockDiagonal_applyVec_tensorVec]
  change ∑ g : Hidden n k, _ * ‖((1 - uniformProj n k) * M g ^ d) •ᵥ start n k‖ ^ 2 = _
  simp only [norm_sq_ofLp_uniformState, block, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel_left₀ (by positivity) _

/-- The all-zero reference rejects on the same experiment. -/
theorem experiment_reject (n k d : ℕ) [NeZero k] :
    experiment n k d (fun _ _ _ => 0) = 0 :=
  experiment_eq n k d _ _ (fun _ => accept_reference_eq_zero n k d)

/-- Exact acceptance in the tagged experiment at every address count. -/
theorem experiment_success (n k d : ℕ) [NeZero k] :
    experiment n k d (fun g => read (g ())) = success n k d := by
  refine experiment_eq n k d _ _ fun g => ?_
  rw [success_eq, ReflectionDepth.success_eq]
  exact accept_run (g ()) d

/-- At fixed positive width k and depth d, the least uniform multiplier of
the certified per-lane price is dQ, with Q = kd. This holds even if the
estimate is required only for sufficiently large finite address sets. -/
theorem experiment_le_iff (k d : ℕ) [NeZero k] (K : ℝ) :
    (∀ᶠ n in atTop, experiment n k d (fun g => read (g ())) ≤ K * rate n k) ↔
      (d : ℝ) * (k * d) ≤ K := by
  simp only [experiment_success, success_le_iff]

/-- A finite bound for every address count. -/
theorem experiment_le (n k d : ℕ) [NeZero k] :
    experiment n k d (fun g => read (g ())) ≤ (d : ℝ) * (k * d) * rate n k := by
  rw [experiment_success, success_eq]
  refine ((ReflectionDepth.success_le_iff d _).mpr le_rfl (angle n)).trans_eq ?_
  rw [← rate_eq n k]
  ring

private theorem delta_norm (g : Addr n × Fin k) :
    ‖difference (fun _ : Empty => (∅ : Finset Unit)) (fun _ _ => 0)
      read g •ᵥ start n k‖ ^ 2 = k * rate n k := by
  let _ : NeZero k := ⟨Nat.ne_of_gt (Nat.zero_le g.2.val |>.trans_lt g.2.isLt)⟩
  have e : embed (fun _ : Empty => (∅ : Finset Unit)) = 1 := by
    ext f t
    simp [embed, Matrix.one_apply, Subsingleton.elim f t]
  have point (x : Addr n) (b : Bits k) (f : Empty → Unit) :
      ‖(difference (fun _ : Empty => (∅ : Finset Unit)) (fun _ _ => 0) read g
        •ᵥ start n k).ofLp ((x,b),f)‖ ^ 2 =
        if x = g.1 then 4 * (Fintype.card (Idx n k) : ℝ)⁻¹ else 0 := by
    rw [ofLp_applyVec, difference, e, one_kronecker_one, mul_one, one_mul, sub_mulVec,
      Pi.sub_apply, tableOracle_mulVec, tableOracle_mulVec]
    change ‖sign (b - read g f x) * Quantum.cellAmp (Idx n k) -
      sign (b - 0) * Quantum.cellAmp (Idx n k)‖ ^ 2 = _
    rw [read_sign, sub_zero]
    by_cases hx : x = g.1
    · rw [ite_eq_left hx, ite_eq_left hx, ← sub_mul, show -sign b - sign b = -2 * sign b by ring,
        norm_mul, norm_mul, mul_pow, show ‖sign b‖ = 1 by unfold sign; split <;> simp,
        show ‖Quantum.cellAmp (Idx n k)‖ ^ 2 = _ from norm_sq_ofLp_uniformState ((x,b),f)]
      norm_num
    · simp [hx]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type,
    rate_eq, ReflectionDepth.cost_eq, sin_sq]
  simp only [point, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [Idx, Addr, q]
  field_simp

/-- At every finite address count, a proposed batch price is valid exactly when it is at least
`rate n k`. -/
theorem price_iff (n k : ℕ) [NeZero k] (r : ℝ) :
    BatchPrice (fun _ : Empty => (∅ : Finset Unit)) (fun _ : Unit => k)
      (fun (_ : Unit) _ _ _ _ => (0 : ZMod 2))
      (fun _ _ (g : Hidden n k) => read (g ())) r ↔ rate n k ≤ r := by
  constructor
  · intro h
    let v := start n k
    have bound := h () () _ (posSemidef_vecMulVec_self_star v.ofLp)
    have tr : (vecMulVec v.ofLp (star v.ofLp)).trace.re = 1 := by
      simpa [← EuclideanSpace.norm_sq_eq, v, start_norm] using
        trace_mul_vecMulVec_mul_conjTranspose_re (1 : Matrix (Idx n k) (Idx n k) ℂ) v.ofLp
    have he : ‖(blockDiagonal (difference (fun _ : Empty => (∅ : Finset Unit)) (fun _ _ => 0)
        (fun g : Hidden n k => read (g ()))) * tensorColumn (AllowedTable.uniformState
        (Hidden n k)).ofLp) •ᵥ v‖ ^ 2 = k * rate n k := by
      rw [mul_applyVec, tensorColumn_applyVec, norm_sq_blockDiagonal_applyVec_tensorVec]
      have block (g : Hidden n k) :
          ‖difference (fun _ : Empty => (∅ : Finset Unit)) (fun _ _ => 0)
            (fun h : Hidden n k => read (h ())) g •ᵥ v‖ ^ 2 = k * rate n k := delta_norm (g ())
      simp only [block, norm_sq_ofLp_uniformState, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel_left₀ (by positivity) _
    rw [MatrixMap.conj_apply, trace_mul_vecMulVec_mul_conjTranspose_re, tr, one_mul] at bound
    have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    apply le_of_mul_le_mul_left _ hk
    rw [← he, EuclideanSpace.norm_sq_eq]
    exact bound
  · intro h a i ρ hp
    exact (batchPrice_read n k a i ρ hp).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by positivity)) hp.trace_re_nonneg)

end
end Quantum.AllowedTable.Parallel.TaggedDepth
