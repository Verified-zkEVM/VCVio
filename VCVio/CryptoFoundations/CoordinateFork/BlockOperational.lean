/-
Copyright (c) 2026 aryaethn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aryaethn
-/
module

public import ToCslib.Probability.UniformOn
public import VCVio.CryptoFoundations.CoordinateFork
public import VCVio.EvalDist.IndepProduct
public import VCVio.EvalDist.IndepProductMeasure
public import VCVio.OracleComp.Constructions.WithoutReplacement

/-!
# The coordinate-wise extractor with an alphabet and a threshold per coordinate

`blockForkOp` is the coordinate-wise resampling loop of `coordForkOp` for a challenge
`(j : ι) → S j` with an alphabet `S j` and a threshold `k j` at every coordinate `j`, against a
fixed acceptance table `ρ`. It samples a challenge `c₀` and aborts if `ρ` rejects it. Otherwise it
draws the neighbours of `c₀` at every coordinate without replacement (`neighbourPool`) until
`k j - 1` of them are accepted or they run out. It reports how many table entries it looked at.

A run succeeds exactly on the *good* challenges, those accepted with every column holding at least
`k j` accepted challenges (`prEvent_isSome_blockForkOp`). A successful run returns a block star of
accepted challenges (`blockForkOp_success`), and the expected number of lookups is at most
`1 + ∑ j, (k j - 1)` (`lintegral_cost_blockForkOp_le`). With one alphabet and one threshold the loop
is `coordForkOp` (`blockForkOpAt_const` in `CoordinateFork/Operational.lean`).

The loop draws lists of whole challenges, one list per coordinate: the neighbours of `c₀` at
different coordinates all have type `(i : ι) → S i`, so `FinEnum.mPi` sequences them, in the order
of the `FinEnum ι` instance. The pools list the alphabets in the order of their `FinEnum` instances,
so the pools and the sequencing are computable; the loop itself draws without replacement through
`drawUntil`, which is not.

## References

* [Fenzi, G., Moghaddas, H., and Nguyen, N. K., *Lattice-Based Polynomial Commitments: Towards
    Asymptotic and Concrete Efficiency*](https://eprint.iacr.org/2023/846)
-/

public section

open Finset CoordinateWise OracleComp ProbComp MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace OracleComp

/-! ## The error of a block -/

/-- The error of one block, `∑ j, (k j - 1) / |S j|`: the error of the block finder
(`isFinder_blockFinder`, in `CoordinateFork/BlockFinder.lean`) and of the block step with
probabilistic children (`prEvent_child_le_blockChildStep`, in `CoordinateFork/BlockChildren.lean`).
-/
@[expose] noncomputable def blockError {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (k : ι → ℕ) : ℝ≥0∞ :=
  ∑ j, ((k j - 1 : ℕ) : ℝ≥0∞) / (Fintype.card (S j) : ℝ≥0∞)

/-! ## The pool of alternatives -/

/-- The values a coordinate can be resampled to: everything except the one already in use, in the
order of the alphabet's `FinEnum` instance. Coordinate `i` may range over its own alphabet `S i`. -/
@[expose] def altPool {ι : Type} {S : ι → Type} [∀ i, DecidableEq (S i)]
    [∀ i, FinEnum (S i)] (c₀ : (i : ι) → S i) (j : ι) : List (S j) :=
  (FinEnum.toList (S j)).erase (c₀ j)

/-- The coordinate-`j` neighbours of `c₀`: the challenges that replace `c₀ j` by another value. -/
@[expose] def neighbourPool {ι : Type} [DecidableEq ι] {S : ι → Type}
    [∀ i, DecidableEq (S i)] [∀ i, FinEnum (S i)] (c₀ : (i : ι) → S i) (j : ι) :
    List ((i : ι) → S i) :=
  (altPool c₀ j).map (Function.update c₀ j)

section Pools

variable {ι : Type} {T : ι → Type} [∀ i, DecidableEq (T i)] [∀ i, FinEnum (T i)]
  {c : (i : ι) → T i}

theorem nodup_altPool (c : (i : ι) → T i) (j : ι) : (altPool c j).Nodup :=
  FinEnum.nodup_toList.erase _

theorem mem_altPool {j : ι} {x : T j} : x ∈ altPool c j ↔ x ≠ c j := by
  simp [altPool, FinEnum.nodup_toList.mem_erase_iff, FinEnum.mem_toList]

/-- The pool holds the values of `Finset.univ.erase (c j)`, in another order. -/
theorem perm_altPool [∀ i, Fintype (T i)] (c : (i : ι) → T i) (j : ι) :
    (altPool c j).Perm (Finset.univ.erase (c j)).toList :=
  (List.perm_ext_iff_of_nodup (nodup_altPool c j) (Finset.nodup_toList _)).mpr fun x => by
    simp [mem_altPool]

theorem length_altPool [∀ i, Fintype (T i)] (c : (i : ι) → T i) (j : ι) :
    (altPool c j).length = Fintype.card (T j) - 1 := by
  rw [(perm_altPool c j).length_eq, Finset.length_toList,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

variable [DecidableEq ι]

/-- The pool's accepting values are exactly the replacements the deterministic core sees. -/
theorem countP_altPool [∀ i, Fintype (T i)] (ρ : ((i : ι) → T i) → Bool) (c : (i : ι) → T i)
    (j : ι) :
    (altPool c j).countP (fun x => ρ (Function.update c j x)) = (hitSet ρ c j).card := by
  rw [(perm_altPool c j).countP_eq, Finset.countP_toList, hitSet]

theorem nodup_neighbourPool (c : (i : ι) → T i) (j : ι) : (neighbourPool c j).Nodup :=
  (nodup_altPool c j).map (Function.update_injective c j)

theorem length_neighbourPool [∀ i, Fintype (T i)] (c : (i : ι) → T i) (j : ι) :
    (neighbourPool c j).length = Fintype.card (T j) - 1 := by
  rw [neighbourPool, List.length_map, length_altPool]

/-- The members of the pool differ from `c` at `j` and nowhere else. -/
theorem differsOnlyAt_of_mem_neighbourPool {j : ι} {y : (i : ι) → T i}
    (hy : y ∈ neighbourPool c j) : Function.DiffersOnlyAt j c y := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact Function.differsOnlyAt_update fun h => (mem_altPool.mp hx) h.symm

/-- The accepted neighbours are exactly the replacements the deterministic core sees. -/
theorem countP_neighbourPool [∀ i, Fintype (T i)] (ρ : ((i : ι) → T i) → Bool)
    (c : (i : ι) → T i) (j : ι) :
    (neighbourPool c j).countP ρ = (hitSet ρ c j).card := by
  rw [neighbourPool, List.countP_map]
  exact countP_altPool ρ c j

/-- No challenge is a neighbour of the centre at two coordinates. -/
theorem eq_of_mem_neighbourPool {y : (i : ι) → T i} {j j' : ι} (h : y ∈ neighbourPool c j)
    (h' : y ∈ neighbourPool c j') : j = j' :=
  (differsOnlyAt_of_mem_neighbourPool h).coord_eq (differsOnlyAt_of_mem_neighbourPool h')

/-- The centre is not its own neighbour. -/
theorem centre_notMem_neighbourPool (c : (i : ι) → T i) (j : ι) : c ∉ neighbourPool c j :=
  fun h => (differsOnlyAt_of_mem_neighbourPool h).ne rfl

end Pools

/-! ## Per-coordinate costs -/

/-- One coordinate's experiment costs at most `(k - 1) * |S j|` divided by that coordinate's column
count, which is the weight the counting lemma is stated for. Coordinate `i` may range over its own
alphabet `S i`. -/
theorem expectedDraws_hitSet_le {ι : Type} [DecidableEq ι] {S : ι → Type}
    [∀ i, DecidableEq (S i)] [∀ i, Fintype (S i)] {k : ℕ} {ρ : ((i : ι) → S i) → Bool}
    {c₀ : (i : ι) → S i} (hacc : ρ c₀) (j : ι) :
    NegHypergeom.expectedDraws (Fintype.card (S j) - 1) ((hitSet ρ c₀ j).card) (k - 1)
      ≤ ((k - 1 : ℕ) : ℝ≥0∞) * (Fintype.card (S j) : ℝ≥0∞)
          / ((columnCount (fun c => ρ c = true) j c₀ : ℕ) : ℝ≥0∞) := by
  have hcard := card_hitSet_succ hacc j
  rw [Nat.eq_sub_of_add_eq hcard]
  exact NegHypergeom.expectedDraws_resample_le (by omega) (Finset.card_le_univ _)

/-- **The counting step.** Averaged over the sampled challenge, one coordinate's resampling costs
at most `k - 1` lookups. Coordinate `i` may range over its own alphabet `S i`. -/
theorem sum_expectedDraws_le {ι : Type} [DecidableEq ι] [Fintype ι] {S : ι → Type}
    [∀ i, DecidableEq (S i)] [∀ i, Fintype (S i)] (k : ℕ) (ρ : ((i : ι) → S i) → Bool) (j : ι)
    [Nonempty (S j)] :
    ∑ c₀ : (i : ι) → S i, (if ρ c₀ then
        NegHypergeom.expectedDraws (Fintype.card (S j) - 1) ((hitSet ρ c₀ j).card) (k - 1)
      else 0)
      ≤ (k - 1 : ℕ) * Fintype.card ((i : ι) → S i) := by
  refine (ENNReal.mul_le_mul_iff_right (a := Fintype.card (S j)) (by simp) (by simp)).mp ?_
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun c₀ _ => ?_)).trans
    ((CoordinateWise.card_mul_sum_div_columnCount_le_card (accept := fun c => ρ c = true) j
      (((k - 1 : ℕ) : ℝ≥0∞) * Fintype.card (S j))).trans_eq (by ring))
  split_ifs with hacc
  exacts [expectedDraws_hitSet_le hacc j, le_rfl]

variable {ι : Type} [DecidableEq ι] [Fintype ι] [FinEnum ι] {S : ι → Type}
  [∀ j, DecidableEq (S j)] [∀ j, FinEnum (S j)]
variable {k : ι → ℕ} {ρ : ((i : ι) → S i) → Bool} {c₀ : (i : ι) → S i}
  {d : ι → List ((i : ι) → S i)}

/-! ## The loop -/

/-- The resampling loop at one coordinate: draw neighbours of `c₀` without replacement until
`k j - 1` of them are accepted or the pool runs out. -/
@[expose] noncomputable def blockDraws (k : ι → ℕ) (ρ : ((i : ι) → S i) → Bool)
    (c₀ : (i : ι) → S i) (j : ι) : ProbComp (List ((i : ι) → S i)) :=
  drawUntil ρ (k j - 1) (neighbourPool c₀ j)

/-- The accepted neighbours a run collected at coordinate `j`. -/
@[expose] def blockCollected (ρ : ((i : ι) → S i) → Bool) (d : ι → List ((i : ι) → S i))
    (j : ι) : Finset ((i : ι) → S i) :=
  ((d j).filter ρ).toFinset

/-- The loop once the challenge has been drawn: abort on a rejected challenge, and otherwise
resample every coordinate and report what was collected together with the number of table entries
examined. -/
@[expose] noncomputable def blockForkOpAt (k : ι → ℕ) (ρ : ((i : ι) → S i) → Bool)
    (c₀ : (i : ι) → S i) : ProbComp (Option (Finset ((i : ι) → S i)) × ℕ) :=
  if ρ c₀ then do
    let d ← FinEnum.mPi (blockDraws k ρ c₀)
    let cost : ℕ := 1 + ∑ j, (d j).length
    if ∀ j, ((d j).filter ρ).length = k j - 1 then
      return (some (neighbourFamily c₀ (blockCollected ρ d)), cost)
    else return (none, cost)
  else return (none, 1)

/-- The block extractor against a fixed acceptance table. -/
@[expose] noncomputable def blockForkOp [SampleableType ((i : ι) → S i)] (k : ι → ℕ)
    (ρ : ((i : ι) → S i) → Bool) : ProbComp (Option (Finset ((i : ι) → S i)) × ℕ) :=
  ($ᵗ ((i : ι) → S i)) >>= blockForkOpAt k ρ

/-! ## What a run collects -/

omit [Fintype ι] in
theorem mem_support_blockDraws (hd : d ∈ support (FinEnum.mPi (blockDraws k ρ c₀))) (j : ι) :
    d j ∈ support (blockDraws k ρ c₀ j) :=
  FinEnum.mem_support_mPi _ d hd j

omit [Fintype ι] in
/-- The number of accepted neighbours a run drew at coordinate `j`. -/
theorem length_filter_of_mem_support_blockDraws [∀ j, Fintype (S j)]
    (hd : d ∈ support (FinEnum.mPi (blockDraws k ρ c₀))) (j : ι) :
    ((d j).filter ρ).length = min (k j - 1) ((hitSet ρ c₀ j).card) := by
  rw [← List.countP_eq_length_filter, ← countP_neighbourPool]
  exact countP_of_mem_support_drawUntil _ _ _ _ rfl _ (mem_support_blockDraws hd j)

/-- The loop collects as many accepted neighbours as it was asked for, or as many as the
coordinate had. -/
theorem card_blockCollected [∀ j, Fintype (S j)]
    (hd : d ∈ support (FinEnum.mPi (blockDraws k ρ c₀))) (j : ι) :
    (blockCollected ρ d j).card = min (k j - 1) ((hitSet ρ c₀ j).card) := by
  have hnodup : (d j).Nodup := nodup_of_mem_support_drawUntil _ _ _ _ rfl
    (nodup_neighbourPool c₀ j) _ (mem_support_blockDraws hd j)
  rw [blockCollected, List.toFinset_card_of_nodup (hnodup.filter _),
    length_filter_of_mem_support_blockDraws hd j]

theorem mem_neighbourPool_of_mem_blockCollected (hd : d ∈ support (FinEnum.mPi (blockDraws k ρ c₀)))
    {j : ι} {y : (i : ι) → S i} (hy : y ∈ blockCollected ρ d j) : y ∈ neighbourPool c₀ j :=
  mem_of_mem_support_drawUntil _ _ _ _ rfl _ (mem_support_blockDraws hd j) y
    (List.mem_of_mem_filter (List.mem_toFinset.mp hy))

omit [DecidableEq ι] [FinEnum ι] [∀ j, FinEnum (S j)] in
theorem accept_of_mem_blockCollected {j : ι} {y : (i : ι) → S i}
    (hy : y ∈ blockCollected ρ d j) : ρ y = true :=
  List.of_mem_filter (List.mem_toFinset.mp hy)

/-! ## Success and output -/

/-- The challenges on which the loop succeeds: accepted, with every column holding at least `k j`
accepted challenges. -/
@[expose] def blockGoodSet [∀ j, Fintype (S j)] (k : ι → ℕ) (ρ : ((i : ι) → S i) → Bool) :
    Finset ((i : ι) → S i) :=
  Finset.univ.filter fun c =>
    ρ c = true ∧ ∀ j, k j ≤ columnCount (fun c => ρ c = true) j c

omit [∀ j, DecidableEq (S j)] [FinEnum ι] [∀ j, FinEnum (S j)] in
theorem mem_blockGoodSet [∀ j, Fintype (S j)] {c : (i : ι) → S i} :
    c ∈ blockGoodSet k ρ ↔ ρ c = true ∧ ∀ j, k j ≤ columnCount (fun c => ρ c = true) j c := by
  simp [blockGoodSet]

/-- On an accepted centre the loop succeeds exactly when the centre is good. The order the
coordinates were resampled in cannot matter, because the loop stops only on success or on
exhaustion. -/
theorem forall_length_filter_blockDraws_iff [∀ j, Fintype (S j)] (hacc : ρ c₀ = true)
    (hd : d ∈ support (FinEnum.mPi (blockDraws k ρ c₀))) :
    (∀ j, ((d j).filter ρ).length = k j - 1) ↔ c₀ ∈ blockGoodSet k ρ := by
  simp [mem_blockGoodSet, hacc, length_filter_of_mem_support_blockDraws hd,
    ← card_hitSet_succ hacc]

/-- **The output guarantee.** A successful run returns a block star of challenges the table
accepts. -/
theorem blockForkOpAt_success {X : Finset ((i : ι) → S i)} {cost : ℕ}
    (h : (some X, cost) ∈ support (blockForkOpAt k ρ c₀)) :
    IsBlockSpecialSound k X ∧ ∀ c ∈ X, ρ c = true := by
  rw [blockForkOpAt] at h
  split_ifs at h with hacc
  · obtain ⟨d, hd, h⟩ := (mem_support_bind_iff _ _ _).mp h
    dsimp only at h
    split_ifs at h with hcond
    · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨isBlockSpecialSound_neighbourFamily (fun j y hy =>
        differsOnlyAt_of_mem_neighbourPool (mem_neighbourPool_of_mem_blockCollected hd hy))
          fun j => ?_, fun c hc => ?_⟩
      · rw [card_blockCollected hd j, ← length_filter_of_mem_support_blockDraws hd j, hcond j]
      · rcases mem_neighbourFamily.mp hc with rfl | ⟨j, hj⟩
        exacts [hacc, accept_of_mem_blockCollected hj]
    · simp at h
  · simp at h

theorem blockForkOp_success [SampleableType ((i : ι) → S i)] {X : Finset ((i : ι) → S i)}
    {cost : ℕ} (h : (some X, cost) ∈ support (blockForkOp k ρ)) :
    IsBlockSpecialSound k X ∧ ∀ c ∈ X, ρ c = true := by
  rw [blockForkOp, mem_support_bind_iff] at h
  obtain ⟨c₀, -, hAt⟩ := h
  exact blockForkOpAt_success hAt

/-! ## The success probability -/

/-- On a fixed challenge the loop succeeds with certainty or not at all, according to whether that
challenge is good. Which neighbours the resampling happened to draw does not matter. -/
theorem prEvent_isSome_blockForkOpAt [∀ j, Fintype (S j)] (k : ι → ℕ) (ρ : ((i : ι) → S i) → Bool)
    (c₀ : (i : ι) → S i) :
    Pr{let r ← blockForkOpAt k ρ c₀}[r.1.isSome] = if c₀ ∈ blockGoodSet k ρ then 1 else 0 := by
  have h r (hr : r ∈ support (blockForkOpAt k ρ c₀)) : r.1.isSome ↔ c₀ ∈ blockGoodSet k ρ := by
    rw [blockForkOpAt] at hr
    split_ifs at hr with hacc
    · obtain ⟨d, hd, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      rw [← forall_length_filter_blockDraws_iff hacc hd]
      dsimp only at hr
      split_ifs at hr with hcond <;> simp_all
    · simp_all [mem_blockGoodSet]
  split_ifs with hgood
  · exact prEvent_eq_one_of_forall_mem_support _ _ fun r hr => (h r hr).2 hgood
  · exact prEvent_eq_zero_of_forall_mem_support _ _ fun r hr => mt (h r hr).1 hgood

/-- **The success probability.** The loop succeeds exactly as often as the challenge is good. -/
theorem prEvent_isSome_blockForkOp [∀ j, Fintype (S j)] [SampleableType ((i : ι) → S i)] (k : ι → ℕ)
    (ρ : ((i : ι) → S i) → Bool) :
    Pr{let r ← blockForkOp k ρ}[r.1.isSome]
      = ((blockGoodSet k ρ).card : ℝ≥0∞) / Fintype.card ((i : ι) → S i) := by
  rw [blockForkOp, prEvent_bind_eq_sum_fintype]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, prEvent_isSome_blockForkOpAt]
  simp [div_eq_mul_inv]

/-! ## The expected number of lookups -/

/-- The loop's expected cost at a fixed challenge: one lookup for the challenge itself, and then
one negative hypergeometric experiment per coordinate. -/
theorem lintegral_cost_blockForkOpAt [∀ j, Fintype (S j)] (k : ι → ℕ) (ρ : ((i : ι) → S i) → Bool)
    (c₀ : (i : ι) → S i) :
    ∫⁻ n, (n : ℝ≥0∞) ∂𝒟[Prod.snd <$> blockForkOpAt k ρ c₀]
      = if ρ c₀ = true then
          1 + ∑ j, NegHypergeom.expectedDraws (Fintype.card (S j) - 1) ((hitSet ρ c₀ j).card)
            (k j - 1)
        else 1 := by
  -- The statement observes only the counter; the draws are integrated with discrete lists.
  let _ : MeasurableSpace (List ((i : ι) → S i)) := ⊤
  have hsnd : Prod.snd <$> blockForkOpAt k ρ c₀ = if ρ c₀ = true then
      (fun d => 1 + ∑ j, (d j).length) <$> FinEnum.mPi (blockDraws k ρ c₀) else pure 1 := by
    simp only [blockForkOpAt, apply_ite (Prod.snd <$> ·), map_bind, map_pure, ite_self,
      bind_pure_comp]
  rw [hsnd]
  split_ifs
  · rw [lintegral_evalDist_map_of_discrete]
    push_cast
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ fun _ _ => .of_discrete]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [FinEnum.lintegral_evalDist_mPi_coord _ (fun _ => measure_univ) j
        (fun l : List ((i : ι) → S i) => (l.length : ℝ≥0∞)) .of_discrete,
      ← lintegral_evalDist_map_of_discrete _ List.length fun n : ℕ => (n : ℝ≥0∞),
      blockDraws, lintegral_evalDist_length_drawUntil _ _ _ _ rfl, length_neighbourPool,
      countP_neighbourPool]
  · simp

/-- **The expected-query clause.** The loop looks at one table entry for the sampled challenge and,
on average, at most `k j - 1` further entries at coordinate `j`. -/
theorem lintegral_cost_blockForkOp_le [SampleableType ((i : ι) → S i)]
    (k : ι → ℕ) (ρ : ((i : ι) → S i) → Bool) :
    ∫⁻ n, (n : ℝ≥0∞) ∂𝒟[Prod.snd <$> blockForkOp k ρ]
      ≤ 1 + ∑ j, ((k j - 1 : ℕ) : ℝ≥0∞) := by
  have : ∀ j, Nonempty (S j) := Classical.nonempty_pi.mp inferInstance
  let _ : MeasurableSpace ((i : ι) → S i) := ⊤
  rw [blockForkOp, map_bind, lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
    SampleableType.evalDist_uniformSample, lintegral_uniformOn_univ]
  have hsplit (c₀ : (i : ι) → S i) :
      ∫⁻ n, (n : ℝ≥0∞) ∂𝒟[Prod.snd <$> blockForkOpAt k ρ c₀] = 1 + ∑ j, if ρ c₀ then
        NegHypergeom.expectedDraws (Fintype.card (S j) - 1) ((hitSet ρ c₀ j).card) (k j - 1)
      else 0 := by
    rw [lintegral_cost_blockForkOpAt]
    split_ifs <;> simp
  simp only [hsplit]
  refine ENNReal.div_le_of_le_mul ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm, add_mul, Finset.sum_mul]
  exact add_le_add (by simp) (Finset.sum_le_sum fun j _ => sum_expectedDraws_le (k j) ρ j)

end OracleComp
