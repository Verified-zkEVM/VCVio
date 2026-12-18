/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.Quantum.Oracle.Permutation.DuplexSplitMean
public import VCVio.Quantum.Oracle.Permutation.CombesExtension


/-!
# Lemma C, concentration half (draft §7.8)

The concentration half of Lemma C, from `McDiarmid.combes_union` (`CombesExtension.lean`) and
`lemmaC_mean` (`DuplexSplitMean.lean`). Uses the same `ρ` (`Fintype.card Cap`), `β_h(B)` (the
fraction of `y` with `(y, orbit vector of `h` from `y.2`) ∈ B`, matching `lemmaC_mean`'s
statement) and squeeze-vector (`OrbitMean.orbVec Prod.snd`, Lemma A's object) as `lemmaC_mean`.

* `orbVec_congr` (**1a**): if `h` and `h'` agree on the first `n` orbit points of `c` under `h`
  (`(Prod.snd ∘ h)^[j] c` for `j < n`), their orbit vectors from `c` agree.
* `betaH`: `β_h(B)`, as in `lemmaC_mean`, for a fixed `h`.
* `betaH_bdd_diff` (**1b**): on `Y := {h | every depth-`L` in-tree of `Prod.snd ∘ h` has `≤ M`
  points}` (as in `inTree_tail_target`), for `h ∈ Y` and any `h'`,
  `|β_h(B) - β_{h'}(B)| ≤ wdist (fun _ ↦ M / ρ) h h'`. A point `c` where the two orbit vectors
  differ has, by `orbVec_congr`'s contrapositive, some point of its depth-`(n-1)` in-tree (under
  `Prod.snd ∘ h`) where `h ≠ h'`; since `h ∈ Y` and `L ≥ n - 1`, each such in-tree has `≤ M`
  points, so the bad `c`'s are at most `M` for each point of disagreement.
* `lemmaC_concentration` (**1c**): with `p_tree` the bound of `inTree_tail_target`, `L ≥ n - 1`,
  `M ≥ 2 + (n+1)² / ρ`, `p_tree ≤ 1/2`, and a family `B` of at most `2^ℓ` sets each of density
  `≤ 1`, the fraction of `h` with some `B` in the family having
  `β_h(B) > β_B + (n+1)²/(2ρ) + M √((ℓ+λ) log 2 / (2ρ)) + 2 p_tree M` is at most
  `p_tree + 2^(-λ)`. `combes_union_fun` applied to the family `β_· (B)` at
  `ε := p M + M √((ℓ+λ) log 2 / (2ρ))` gives the bound on the event
  `∃ B, β_h(B) - avg_Y (β_· B) ≥ ε`; `lemmaC_mean` and `p ≤ p_tree ≤ 1/2` bound `avg_Y (β_· B)`
  by `β_B + (n+1)²/(2ρ) + p M`, which (using `p ≤ p_tree`) is enough to contain the target event.

## References

* Aria Naraghi, *Post-quantum soundness of leanVM*, draft v0.10, §7.8, Lemma C.
-/

public section

namespace Quantum

open McDiarmid

variable {Rate Cap : Type} [Zero Rate] [Fintype Rate] [DecidableEq Rate] [Nonempty Rate]
  [Fintype Cap] [DecidableEq Cap] [Nonempty Cap]

/-! ## 1a: orbit agreement -/

/-- **Orbit agreement.** If `h` and `h'` agree at the first `n` orbit points of `c` under `h`
(`(Prod.snd ∘ h)^[j] c` for `j < n`), their orbit vectors from `c` (of length `n`) agree. -/
theorem orbVec_congr (h h' : Cap → Rate × Cap) :
    ∀ (n : ℕ) (c : Cap), (∀ j < n, h ((Prod.snd ∘ h)^[j] c) = h' ((Prod.snd ∘ h)^[j] c)) →
      OrbitMean.orbVec Prod.snd h c n = OrbitMean.orbVec Prod.snd h' c n := by
  intro n
  induction n with
  | zero => intro c _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro c hagree
    have h0 : h c = h' c := hagree 0 (by omega)
    rw [OrbitMean.orbVec_succ, OrbitMean.orbVec_succ, h0]
    congr 1
    apply ih
    intro j hj
    have hstep := hagree (j + 1) (by omega)
    simpa [Function.iterate_succ_apply, h0] using hstep

/-! ## `β_h(B)`, and `Y` -/

/-- `β_h(B)`: the fraction of `y : Rate × Cap` whose group vector, `y` followed by the orbit
vector of `h` from `y.2`, lies in `B` (as in `lemmaC_mean`). -/
noncomputable def betaH {n : ℕ} (B : Finset (Fin (n + 1) → Rate × Cap)) (h : Cap → Rate × Cap) :
    ℝ :=
  ((Finset.univ.filter fun y : Rate × Cap ↦
      (Fin.cons y (OrbitMean.orbVec Prod.snd h y.2 n) : Fin (n + 1) → Rate × Cap) ∈ B).card :
        ℝ) / Fintype.card (Rate × Cap)

theorem betaH_nonneg {n : ℕ} (B : Finset (Fin (n + 1) → Rate × Cap)) (h : Cap → Rate × Cap) :
    0 ≤ betaH B h :=
  div_nonneg (by positivity) (by positivity)

theorem betaH_le_one {n : ℕ} (B : Finset (Fin (n + 1) → Rate × Cap)) (h : Cap → Rate × Cap) :
    betaH B h ≤ 1 := by
  rw [betaH, div_le_one (by positivity)]
  exact_mod_cast Finset.card_le_univ _

/-- `Y`: the functions `h` all of whose depth-`L` in-trees of `Prod.snd ∘ h` have `≤ M` points
(the event of `inTree_tail_target`). -/
noncomputable def concY (L M : ℕ) : Finset (Cap → Rate × Cap) :=
  Finset.univ.filter fun h ↦ ∀ c, (inTreeOf (Prod.snd ∘ h) L c).card ≤ M

theorem mem_concY {L M : ℕ} {h : Cap → Rate × Cap} :
    h ∈ concY (Rate := Rate) L M ↔ ∀ c, (inTreeOf (Prod.snd ∘ h) L c).card ≤ M := by
  simp [concY]

/-! ## 1b: bounded differences on `Y` -/

/-- **Bounded differences on `Y`** (draft §7.8). `L ≥ n - 1`. For `h ∈ concY L M` and any `h'`,
`β_h(B)` and `β_{h'}(B)` differ by at most `wdist (fun _ ↦ M/ρ) h h'`. -/
theorem betaH_bdd_diff {n L M : ℕ} (hL : n - 1 ≤ L) (B : Finset (Fin (n + 1) → Rate × Cap))
    {h : Cap → Rate × Cap} (hY : h ∈ concY (Rate := Rate) L M) (h' : Cap → Rate × Cap) :
    |betaH B h - betaH B h'| ≤
      wdist (fun _ ↦ (M : ℝ) / Fintype.card Cap)
        h h' := by
  classical
  set Fh : Cap → Cap := Prod.snd ∘ h with hFh
  set Delta : Finset Cap := Finset.univ.filter fun c' ↦ h c' ≠ h' c' with hDelta
  set BadC : Finset Cap :=
    Finset.univ.filter fun c ↦
      OrbitMean.orbVec Prod.snd h c n ≠ OrbitMean.orbVec Prod.snd h' c n with hBadC
  -- Claim A: a bad `c` is in the depth-`(n-1)` in-tree of some point of `Delta`.
  have hclaimA : BadC ⊆ Delta.biUnion (inTreeOf Fh (n - 1)) := by
    intro c hc
    rw [hBadC, Finset.mem_filter] at hc
    by_contra hcon
    apply hc.2
    refine orbVec_congr h h' n c fun j hj ↦ ?_
    by_contra hne
    apply hcon
    rw [Finset.mem_biUnion]
    refine ⟨Fh^[j] c, ?_, ?_⟩
    · rw [hDelta, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hne⟩
    · rw [mem_inTreeOf_iff]; exact ⟨j, by omega, rfl⟩
  -- Claim B: each such in-tree has `≤ M` points, since `h ∈ Y` and `L ≥ n - 1`.
  have hclaimB : ∀ c' ∈ Delta, (inTreeOf Fh (n - 1) c').card ≤ M := by
    intro c' _
    have hsub : inTreeOf Fh (n - 1) c' ⊆ inTreeOf Fh L c' := by
      intro c hc
      rw [mem_inTreeOf_iff] at hc ⊢
      obtain ⟨a, ha, he⟩ := hc
      exact ⟨a, by omega, he⟩
    exact (Finset.card_le_card hsub).trans (mem_concY.mp hY c')
  -- Claim C: `BadC.card ≤ Delta.card * M`.
  have hclaimC : (BadC.card : ℝ) ≤ (Delta.card : ℝ) * M := by
    have h1 : BadC.card ≤ ∑ c' ∈ Delta, (inTreeOf Fh (n - 1) c').card :=
      (Finset.card_le_card hclaimA).trans Finset.card_biUnion_le
    have h2 : ∑ c' ∈ Delta, (inTreeOf Fh (n - 1) c').card ≤ ∑ _c' ∈ Delta, M :=
      Finset.sum_le_sum hclaimB
    rw [Finset.sum_const, smul_eq_mul] at h2
    calc (BadC.card : ℝ) ≤ ((∑ c' ∈ Delta, (inTreeOf Fh (n - 1) c').card : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ ((Delta.card * M : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (Delta.card : ℝ) * M := by push_cast; ring
  -- the indicator sums `S1`, `S2`, and `T` (the points with `y.2` bad)
  set S1 : Finset (Rate × Cap) := Finset.univ.filter fun y ↦
      (Fin.cons y (OrbitMean.orbVec Prod.snd h y.2 n) : Fin (n + 1) → Rate × Cap) ∈ B with hS1
  set S2 : Finset (Rate × Cap) := Finset.univ.filter fun y ↦
      (Fin.cons y (OrbitMean.orbVec Prod.snd h' y.2 n) : Fin (n + 1) → Rate × Cap) ∈ B with hS2
  set T : Finset (Rate × Cap) := Finset.univ.filter fun y ↦ y.2 ∈ BadC with hT
  have hagree : ∀ y : Rate × Cap, y ∉ T → (y ∈ S1 ↔ y ∈ S2) := by
    intro y hy
    rw [hT, Finset.mem_filter, not_and] at hy
    have heq : y.2 ∉ BadC := hy (Finset.mem_univ _)
    have heq2 : OrbitMean.orbVec Prod.snd h y.2 n = OrbitMean.orbVec Prod.snd h' y.2 n := by
      by_contra hne
      exact heq (by rw [hBadC, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hne⟩)
    rw [hS1, hS2, Finset.mem_filter, Finset.mem_filter, heq2]
  have hS1sub : S1 ⊆ S2 ∪ T := fun y hy ↦ by
    by_cases hyT : y ∈ T
    · exact Finset.mem_union_right _ hyT
    · exact Finset.mem_union_left _ ((hagree y hyT).mp hy)
  have hS2sub : S2 ⊆ S1 ∪ T := fun y hy ↦ by
    by_cases hyT : y ∈ T
    · exact Finset.mem_union_right _ hyT
    · exact Finset.mem_union_left _ ((hagree y hyT).mpr hy)
  have hcard1 : S1.card ≤ S2.card + T.card :=
    (Finset.card_le_card hS1sub).trans (Finset.card_union_le _ _)
  have hcard2 : S2.card ≤ S1.card + T.card :=
    (Finset.card_le_card hS2sub).trans (Finset.card_union_le _ _)
  have hTcard : (T.card : ℝ) = Fintype.card Rate * (BadC.card : ℝ) := by
    have hTeq : T = (Finset.univ : Finset Rate) ×ˢ BadC := by
      rw [hT]; ext y; simp [Finset.mem_product]
    rw [hTeq, Finset.card_product, Finset.card_univ]
    push_cast; ring
  have hnumdiff : |(S1.card : ℝ) - S2.card| ≤ (T.card : ℝ) := by
    rw [abs_le]
    have hc1 : (S1.card : ℝ) ≤ (S2.card : ℝ) + (T.card : ℝ) := by exact_mod_cast hcard1
    have hc2 : (S2.card : ℝ) ≤ (S1.card : ℝ) + (T.card : ℝ) := by exact_mod_cast hcard2
    constructor <;> linarith
  have hwdist : wdist (fun _ ↦ (M : ℝ) / Fintype.card Cap) h h' =
      (Delta.card : ℝ) * ((M : ℝ) / Fintype.card Cap) := by
    have heq2 : (fun i : Cap ↦ if h i = h' i then (0 : ℝ) else (M : ℝ) / Fintype.card Cap) =
        (fun i : Cap ↦ if h i ≠ h' i then (M : ℝ) / Fintype.card Cap else 0) := by
      funext i; by_cases hi : h i = h' i <;> simp [hi]
    unfold wdist
    simp only [heq2]
    rw [← Finset.sum_filter, ← hDelta, Finset.sum_const, nsmul_eq_mul]
  have hrhopos : (0 : ℝ) < Fintype.card Cap := by exact_mod_cast Fintype.card_pos
  have hratepos : (0 : ℝ) < Fintype.card Rate := by exact_mod_cast Fintype.card_pos
  have hβdiff : betaH B h - betaH B h' = ((S1.card : ℝ) - S2.card) / Fintype.card (Rate × Cap) := by
    rw [betaH, betaH, hS1, hS2, div_sub_div_same]
  calc |betaH B h - betaH B h'| = |((S1.card : ℝ) - S2.card) / Fintype.card (Rate × Cap)| := by
        rw [hβdiff]
    _ = |(S1.card : ℝ) - S2.card| / Fintype.card (Rate × Cap) := by
        rw [abs_div]; congr 1; exact abs_of_nonneg (by positivity)
    _ ≤ (T.card : ℝ) / Fintype.card (Rate × Cap) := by
        gcongr
    _ = (BadC.card : ℝ) / Fintype.card Cap := by
        rw [hTcard]
        push_cast [Fintype.card_prod]
        rw [mul_div_mul_left _ _ hratepos.ne']
    _ ≤ (Delta.card : ℝ) * M / Fintype.card Cap := by
        gcongr
    _ = (Delta.card : ℝ) * ((M : ℝ) / Fintype.card Cap) := by ring
    _ = wdist
          (fun _ ↦ (M : ℝ) / Fintype.card Cap) h h' := hwdist.symm

/-! ## 1c: the assembly -/

/-- The right side of `inTree_tail_target`: the density bound on functions with some large
in-tree, as a function of `Cap` alone. -/
noncomputable def pTreeBound (L M : ℕ) : ℝ :=
  2 * L * Fintype.card Cap * Real.exp (-((M : ℝ) - 1) / (L * (2 * L + 1)))

theorem pTreeBound_nonneg (L M : ℕ) : 0 ≤ pTreeBound (Cap := Cap) L M := by
  unfold pTreeBound; positivity

/-- **The complement of `Y` has density at most `inTree_tail_target`'s bound**: pushing the
uniform `h : Cap → Rate × Cap` forward along `h ↦ Prod.snd ∘ h` gives a uniform
`F : Cap → Cap`, with equal-size fibres (`Equiv.arrowProdEquivProdArrow`), so the two densities
are equal. -/
theorem concY_complement_density_le {L M : ℕ} (hL1 : 1 ≤ L) :
    1 - ((concY (Rate := Rate) (Cap := Cap) L M).card : ℝ) / Fintype.card (Cap → Rate × Cap) ≤
      pTreeBound (Cap := Cap) L M := by
  classical
  set Yc : Finset (Cap → Rate × Cap) := concY (Rate := Rate) (Cap := Cap) L M with hYcdef
  set e := Equiv.arrowProdEquivProdArrow Cap (fun _ : Cap ↦ Rate) (fun _ : Cap ↦ Cap) with he
  set badF : Finset (Cap → Cap) := Finset.univ.filter fun F ↦
      ∃ c, M < (inTreeOf F L c).card with hbadF
  have hcardtot : Fintype.card (Cap → Rate × Cap) =
      Fintype.card (Cap → Rate) * Fintype.card (Cap → Cap) :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have hsnd : ∀ (r : Cap → Rate) (F : Cap → Cap), Prod.snd ∘ (e.symm (r, F)) = F := by
    intro r F; ext c <;> simp [e, Equiv.arrowProdEquivProdArrow]
  have hcompl : (Finset.univ \ Yc) =
      (Finset.univ ×ˢ badF).image e.symm := by
    ext h
    rw [Finset.mem_sdiff, mem_concY, Finset.mem_image]
    constructor
    · intro hbad
      push_neg at hbad
      obtain ⟨c, hc⟩ := hbad.2
      refine ⟨(Prod.fst ∘ h, Prod.snd ∘ h), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, true_and]
        rw [hbadF]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨c, hc⟩
      · ext c' <;> simp [e, Equiv.arrowProdEquivProdArrow]
    · rintro ⟨⟨r, F⟩, hmem, rfl⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and] at hmem
      rw [hbadF] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hsnd]
      push_neg
      exact hmem
  have hcomplcard : (Finset.univ \ Yc).card =
      Fintype.card (Cap → Rate) * badF.card := by
    rw [hcompl, Finset.card_image_of_injective _ e.symm.injective, Finset.card_product,
      Finset.card_univ]
  have hbadFcard : (badF.card : ℝ) / Fintype.card (Cap → Cap) ≤ pTreeBound (Cap := Cap) L M := by
    unfold pTreeBound
    rw [hbadF]
    exact inTree_tail_target L M hL1
  have hratepos : (0 : ℝ) < Fintype.card (Cap → Rate) := by exact_mod_cast Fintype.card_pos
  have hNeq : (Finset.univ \ Yc).card + Yc.card =
      Fintype.card (Cap → Rate × Cap) := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have h1 : 1 - (Yc.card : ℝ) / Fintype.card (Cap → Rate × Cap) =
      ((Finset.univ \ Yc).card : ℝ) / Fintype.card (Cap → Rate × Cap) := by
    have hNpos : (0 : ℝ) < (Fintype.card (Cap → Rate × Cap) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [eq_div_iff hNpos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hNpos.ne']
    have : (((Finset.univ \ Yc).card : ℕ) : ℝ) +
        (Yc.card : ℕ) = (Fintype.card (Cap → Rate × Cap) : ℝ) := by
      exact_mod_cast hNeq
    linarith
  rw [h1, hcomplcard, hcardtot]
  push_cast
  rw [mul_div_mul_left _ _ hratepos.ne']
  exact hbadFcard

/-- `avg_h β(B) ≤ β_B + n(n-1)/(2ρ)`, `lemmaC_mean` rephrased as an average of `betaH` over all
`h` (a standalone lemma, so its own elaboration does not carry the rest of `lemmaC_concentration`'s
context). -/
theorem density_avg_le {n : ℕ} (B : Finset (Fin (n + 1) → Rate × Cap)) :
    (∑ h : Cap → Rate × Cap, betaH B h) / Fintype.card (Cap → Rate × Cap) ≤
      (B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) +
        (n : ℝ) * (n - 1) / (2 * Fintype.card Cap) := by
  have hmean := lemmaC_mean n B
  have hcardfun :
      Fintype.card (Cap → Rate × Cap) = (Fintype.card (Rate × Cap)) ^ Fintype.card Cap :=
    Fintype.card_fun
  have hsum_eq : (∑ h : Cap → Rate × Cap, betaH B h) =
      ((∑ h : Cap → Rate × Cap, (Finset.univ.filter fun y : Rate × Cap ↦
        (Fin.cons y (OrbitMean.orbVec Prod.snd h y.2 n) : Fin (n + 1) → Rate × Cap) ∈ B).card :
          ℕ) : ℝ) / Fintype.card (Rate × Cap) := by
    unfold betaH
    push_cast
    rw [Finset.sum_div]
  rw [hsum_eq, hcardfun]
  push_cast
  rw [div_div,
    mul_comm (Fintype.card (Rate × Cap) : ℝ) ((Fintype.card (Rate × Cap) : ℝ) ^ Fintype.card Cap)]
  push_cast at hmean
  exact hmean

/-- The density of a set `B ⊆ (Rate × Cap)^{n+1}` is at most `1`. -/
theorem density_le_one {n : ℕ} (B : Finset (Fin (n + 1) → Rate × Cap)) :
    (B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have hBcard : B.card ≤ Fintype.card (Fin (n + 1) → Rate × Cap) := Finset.card_le_univ B
  have hcardfun2 : Fintype.card (Fin (n + 1) → Rate × Cap) =
      (Fintype.card (Rate × Cap)) ^ (n + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
  calc (B.card : ℝ) ≤ (Fintype.card (Fin (n + 1) → Rate × Cap) : ℝ) := by exact_mod_cast hBcard
    _ = (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) := by rw [hcardfun2]; push_cast; ring

/-- `avg_Y β(B) ≤ β_B + (n+1)²/(2ρ) + p M` (a standalone lemma, for the same reason as
`density_avg_le`): `avg_Y β ≤ avg β / (1 - p) ≤ (1 + 2p) avg β` (`β ≥ 0`, `p ≤ 1/2`), then
`density_avg_le` and `M ≥ 2 + (n+1)²/ρ`, `β_B ≤ 1` (`density_le_one`). -/
theorem betaH_avgY_le {n : ℕ} {Y : Finset (Cap → Rate × Cap)} (hYne : Y.Nonempty) {p : ℝ}
    (hpdef : p = 1 - (Y.card : ℝ) / Fintype.card (Cap → Rate × Cap)) (hphalf : p ≤ 1 / 2)
    (hpnn : 0 ≤ p) (B : Finset (Fin (n + 1) → Rate × Cap)) (M : ℕ)
    (hM : (2 : ℝ) + ((n : ℝ) + 1) ^ 2 / Fintype.card Cap ≤ M) :
    (∑ h ∈ Y, betaH B h) / (Y.card : ℝ) ≤
      (B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) + ((n : ℝ) + 1) ^ 2 /
        (2 * Fintype.card Cap) + p * M := by
  have hbnn : ∀ h, 0 ≤ betaH B h := fun h ↦ betaH_nonneg B h
  have hsplit : (∑ h : Cap → Rate × Cap, betaH B h) =
      (∑ h ∈ Y, betaH B h) + ∑ h ∈ Yᶜ, betaH B h :=
    (Finset.sum_add_sum_compl Y (betaH B)).symm
  have hYc_nonneg : (0 : ℝ) ≤ ∑ h ∈ Yᶜ, betaH B h := Finset.sum_nonneg fun h _ ↦ hbnn h
  have h1 : (∑ h ∈ Y, betaH B h) ≤ ∑ h : Cap → Rate × Cap, betaH B h := by
    rw [hsplit]; linarith
  have hYcardpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hYne.card_pos
  have h2 : (∑ h ∈ Y, betaH B h) / (Y.card : ℝ) ≤
      (∑ h : Cap → Rate × Cap, betaH B h) / (Y.card : ℝ) := by
    gcongr
  have hNpos : (0 : ℝ) < (Fintype.card (Cap → Rate × Cap) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h3 : (∑ h : Cap → Rate × Cap, betaH B h) / (Y.card : ℝ) =
      ((∑ h : Cap → Rate × Cap, betaH B h) / Fintype.card (Cap → Rate × Cap)) / (1 - p) := by
    rw [hpdef]
    have h1mp : (1 : ℝ) - (1 - (Y.card : ℝ) / Fintype.card (Cap → Rate × Cap)) =
        (Y.card : ℝ) / Fintype.card (Cap → Rate × Cap) := by ring
    rw [h1mp]
    field_simp
  have havgnn : (0 : ℝ) ≤ (∑ h : Cap → Rate × Cap, betaH B h) / Fintype.card (Cap → Rate × Cap) :=
    div_nonneg (Finset.sum_nonneg fun h _ ↦ hbnn h) (by positivity)
  have h1mpos : (0 : ℝ) < 1 - p := by linarith
  have h4 : (1 : ℝ) / (1 - p) ≤ 1 + 2 * p := by
    rw [div_le_iff₀ h1mpos]
    nlinarith [hphalf, hpnn]
  have h4' : (1 - p)⁻¹ ≤ 1 + 2 * p := by rw [← one_div]; exact h4
  have h5 : ((∑ h : Cap → Rate × Cap, betaH B h) / Fintype.card (Cap → Rate × Cap)) / (1 - p) ≤
      (1 + 2 * p) * ((∑ h : Cap → Rate × Cap, betaH B h) / Fintype.card (Cap → Rate × Cap)) := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right h4' havgnn
  have h6 : (1 + 2 * p) *
      ((∑ h : Cap → Rate × Cap, betaH B h) / Fintype.card (Cap → Rate × Cap)) ≤
      (1 + 2 * p) * ((B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) +
        (n : ℝ) * (n - 1) / (2 * Fintype.card Cap)) :=
    mul_le_mul_of_nonneg_left (density_avg_le B) (by linarith)
  have h7 : (1 + 2 * p) * ((B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) +
      (n : ℝ) * (n - 1) / (2 * Fintype.card Cap)) ≤
      (B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) +
        ((n : ℝ) + 1) ^ 2 / (2 * Fintype.card Cap) + p * M := by
    set D : ℝ := (B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) with hDdef
    have hdle1 : D ≤ 1 := density_le_one B
    clear_value D
    have hnn1 : (n : ℝ) * (n - 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    rw [← sub_nonneg]
    have hexpand : D + ((n : ℝ) + 1) ^ 2 / (2 * Fintype.card Cap) + p * M -
        (1 + 2 * p) * (D + (n : ℝ) * (n - 1) / (2 * Fintype.card Cap)) =
        (M - 2 * D - (n : ℝ) * (n - 1) / Fintype.card Cap) * p +
          (((n : ℝ) + 1) ^ 2 - (n : ℝ) * (n - 1)) / (2 * Fintype.card Cap) := by
      field_simp
      ring
    rw [hexpand]
    have hthat : 2 * D + ((n : ℝ) + 1) ^ 2 / Fintype.card Cap ≤ M := by nlinarith [hM, hdle1]
    have hle : (n : ℝ) * (n - 1) / Fintype.card Cap ≤ ((n : ℝ) + 1) ^ 2 / Fintype.card Cap := by
      gcongr
    have ht1 : (0 : ℝ) ≤ (M - 2 * D - (n : ℝ) * (n - 1) / Fintype.card Cap) * p :=
      mul_nonneg (by linarith [hthat, hle]) hpnn
    have ht2 : (0 : ℝ) ≤ (((n : ℝ) + 1) ^ 2 - (n : ℝ) * (n - 1)) / (2 * Fintype.card Cap) :=
      div_nonneg (by linarith [hnn1]) (by positivity)
    linarith [ht1, ht2]
  calc (∑ h ∈ Y, betaH B h) / (Y.card : ℝ) ≤
        (∑ h : Cap → Rate × Cap, betaH B h) / (Y.card : ℝ) := h2
    _ = ((∑ h : Cap → Rate × Cap, betaH B h) / Fintype.card (Cap → Rate × Cap)) / (1 - p) := h3
    _ ≤ (1 + 2 * p) *
          ((∑ h : Cap → Rate × Cap, betaH B h) / Fintype.card (Cap → Rate × Cap)) := h5
    _ ≤ (1 + 2 * p) * ((B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) +
          (n : ℝ) * (n - 1) / (2 * Fintype.card Cap)) := h6
    _ ≤ (B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) +
          ((n : ℝ) + 1) ^ 2 / (2 * Fintype.card Cap) + p * M := h7

/-- **The concentration half of Lemma C** (draft §7.8). `L ≥ n - 1`, `M ≥ 2 + (n+1)²/ρ`,
`p_tree := pTreeBound L M ≤ 1/2`, and a nonempty family `B` of at most `2^ℓ` sets. The fraction
of `h : Cap → Rate × Cap` with some `B` in the family having `β_h(B)` above the draft's bound is
at most `p_tree + 2^(-λ)`.

Proved via `McDiarmid.combes_union_fun` (`CombesExtension.lean`), applied to the family
`BFam`/`betaH` directly (as a `Finset κ`/`κ → ... → ℝ` pair, never as a dependent family over the
subtype `↥BFam`), at `ε := p M + M √((ℓ+λ) log 2 / (2ρ))`; `betaH_avgY_le` and
`concY_complement_density_le` then bound the resulting Chernoff term by the stated one via the
subset argument sketched in the module docstring. Earlier attempts at this theorem applied
`McDiarmid.combes_union` (the `↥BFam`-subtype form) directly to `betaH`, which made Lean's
elaborator time out at 4,000,000 heartbeats every time; `combes_union_fun` was added to
`CombesExtension.lean` precisely so a complicated `F` (built from `Finset.filter` and
`Fin.cons`, as `betaH` is) never meets that subtype coercion during its own elaboration. -/
theorem lemmaC_concentration {n L M ell lam : ℕ} (hL : n - 1 ≤ L) (hL1 : 1 ≤ L)
    (hM : (2 : ℝ) + ((n : ℝ) + 1) ^ 2 / Fintype.card Cap ≤ M)
    (hptreehalf : pTreeBound (Cap := Cap) L M ≤ 1 / 2)
    (BFam : Finset (Finset (Fin (n + 1) → Rate × Cap))) (hBne : BFam.Nonempty)
    (hBcard : BFam.card ≤ 2 ^ ell) :
    ((Finset.univ.filter fun h : Cap → Rate × Cap ↦ ∃ B ∈ BFam,
        betaH B h > (B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) +
          ((n : ℝ) + 1) ^ 2 / (2 * Fintype.card Cap) +
          (M : ℝ) * Real.sqrt (((ell : ℝ) + lam) * Real.log 2 / (2 * Fintype.card Cap)) +
          2 * pTreeBound (Cap := Cap) L M * M).card : ℝ) / Fintype.card (Cap → Rate × Cap) ≤
      pTreeBound (Cap := Cap) L M + (2 : ℝ) ^ (-(lam : ℝ)) := by
  classical
  set rho : ℝ := (Fintype.card Cap : ℝ) with hrho
  have hrhopos : (0 : ℝ) < rho := by rw [hrho]; exact_mod_cast Fintype.card_pos
  set ptree : ℝ := pTreeBound (Cap := Cap) L M with hptreedef
  have hptreenn : 0 ≤ ptree := pTreeBound_nonneg L M
  set Y : Finset (Cap → Rate × Cap) := concY (Rate := Rate) (Cap := Cap) L M with hYdef
  set p : ℝ := 1 - (Y.card : ℝ) / Fintype.card (Cap → Rate × Cap) with hpdef
  have hple : p ≤ ptree := concY_complement_density_le hL1
  have hphalf : p ≤ 1 / 2 := hple.trans hptreehalf
  have hNpos : (0 : ℝ) < (Fintype.card (Cap → Rate × Cap) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hYcardnn : (0 : ℝ) ≤ (Y.card : ℝ) := by positivity
  have hYcardle : (Y.card : ℝ) ≤ Fintype.card (Cap → Rate × Cap) := by
    exact_mod_cast Finset.card_le_univ Y
  have hpnn : 0 ≤ p := by rw [hpdef]; linarith [div_le_one hNpos |>.mpr hYcardle]
  have hYne : Y.Nonempty := by
    rw [← Finset.card_pos]
    by_contra hcon
    push_neg at hcon
    have hc0 : Y.card = 0 := Nat.le_zero.mp hcon
    rw [hpdef, hc0] at hphalf
    norm_num at hphalf
  have hYcardpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hYne.card_pos
  -- the weight function and the family indexed by `BFam`
  set cwt : Cap → ℝ := fun _ ↦ (M : ℝ) / rho with hcwt
  have hcwtnn : ∀ i, 0 ≤ cwt i := fun _ ↦ by rw [hcwt]; positivity
  have hcwtsum : ∑ _i : Cap, cwt _i = (M : ℝ) := by
    rw [hcwt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hrho,
      mul_div_cancel₀ _ hrhopos.ne']
  have hcwtsq : ∑ i : Cap, (cwt i) ^ 2 = (M : ℝ) ^ 2 / rho := by
    rw [hcwt]
    simp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hrho]
    field_simp
  -- the bridge from `betaH_bdd_diff` (stated for `concY`, `Fintype.card Cap`) to `Y`, `cwt`
  have hcwt_eq : cwt = fun _ : Cap ↦ (M : ℝ) / Fintype.card Cap := by rw [hcwt, hrho]
  have hbetaH_bdd : ∀ (B : Finset (Fin (n + 1) → Rate × Cap)) (h : Cap → Rate × Cap), h ∈ Y →
      ∀ h' : Cap → Rate × Cap, |betaH B h - betaH B h'| ≤ wdist cwt h h' := by
    intro B h hh h'
    have hhY : h ∈ concY (Rate := Rate) (Cap := Cap) L M := hYdef ▸ hh
    have hbd := betaH_bdd_diff hL B hhY h'
    rwa [hcwt_eq]
  have havgY_le : ∀ B ∈ BFam, (∑ h ∈ Y, betaH B h) / (Y.card : ℝ) ≤
      (B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) +
        ((n : ℝ) + 1) ^ 2 / (2 * Fintype.card Cap) + p * M :=
    fun B _ ↦ betaH_avgY_le hYne hpdef hphalf hpnn B M hM
  have hdensityle1 : ∀ B ∈ BFam,
      (B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) ≤ 1 :=
    fun B _ ↦ density_le_one B
  set ε : ℝ := p * M + M * Real.sqrt (((ell : ℝ) + lam) * Real.log 2 / (2 * rho)) with hepsdef
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hXnn : (0 : ℝ) ≤ ((ell : ℝ) + lam) * Real.log 2 / (2 * rho) := by
    have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hsqrtnn : (0 : ℝ) ≤ Real.sqrt (((ell : ℝ) + lam) * Real.log 2 / (2 * rho)) :=
    Real.sqrt_nonneg _
  have hεnn : 0 ≤ ε := by
    rw [hepsdef]; have := mul_nonneg hpnn hMnn; have := mul_nonneg hMnn hsqrtnn; linarith
  have hterm_nonneg : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 / rho := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith [hM, hterm_nonneg, hrho ▸ hM]
  -- `combes_union_fun`: `betaH` never meets the `↥BFam` subtype coercion that made the direct
  -- `combes_union` application (indexed by `↥BFam`) time out.
  have hLip : ∀ B ∈ BFam, ∀ h ∈ Y, ∀ h' ∈ Y, |betaH B h - betaH B h'| ≤ wdist cwt h h' :=
    fun B _ h hh h' _ ↦ hbetaH_bdd B h hh h'
  have hcombes := McDiarmid.combes_union_fun BFam hBne hcwtnn hYne betaH hLip hεnn
  rw [← hpdef, hcwtsum, hcwtsq] at hcombes
  -- the Chernoff exponent: `-2 (ε - p M)⁺² / (M²/ρ) = -(ℓ+λ) log 2`
  have hepsmp : ε - p * (M : ℝ) =
      (M : ℝ) * Real.sqrt (((ell : ℝ) + lam) * Real.log 2 / (2 * rho)) := by rw [hepsdef]; ring
  have hmaxeq : max (ε - p * (M : ℝ)) 0 =
      (M : ℝ) * Real.sqrt (((ell : ℝ) + lam) * Real.log 2 / (2 * rho)) := by
    rw [hepsmp]; exact max_eq_left (mul_nonneg hMnn hsqrtnn)
  have hsqsqrt : (Real.sqrt (((ell : ℝ) + lam) * Real.log 2 / (2 * rho))) ^ 2 =
      ((ell : ℝ) + lam) * Real.log 2 / (2 * rho) := Real.sq_sqrt hXnn
  have hexpeq : -2 * (max (ε - p * (M : ℝ)) 0) ^ 2 / ((M : ℝ) ^ 2 / rho) =
      -(((ell : ℝ) + lam) * Real.log 2) := by
    rw [hmaxeq, mul_pow, hsqsqrt]
    have hM2ne : (M : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
  have hexp2 : Real.exp (-(((ell : ℝ) + lam) * Real.log 2)) =
      (2 : ℝ) ^ (-(ell : ℝ)) * (2 : ℝ) ^ (-(lam : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hBcard_le : (BFam.card : ℝ) ≤ (2 : ℝ) ^ (ell : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hBcard
  have hcard_mul : (BFam.card : ℝ) * ((2 : ℝ) ^ (-(ell : ℝ)) * (2 : ℝ) ^ (-(lam : ℝ))) ≤
      (2 : ℝ) ^ (-(lam : ℝ)) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(ell : ℝ)) := by positivity
    have hmul1 : (BFam.card : ℝ) * (2 : ℝ) ^ (-(ell : ℝ)) ≤
        (2 : ℝ) ^ (ell : ℝ) * (2 : ℝ) ^ (-(ell : ℝ)) :=
      mul_le_mul_of_nonneg_right hBcard_le (le_of_lt h2pos)
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero] at hmul1
    calc (BFam.card : ℝ) * ((2 : ℝ) ^ (-(ell : ℝ)) * (2 : ℝ) ^ (-(lam : ℝ)))
        = (BFam.card : ℝ) * (2 : ℝ) ^ (-(ell : ℝ)) * (2 : ℝ) ^ (-(lam : ℝ)) := by ring
      _ ≤ 1 * (2 : ℝ) ^ (-(lam : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (-(lam : ℝ)) := one_mul _
  have hexpbound : p + (BFam.card : ℝ) *
      Real.exp (-2 * (max (ε - p * (M : ℝ)) 0) ^ 2 / ((M : ℝ) ^ 2 / rho)) ≤
      ptree + (2 : ℝ) ^ (-(lam : ℝ)) := by
    rw [hexpeq, hexp2]
    linarith [hple, hcard_mul]
  -- the subset argument: the target bad set is contained in `hcombes`'s own filter set
  have hsub : (Finset.univ.filter fun h : Cap → Rate × Cap ↦ ∃ B ∈ BFam,
      betaH B h > (B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) +
        ((n : ℝ) + 1) ^ 2 / (2 * rho) +
        (M : ℝ) * Real.sqrt (((ell : ℝ) + lam) * Real.log 2 / (2 * rho)) + 2 * ptree * M) ⊆
      Finset.univ.filter fun h : Cap → Rate × Cap ↦ ∃ b ∈ BFam,
        ε ≤ betaH b h - (∑ y ∈ Y, betaH b y) / (Y.card : ℝ) := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    obtain ⟨B, hB, hBh⟩ := hh
    refine ⟨B, hB, ?_⟩
    have havg := havgY_le B hB
    have hgap : p * (M : ℝ) ≤ ptree * (M : ℝ) := mul_le_mul_of_nonneg_right hple hMnn
    rw [hepsdef]
    nlinarith [hBh, havg, hgap]
  have hfinal : ((Finset.univ.filter fun h : Cap → Rate × Cap ↦ ∃ B ∈ BFam,
      betaH B h > (B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) +
        ((n : ℝ) + 1) ^ 2 / (2 * rho) +
        (M : ℝ) * Real.sqrt (((ell : ℝ) + lam) * Real.log 2 / (2 * rho)) +
        2 * ptree * M).card : ℝ) / Fintype.card (Cap → Rate × Cap) ≤
      ptree + (2 : ℝ) ^ (-(lam : ℝ)) := by
    have hstep1 : ((Finset.univ.filter fun h : Cap → Rate × Cap ↦ ∃ B ∈ BFam,
        betaH B h > (B.card : ℝ) / (Fintype.card (Rate × Cap) : ℝ) ^ (n + 1) +
          ((n : ℝ) + 1) ^ 2 / (2 * rho) +
          (M : ℝ) * Real.sqrt (((ell : ℝ) + lam) * Real.log 2 / (2 * rho)) +
          2 * ptree * M).card : ℝ) / Fintype.card (Cap → Rate × Cap) ≤
        ((Finset.univ.filter fun h : Cap → Rate × Cap ↦ ∃ b ∈ BFam,
          ε ≤ betaH b h - (∑ y ∈ Y, betaH b y) / (Y.card : ℝ)).card : ℝ) /
          Fintype.card (Cap → Rate × Cap) := by
      gcongr
    exact hstep1.trans (hcombes.trans hexpbound)
  exact hfinal

end Quantum
