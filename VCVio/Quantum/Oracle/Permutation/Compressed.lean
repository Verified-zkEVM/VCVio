/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.Quantum.Oracle.Permutation.Database
public import VCVio.Quantum.Oracle.Permutation.Model
public import VCVio.Quantum.Oracle.Compressed.Oracle
public import VCVio.Quantum.Oracle.Compressed.Truncation
public import VCVio.Quantum.Oracle.Emulated
public import VCVio.Quantum.Comp.TotalQueryBound

/-!
# Two-sided compressed permutation oracle (Carolan–Majenz style)

This module constructs the two-sided compressed permutation oracle over `PermDatabase S`
following Carolan and Majenz, *Compressed Permutation Oracles Revisited* (`arXiv:2609.28469`,
Definitions 3.4–3.6):

* `Quantum.compressPermAt S x`: for each query input `x : S`, the local compression unitary `C_x`
  on `ℂ^(PermDatabase S)` that partitions partial permutations into orthogonal blocks indexed by
  `h = D.erase x` and swaps `|h⟩` with the uniform superposition
  `|+_{x,h}⟩ = |Y_h|^{-1/2} ∑_{y ∈ Y_h} |h[x ↦ y]⟩` over unused outputs `Y_h = S \ im(h)`.
* `Quantum.permFlip S`: the basis involution `F |D⟩ = |D⁻¹⟩` swapping domain and image.
* `Quantum.cpPermOracle S`: an `EmulatedOracle PermutationPort (fun _ ↦ QReg.of (S × S))`
  over `qrpmSpec S` applying `C_x` around the partial-table lookup on `.forward` and
  conjugating by `1 ⊗ F` on `.inverse`.
* `Quantum.cpSwapOracle S`: the swap-register variant on `S × Option S` from Definition 3.6 of
  `arXiv:2609.28469`.
* `Quantum.truncatedCpPermOracle`: database-size truncation `P_size^(t) U P_size^(t)` paralleling
  `Quantum.truncatedOracle`.
* `Quantum.cm26SimError`, `Quantum.SimulatesQRPM`: the `arXiv:2609.28469` Corollary 4.3
  simulation bound `min 1 (120 q / √(N - q + 1) + q(q + 1) / (N - 2q + 1))`.

Unitarity, involution laws, flip-conjugation symmetry between forward and inverse ports, and
the single-edge database growth bound (`|D'| ≤ |D| + 1`) are proved without `sorry`.
-/

public section

open Matrix MeasureTheory
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace Quantum

/-! ## Local permutation compression `C_x` and flip `F` -/

section CompressPerm

variable (S : Type) [Fintype S] [DecidableEq S]

/-- For a fixed input `x : S`, the Carolan–Majenz compression operator `C_x` on
`PermDatabase S`: diagonal in `D.erase x`, acting on each block `{h} ∪ {h[x ↦ y] | y ∉ im(h)}`
as `Quantum.cellCompress h.UnusedOut` (`arXiv:2609.28469`, §3.3). -/
@[expose]
noncomputable def compressPermAt (x : S) : Matrix (PermDatabase S) (PermDatabase S) ℂ :=
  Matrix.of fun f g ↦
    if f.erase x = g.erase x then
      let s := Fintype.card (f.erase x).UnusedOut
      match f.1 x, g.1 x with
      | none, none => 0
      | none, some _ => ((Real.sqrt s)⁻¹ : ℝ)
      | some _, none => ((Real.sqrt s)⁻¹ : ℝ)
      | some y, some y' => (if y = y' then 1 else 0) - (s : ℂ)⁻¹
    else 0

variable {S}

theorem compressPermAt_apply (x : S) (f g : PermDatabase S) :
    compressPermAt S x f g =
      if f.erase x = g.erase x then
        let s := Fintype.card (f.erase x).UnusedOut
        match f.1 x, g.1 x with
        | none, none => 0
        | none, some _ => ((Real.sqrt s)⁻¹ : ℝ)
        | some _, none => ((Real.sqrt s)⁻¹ : ℝ)
        | some y, some y' => (if y = y' then 1 else 0) - (s : ℂ)⁻¹
      else 0 :=
  rfl

theorem erase_eq_of_compressPermAt_ne_zero {x : S} {f g : PermDatabase S}
    (h : compressPermAt S x f g ≠ 0) : f.erase x = g.erase x := by
  by_contra hne
  exact h (by simp [compressPermAt_apply, hne])

/-- `C_x` is Hermitian (`arXiv:2609.28469`, §3.3). -/
theorem conjTranspose_compressPermAt (x : S) :
    (compressPermAt S x)ᴴ = compressPermAt S x := by
  ext f g
  rw [conjTranspose_apply, compressPermAt_apply, compressPermAt_apply]
  by_cases he : f.erase x = g.erase x
  · have he' : g.erase x = f.erase x := he.symm
    rw [ite_eq_left he', ite_eq_left he]
    have hcard : Fintype.card (g.erase x).UnusedOut = Fintype.card (f.erase x).UnusedOut :=
      congrArg (fun E : PermDatabase S ↦ Fintype.card E.UnusedOut) he'
    cases hf : f.1 x with
    | none =>
      cases hg : g.1 x with
      | none => simp
      | some y' =>
        rw [Complex.star_def, Complex.conj_ofReal, hcard]
    | some y =>
      cases hg : g.1 x with
      | none =>
        rw [Complex.star_def, Complex.conj_ofReal, hcard]
      | some y' =>
        by_cases hy : y' = y
        · subst hy; simp [hcard]
        · simp [hy, Ne.symm hy, hcard]
  · have he' : ¬ g.erase x = f.erase x := fun h ↦ he h.symm
    simp [he, he']

omit [Fintype S] in
private def permBlockFwd (x : S) (h : PermDatabase S) (_hx : h.1 x = none) :
    Option h.UnusedOut → PermDatabase S
  | none => h
  | some y => h.insert x y.1 fun x' _ ↦ y.2 x'

omit [Fintype S] in
private theorem permBlockFwd_erase (x : S) (h : PermDatabase S) (hx : h.1 x = none)
    (a : Option h.UnusedOut) : (permBlockFwd x h hx a).erase x = h := by
  cases a with
  | none => exact PermDatabase.erase_of_apply_eq_none hx
  | some y => exact PermDatabase.erase_insert hx fun x' _ ↦ y.2 x'

omit [Fintype S] in
private theorem permBlockFwd_inj (x : S) (h : PermDatabase S) (hx : h.1 x = none) :
    Function.Injective (permBlockFwd x h hx) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y =>
      have h1 := congrArg (fun D : PermDatabase S ↦ D.1 x) hab
      simp [permBlockFwd, hx] at h1
  | some y =>
    cases b with
    | none =>
      have h1 := congrArg (fun D : PermDatabase S ↦ D.1 x) hab
      simp [permBlockFwd, hx] at h1
    | some y' =>
      have h1 := congrArg (fun D : PermDatabase S ↦ D.1 x) hab
      simp only [permBlockFwd, PermDatabase.insert_apply_self, Option.some.injEq] at h1
      exact congrArg some (Subtype.ext h1)

omit [Fintype S] in
private theorem permBlockFwd_surj_fiber (x : S) (h : PermDatabase S) (_hx : h.1 x = none)
    {k : PermDatabase S} (hk : k.erase x = h) :
    ∃ a : Option h.UnusedOut, permBlockFwd x h _hx a = k := by
  subst hk
  cases hkx : k.1 x with
  | none => exact ⟨none, PermDatabase.erase_of_apply_eq_none hkx⟩
  | some y =>
    exact ⟨some ⟨y, PermDatabase.unusedOut_of_erase hkx⟩,
      PermDatabase.insert_erase_eq_self hkx⟩

private theorem compressPermAt_permBlockFwd (x : S) (h : PermDatabase S) (hx : h.1 x = none)
    (a b : Option h.UnusedOut) :
    compressPermAt S x (permBlockFwd x h hx a) (permBlockFwd x h hx b) =
      cellCompress h.UnusedOut a b := by
  rw [compressPermAt_apply, permBlockFwd_erase, permBlockFwd_erase,
    ite_eq_left rfl]
  cases a with
  | none =>
    cases b with
    | none => simp [permBlockFwd, hx]
    | some y =>
      simp only [permBlockFwd, hx, PermDatabase.insert_apply_self, cellCompress_none_some,
        cellAmp]
  | some y =>
    cases b with
    | none =>
      simp only [permBlockFwd, hx, PermDatabase.insert_apply_self, cellCompress_some_none,
        cellAmp]
    | some y' =>
      simp only [permBlockFwd, PermDatabase.insert_apply_self, cellCompress_some_some,
        Subtype.ext_iff]

/-- On every block `h = D.erase x`, `compressPermAt S x` restricts to `cellCompress h.UnusedOut`
and therefore squares to the identity (`arXiv:2609.28469`, §3.3). -/
theorem compressPermAt_mul_self (x : S) :
    compressPermAt S x * compressPermAt S x = 1 := by
  ext f g
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases he : f.erase x = g.erase x
  · let h := f.erase x
    have hx : h.1 x = none := PermDatabase.erase_apply_self x f
    have : Nonempty h.UnusedOut := PermDatabase.nonempty_unusedOut_of_exists_none ⟨x, hx⟩
    obtain ⟨a, ha⟩ := permBlockFwd_surj_fiber x h hx rfl
    obtain ⟨b, hb⟩ := permBlockFwd_surj_fiber x h hx he.symm
    have hsplit : ∑ k : PermDatabase S, compressPermAt S x f k * compressPermAt S x k g =
        ∑ c : Option h.UnusedOut,
          compressPermAt S x f (permBlockFwd x h hx c) *
            compressPermAt S x (permBlockFwd x h hx c) g := by
      calc ∑ k : PermDatabase S, compressPermAt S x f k * compressPermAt S x k g
          = ∑ k : PermDatabase S, if k.erase x = h then
              compressPermAt S x f k * compressPermAt S x k g else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hk : k.erase x = h
            · simp [hk]
            · simp [hk, compressPermAt_apply, show f.erase x ≠ k.erase x from Ne.symm hk]
        _ = ∑ k ∈ Finset.univ.filter (fun k : PermDatabase S ↦ k.erase x = h),
              compressPermAt S x f k * compressPermAt S x k g := by
            rw [← Finset.sum_filter]
        _ = ∑ c : Option h.UnusedOut,
              compressPermAt S x f (permBlockFwd x h hx c) *
                compressPermAt S x (permBlockFwd x h hx c) g := by
            refine (Finset.sum_bij (fun c _ ↦ permBlockFwd x h hx c)
              (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, permBlockFwd_erase x h hx c⟩)
              (fun _ _ _ _ h' ↦ permBlockFwd_inj x h hx h')
              (fun k hk ↦ by
                obtain ⟨c, hc⟩ := permBlockFwd_surj_fiber x h hx (Finset.mem_filter.mp hk).2
                exact ⟨c, Finset.mem_univ _, hc⟩)
              (fun _ _ ↦ rfl)).symm
    rw [hsplit]
    simp_rw [← ha, ← hb, compressPermAt_permBlockFwd]
    have hcell := congrFun (congrFun (cellCompress_mul_self h.UnusedOut) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at hcell
    refine hcell.trans ?_
    simp only [(permBlockFwd_inj x h hx).eq_iff]
  · rw [ite_eq_right fun hfg ↦ he (congrArg (PermDatabase.erase x) hfg)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hfk : f.erase x = k.erase x
    · have hkg : ¬ k.erase x = g.erase x := fun h' ↦ he (hfk.trans h')
      simp [compressPermAt_apply, hkg]
    · simp [compressPermAt_apply, hfk]

/-- `C_x` is unitary. -/
theorem compressPermAt_mem_unitaryGroup (x : S) :
    compressPermAt S x ∈ unitaryGroup (PermDatabase S) ℂ :=
  mem_unitaryGroup_iff.mpr <| by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_compressPermAt, compressPermAt_mul_self]

/-- The permutation-inversion flip operator `F |D⟩ = |D⁻¹⟩` on `PermDatabase S`
(`arXiv:2609.28469`, Definition 3.6). -/
@[expose]
noncomputable def permFlip (S : Type) [Fintype S] [DecidableEq S] :
    Matrix (PermDatabase S) (PermDatabase S) ℂ :=
  basisMatrix (PermDatabase.symmEquiv S)

theorem conjTranspose_permFlip : (permFlip S)ᴴ = permFlip S := by
  ext f g
  rw [conjTranspose_apply, permFlip, basisMatrix_apply, basisMatrix_apply]
  have heq : f = (PermDatabase.symmEquiv S) g ↔ g = (PermDatabase.symmEquiv S) f := by
    constructor <;> rintro rfl <;> exact (PermDatabase.symm_symm _).symm
  simp [heq]

theorem permFlip_mul_self : permFlip S * permFlip S = 1 := by
  rw [permFlip, ← basisMatrix_comp]
  convert (basisMatrix_id : basisMatrix (id : PermDatabase S → PermDatabase S) = 1) using 2
  ext f
  simp [PermDatabase.symmEquiv]

theorem permFlip_mem_unitaryGroup : permFlip S ∈ unitaryGroup (PermDatabase S) ℂ :=
  mem_unitaryGroup_iff.mpr <| by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_permFlip, permFlip_mul_self]

end CompressPerm

/-! ## Two-sided compressed permutation oracle over `qrpmSpec` and `swapPermSpec` -/

section OracleConstruction

variable (S : Type) [Fintype S] [DecidableEq S]

section Additive

variable [AddCommGroup S]

/-- Forward unitary of the additive two-sided compressed permutation oracle on
`(S × S) × PermDatabase S`: decompress via `controlled (compressPermAt S)`, answer additively
from the partial permutation lookup, and compress again. -/
@[expose]
noncomputable def cpPermForward :
    Matrix ((S × S) × PermDatabase S) ((S × S) × PermDatabase S) ℂ :=
  controlled (compressPermAt S) *
    tableOracle (fun D : PermDatabase S ↦ D.lookup) *
    controlled (compressPermAt S)

/-- Inverse unitary of the additive two-sided compressed permutation oracle, obtained by
conjugating `cpPermForward` by `1 ⊗ F` (`arXiv:2609.28469`, Definition 3.6). -/
@[expose]
noncomputable def cpPermInverse :
    Matrix ((S × S) × PermDatabase S) ((S × S) × PermDatabase S) ℂ :=
  ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S) *
    cpPermForward S *
    ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S)

omit [AddCommGroup S] in
private theorem controlled_compressPermAt_mem_unitaryGroup :
    (controlled (compressPermAt S) :
      Matrix ((S × S) × PermDatabase S) ((S × S) × PermDatabase S) ℂ) ∈ unitaryGroup _ ℂ := by
  refine mem_unitaryGroup_iff.mpr ?_
  ext ⟨m, D⟩ ⟨m', D'⟩
  have hconj : (controlled (compressPermAt S) :
      Matrix ((S × S) × PermDatabase S) ((S × S) × PermDatabase S) ℂ)ᴴ =
      controlled (compressPermAt S) := by
    ext ⟨a, d⟩ ⟨b, e⟩
    rw [conjTranspose_apply, controlled_apply, controlled_apply]
    by_cases hm : a = b
    · subst hm
      simpa using congrFun (congrFun (conjTranspose_compressPermAt a.1) d) e
    · simp [hm, Ne.symm hm]
  rw [Matrix.star_eq_conjTranspose, hconj, Matrix.mul_apply, Matrix.one_apply]
  by_cases hm : m = m'
  · subst hm
    have hsplit : ∑ x : (S × S) × PermDatabase S,
        controlled (compressPermAt S) (m, D) x * controlled (compressPermAt S) x (m, D') =
        ∑ d : PermDatabase S, compressPermAt S m.1 D d * compressPermAt S m.1 d D' := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp [controlled_apply]
      · intro k _ hk
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        simp [controlled_apply, hk.symm]
      · simp
    rw [hsplit]
    have hmul := congrFun (congrFun (compressPermAt_mul_self m.1) D) D'
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    simpa [Prod.mk.injEq] using hmul
  · rw [ite_eq_right fun h ↦ hm (congrArg Prod.fst h)]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hmx : m = x.1
    · have hxm : x.1 ≠ m' := hmx ▸ hm
      simp [controlled_apply, hxm]
    · simp [controlled_apply, hmx]

theorem cpPermForward_mem_unitaryGroup :
    cpPermForward S ∈ unitaryGroup ((S × S) × PermDatabase S) ℂ := by
  refine mul_mem (mul_mem (controlled_compressPermAt_mem_unitaryGroup S) ?_)
    (controlled_compressPermAt_mem_unitaryGroup S)
  exact mem_unitaryGroup_iff'.mpr (conjTranspose_tableOracle_mul_self _)

theorem cpPermInverse_mem_unitaryGroup :
    cpPermInverse S ∈ unitaryGroup ((S × S) × PermDatabase S) ℂ := by
  have hF : ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S) ∈ unitaryGroup _ ℂ :=
    kronecker_mem_unitary (one_mem _) (permFlip_mem_unitaryGroup (S := S))
  exact mul_mem (mul_mem hF (cpPermForward_mem_unitaryGroup S)) hF

/-- **Carolan–Majenz two-sided compressed permutation oracle** over `qrpmSpec S`:
private register `PermDatabase S` initialized to `empty`, answering `.forward` with
`cpPermForward S` and `.inverse` with `cpPermInverse S`. -/
@[expose, reducible]
noncomputable def cpPermOracle : EmulatedOracle PermutationPort (fun _ ↦ QReg.of (S × S)) where
  S := QReg.of (PermDatabase S)
  init := SubState.basis PermDatabase.empty
  U
    | .forward => cpPermForward S
    | .inverse => cpPermInverse S
  unitary
    | .forward => cpPermForward_mem_unitaryGroup S
    | .inverse => cpPermInverse_mem_unitaryGroup S

/-- Forward and inverse ports of `cpPermOracle` are conjugate by database inversion `permFlip`. -/
theorem cpPermOracle_inverse_eq_conj_flip :
    cpPermInverse S =
      ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S) * cpPermForward S *
        ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S) :=
  rfl

/-- Conjugating the inverse port by `permFlip` recovers the forward port. -/
theorem cpPermOracle_conj_flip_inverse_eq_forward :
    ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S) * cpPermInverse S *
        ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S) =
      cpPermForward S := by
  have hF : ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S) *
      ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, permFlip_mul_self, one_kronecker_one]
  rw [cpPermOracle_inverse_eq_conj_flip]
  calc (((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S) *
          (((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S) * cpPermForward S *
            ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S)) *
          ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S))
      = ((((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S) *
            ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S)) * cpPermForward S) *
          (((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S) *
            ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permFlip S)) := by
          simp only [Matrix.mul_assoc]
    _ = cpPermForward S := by rw [hF, Matrix.one_mul, Matrix.mul_one]

variable {S}

/-- Any nonzero transition of `cpPermForward` keeps the erasure outside `m'.1` equal. -/
theorem erase_eq_of_cpPermForward_apply_ne_zero {m m' : S × S} {D D' : PermDatabase S}
    (h : cpPermForward S (m, D) (m', D') ≠ 0) :
    D.erase m'.1 = D'.erase m'.1 := by
  rw [cpPermForward, Matrix.mul_apply] at h
  obtain ⟨⟨m₁, D₁⟩, -, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hL := left_ne_zero_of_mul h₁
  have hR := right_ne_zero_of_mul h₁
  rw [Matrix.mul_apply] at hL
  obtain ⟨⟨m₀, D₀⟩, -, h₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hL
  have hC₁ := left_ne_zero_of_mul h₀
  have hT := right_ne_zero_of_mul h₀
  rw [controlled_apply] at hC₁ hR
  split_ifs at hC₁ with hm₀
  · split_ifs at hR with hm₁
    · rw [tableOracle_apply, tableOracleEquiv_apply] at hT
      split_ifs at hT with heq
      · have hm₁' : m₁.1 = m'.1 := congrArg Prod.fst hm₁
        have hm₀' : m.1 = m'.1 :=
          (congrArg Prod.fst hm₀).trans
            ((congrArg (fun z : (S × S) × PermDatabase S ↦ z.1.1) heq).trans hm₁')
        have hD₀₁ : D₀ = D₁ := congrArg Prod.snd heq
        have he₁ := erase_eq_of_compressPermAt_ne_zero hC₁
        have he₂ := erase_eq_of_compressPermAt_ne_zero hR
        dsimp only at he₁ he₂
        rw [hm₀', hD₀₁] at he₁
        rw [hm₁'] at he₂
        exact he₁.trans he₂
      · exact absurd rfl hT
    · exact absurd rfl hR
  · exact absurd rfl hC₁

/-- Every call to either `.forward` or `.inverse` of `cpPermOracle` increases the permutation
database size by at most `1`. -/
theorem size_le_of_cpPermOracle_apply_ne_zero (p : PermutationPort)
    {a a' : (S × S) × PermDatabase S} (h : (cpPermOracle S).U p a a' ≠ 0) :
    a.2.size ≤ a'.2.size + 1 := by
  rcases a with ⟨m, D⟩
  rcases a' with ⟨m', D'⟩
  have hfwd : ∀ (m₁ m₂ : S × S) (E₁ E₂ : PermDatabase S),
      cpPermForward S (m₁, E₁) (m₂, E₂) ≠ 0 → E₁.size ≤ E₂.size + 1 := by
    intro m₁ m₂ E₁ E₂ hf
    have he := erase_eq_of_cpPermForward_apply_ne_zero hf
    have h1 : E₁.size ≤ (E₁.erase m₂.1).size + 1 := by
      cases hE : E₁.1 m₂.1 with
      | none =>
        rw [PermDatabase.erase_of_apply_eq_none hE]
        exact Nat.le_succ _
      | some y =>
        exact (PermDatabase.size_erase_add_one hE).symm.le
    have h2 : (E₂.erase m₂.1).size ≤ E₂.size := by
      cases hE : E₂.1 m₂.1 with
      | none => rw [PermDatabase.erase_of_apply_eq_none hE]
      | some y => exact Nat.le_of_lt (by rw [← PermDatabase.size_erase_add_one hE]; omega)
    rw [he] at h1
    exact h1.trans (Nat.add_le_add_right h2 1)
  cases p with
  | forward => exact hfwd m m' D D' h
  | inverse =>
    change cpPermInverse S (m, D) (m', D') ≠ 0 at h
    rw [cpPermInverse, Matrix.mul_apply] at h
    obtain ⟨⟨m₁, D₁⟩, -, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hL := left_ne_zero_of_mul h₁
    have hR := right_ne_zero_of_mul h₁
    rw [Matrix.mul_apply] at hL
    obtain ⟨⟨m₀, D₀⟩, -, h₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hL
    have hF₁ := left_ne_zero_of_mul h₀
    have hF₀ := right_ne_zero_of_mul h₀
    rw [kroneckerMap_apply, Matrix.one_apply] at hF₁ hR
    have hD_eq : D = (PermDatabase.symmEquiv S) D₀ := by
      change (1 : Matrix (S × S) (S × S) ℂ) m m₀ * permFlip S D D₀ ≠ 0 at hF₁
      have hr' := right_ne_zero_of_mul hF₁
      rw [permFlip, basisMatrix_apply] at hr'
      split_ifs at hr' with he
      · exact he
      · exact absurd rfl hr'
    have hD'_eq : D₁ = (PermDatabase.symmEquiv S) D' := by
      change (1 : Matrix (S × S) (S × S) ℂ) m₁ m' * permFlip S D₁ D' ≠ 0 at hR
      have hr' := right_ne_zero_of_mul hR
      rw [permFlip, basisMatrix_apply] at hr'
      split_ifs at hr' with he
      · exact he
      · exact absurd rfl hr'
    have hs := hfwd m₀ m₁ D₀ D₁ hF₀
    rw [hD'_eq] at hs
    simp only [PermDatabase.symmEquiv, Equiv.coe_fn_mk, PermDatabase.size_symm] at hs
    rw [hD_eq]
    simpa [PermDatabase.symmEquiv] using hs

variable (S) in
/-- Runtime of the two-sided compressed permutation oracle over `qrpmSpec S`. -/
@[expose, reducible]
noncomputable def compressedPermRuntime : QuantumRuntime (qrpmSpec S) :=
  (cpPermOracle S).toRuntime

private noncomputable def traceToUnit (D : QReg) : MatrixMap D (QReg.of Unit) where
  toFun M := Matrix.of fun _ _ ↦ M.trace
  map_add' _ _ := by ext; simp [Matrix.trace_add]
  map_smul' _ _ := by ext; simp [Matrix.trace_smul]

private theorem traceToUnit_isTP (D : QReg) : (traceToUnit D).IsTP := by
  intro M
  simp [traceToUnit, Matrix.trace]

private theorem traceToUnit_basis {D : QReg} (d₀ : D) :
    traceToUnit D (SubState.basis d₀).matrix = (SubState.basis () : SubState Unit).matrix := by
  ext ⟨⟩ ⟨⟩
  simp [traceToUnit, SubState.matrix_basis]

omit [AddCommGroup S] in
private theorem run_eq_evalDist_of_isQueryBound_zero {L : LocalSig.{u, v}}
    {W : QReg → Type w} {A : QReg} [MeasurableSpace (Σ u, W u)]
    (I : L.Interp) (R₁ : QuantumRuntime (qrpmSpec S))
    {x : QuantumComp L (qrpmSpec S) W A} (hx : x.IsQueryBound 0)
    (hinit : traceToUnit R₁.D R₁.init.matrix = (SubState.basis () : SubState Unit).matrix)
    (ρ : SubState A) :
    R₁.evalDist I x ρ =
      (QuantumRuntime.mk (QReg.of Unit) (SubState.basis ())
        (fun _ ↦ SubInstrument.pure ())).evalDist I x ρ := by
  rcases R₁ with ⟨D₁, σ₁, s₁⟩
  let R₁' : QuantumRuntime (qrpmSpec S) := ⟨D₁, σ₁, fun _ ↦ SubInstrument.pure ()⟩
  let R₂' : QuantumRuntime (qrpmSpec S) :=
    ⟨QReg.of Unit, SubState.basis (), fun _ ↦ SubInstrument.pure ()⟩
  have heq : (QuantumRuntime.mk D₁ σ₁ s₁).run I x = R₁'.run I x :=
    QuantumRuntime.run_congr_of_isQueryBound I hx fun _ h ↦ absurd rfl h
  have hdist : (QuantumRuntime.mk D₁ σ₁ s₁).evalDist I x ρ = R₁'.evalDist I x ρ :=
    congrArg (fun p ↦ DSubInstrument.outcomeMeasure p (ρ.prod σ₁)) heq
  rw [hdist]
  refine (QuantumRuntime.evalDist_eq_of_simulation (R₁ := R₁') (R₂ := R₂') I ?_
    (traceToUnit_isTP D₁) hinit x ρ).symm
  intro _ ⟨⟩
  simp only [R₁', R₂', SubInstrument.branch_pure_self, LinearMap.id_comp, LinearMap.comp_id]

/-- A zero-query program has the same outcome distribution against `compressedPermRuntime` as
against `qrpmEvalDist`. -/
theorem compressedPermRuntime_evalDist_eq_qrpmEvalDist_of_isQueryBound_zero {L : LocalSig.{u, v}}
    {W : QReg → Type w} {A : QReg} [MeasurableSpace (Σ u, W u)] (I : L.Interp)
    {x : QuantumComp L (qrpmSpec S) W A} (hx : x.IsQueryBound 0) (ρ : SubState A) :
    (compressedPermRuntime S).evalDist I x ρ = qrpmEvalDist I x ρ := by
  have hinit1 : traceToUnit (compressedPermRuntime S).D (compressedPermRuntime S).init.matrix =
      (SubState.basis () : SubState Unit).matrix :=
    traceToUnit_basis (D := QReg.of (PermDatabase S)) PermDatabase.empty
  have h1 : (compressedPermRuntime S).evalDist I x ρ =
      (QuantumRuntime.mk (QReg.of Unit) (SubState.basis ())
        (fun _ ↦ SubInstrument.pure ())).evalDist I x ρ :=
    run_eq_evalDist_of_isQueryBound_zero I (compressedPermRuntime S) hx hinit1 ρ
  rw [h1, qrpmEvalDist, sampledEvalDist_eq_sum]
  have hperm (φ : Equiv.Perm S) :
      (permutationRuntime φ).evalDist I x ρ =
        (QuantumRuntime.mk (QReg.of Unit) (SubState.basis ())
          (fun _ ↦ SubInstrument.pure ())).evalDist I x ρ :=
    run_eq_evalDist_of_isQueryBound_zero I (permutationRuntime φ) hx
      (traceToUnit_basis (D := QReg.of Unit) ()) ρ
  simp_rw [hperm]
  ext s _
  rw [smul_apply, FunLike.coe_sum, Finset.sum_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

end Additive

/-! ## Truncated permutation oracle and CM26 simulation bound -/

section TruncatedAndSwap

variable (S : Type) [Fintype S] [DecidableEq S]

/-- Projector `P_size^(t)` onto partial permutations with at most `t` defined edges, acting on
`(S × S) × PermDatabase S`. -/
@[expose]
noncomputable def permSizeProjector (t : ℕ) :
    Matrix ((S × S) × PermDatabase S) ((S × S) × PermDatabase S) ℂ :=
  diagonal fun m ↦ if m.2.size ≤ t then 1 else 0

/-- Truncated two-sided compressed permutation oracle `P_size^(t) O_p P_size^(t)` on `qrpmSpec S`
(paralleling `Quantum.truncatedOracle`). -/
@[expose]
noncomputable def truncatedCpPermOracle [AddCommGroup S] (p : PermutationPort) (t : ℕ) :
    Matrix ((S × S) × PermDatabase S) ((S × S) × PermDatabase S) ℂ :=
  let U : Matrix ((S × S) × PermDatabase S) ((S × S) × PermDatabase S) ℂ :=
    match p with
    | .forward => cpPermForward S
    | .inverse => cpPermInverse S
  permSizeProjector S t * U * permSizeProjector S t

/-- Swap-register unitary `S_y` on `Option S` swapping `none` (`⊥`) and `some y`
(`arXiv:2609.28469`, §3.1). -/
@[expose]
def swapElementMatrix (y : S) : Matrix (Option S) (Option S) ℂ :=
  basisMatrix (Equiv.swap (none : Option S) (some y))

/-- Controlled query operator on `(S × Option S) × PermDatabase S` applying `A x` on the database
register when the query input is `x`. -/
@[expose]
def controlledOption (A : S → Matrix (PermDatabase S) (PermDatabase S) ℂ) :
    Matrix ((S × Option S) × PermDatabase S) ((S × Option S) × PermDatabase S) ℂ :=
  Matrix.of fun p p' ↦ if p.1 = p'.1 then A p.1.1 p.2 p'.2 else 0

/-- Uncompressed swap-oracle unitary acting on `(S × Option S) × PermDatabase S`: applies `S_{D(x)}`
when `x ∈ dom(D)` and the identity when `x ∉ dom(D)`. -/
@[expose]
noncomputable def swapTableOracle :
    Matrix ((S × Option S) × PermDatabase S) ((S × Option S) × PermDatabase S) ℂ :=
  Matrix.of fun p p' ↦
    if p.1.1 = p'.1.1 ∧ p.2 = p'.2 then
      match p'.2.1 p'.1.1 with
      | none => if p.1.2 = p'.1.2 then 1 else 0
      | some y => swapElementMatrix S y p.1.2 p'.1.2
    else 0

theorem swapTableOracle_mem_unitaryGroup :
    swapTableOracle S ∈ unitaryGroup ((S × Option S) × PermDatabase S) ℂ := by
  refine mem_unitaryGroup_iff'.mpr ?_
  ext ⟨⟨x, a⟩, D⟩ ⟨⟨x', b⟩, D'⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  simp_rw [conjTranspose_apply]
  by_cases hxd : x = x' ∧ D = D'
  · rcases hxd with ⟨rfl, rfl⟩
    have hsplit : ∑ m : (S × Option S) × PermDatabase S,
        star (swapTableOracle S m ((x, a), D)) * swapTableOracle S m ((x, b), D) =
        ∑ c : Option S, star (swapTableOracle S ((x, c), D) ((x, a), D)) *
          swapTableOracle S ((x, c), D) ((x, b), D) := by
      rw [Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single D (fun E _ hE ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [swapTableOracle, hE]) (by simp)]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x (fun y _ hy ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [swapTableOracle, hy]) (by simp)]
    rw [hsplit]
    cases hDx : D.1 x with
    | none =>
      trans ∑ c : Option S, (if c = a then (1 : ℂ) else 0) * (if c = b then 1 else 0)
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [swapTableOracle, Matrix.of_apply, true_and]
        rw [hDx]
        simp
      · rw [Finset.sum_eq_single a (fun c _ hc ↦ by simp [hc]) (by simp)]
        by_cases hab : a = b
        · simp [hab]
        · simp [hab]
    | some y =>
      have hU : swapElementMatrix S y ∈ unitaryGroup (Option S) ℂ :=
        basisMatrix_perm_mem_unitaryGroup _
      have hUm := congrFun (congrFun (mem_unitaryGroup_iff'.mp hU) a) b
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] at hUm
      simp_rw [conjTranspose_apply] at hUm
      simpa [swapTableOracle, hDx] using hUm
  · rw [ite_eq_right fun he ↦ hxd
      ⟨congrArg (fun z : (S × Option S) × PermDatabase S ↦ z.1.1) he,
        congrArg Prod.snd he⟩]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases m with ⟨⟨xm, am⟩, Dm⟩
    by_cases h1 : xm = x ∧ Dm = D
    · have h2 : ¬ (xm = x' ∧ Dm = D') := fun h ↦ hxd ⟨h1.1.symm.trans h.1, h1.2.symm.trans h.2⟩
      simp [swapTableOracle, h2]
    · simp [swapTableOracle, h1]

private theorem controlledOption_compressPermAt_mem_unitaryGroup :
    controlledOption (S := S) (compressPermAt S) ∈
      unitaryGroup ((S × Option S) × PermDatabase S) ℂ := by
  refine mem_unitaryGroup_iff.mpr ?_
  ext ⟨m, D⟩ ⟨m', D'⟩
  have hconj : (controlledOption (S := S) (compressPermAt S))ᴴ =
      controlledOption (S := S) (compressPermAt S) := by
    ext ⟨a, d⟩ ⟨b, e⟩
    rw [conjTranspose_apply, controlledOption, Matrix.of_apply, Matrix.of_apply]
    by_cases hm : a = b
    · subst hm
      simpa using congrFun (congrFun (conjTranspose_compressPermAt a.1) d) e
    · simp [hm, Ne.symm hm]
  rw [Matrix.star_eq_conjTranspose, hconj, Matrix.mul_apply, Matrix.one_apply]
  by_cases hm : m = m'
  · subst hm
    have hsplit : ∑ x : (S × Option S) × PermDatabase S,
        controlledOption S (compressPermAt S) (m, D) x *
          controlledOption S (compressPermAt S) x (m, D') =
        ∑ d : PermDatabase S, compressPermAt S m.1 D d * compressPermAt S m.1 d D' := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp [controlledOption]
      · intro k _ hk
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        simp [controlledOption, hk.symm]
      · simp
    rw [hsplit]
    have hmul := congrFun (congrFun (compressPermAt_mul_self m.1) D) D'
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    simpa [Prod.mk.injEq] using hmul
  · rw [ite_eq_right fun h ↦ hm (congrArg Prod.fst h)]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hmx : m = x.1
    · have hxm : x.1 ≠ m' := hmx ▸ hm
      simp [controlledOption, hxm]
    · simp [controlledOption, hmx]

/-- Forward swap unitary `cpO` of Carolan–Majenz (`arXiv:2609.28469`, Definition 3.6). -/
@[expose]
noncomputable def cpSwapForward :
    Matrix ((S × Option S) × PermDatabase S) ((S × Option S) × PermDatabase S) ℂ :=
  controlledOption S (compressPermAt S) *
    swapTableOracle S *
    controlledOption S (compressPermAt S)

/-- Inverse swap unitary `cpO⁻¹ = (1 ⊗ F) cpO (1 ⊗ F)` (`arXiv:2609.28469`, Definition 3.6). -/
@[expose]
noncomputable def cpSwapInverse :
    Matrix ((S × Option S) × PermDatabase S) ((S × Option S) × PermDatabase S) ℂ :=
  ((1 : Matrix (S × Option S) (S × Option S) ℂ) ⊗ₖ permFlip S) *
    cpSwapForward S *
    ((1 : Matrix (S × Option S) (S × Option S) ℂ) ⊗ₖ permFlip S)

theorem cpSwapForward_mem_unitaryGroup :
    cpSwapForward S ∈ unitaryGroup ((S × Option S) × PermDatabase S) ℂ :=
  mul_mem (mul_mem (controlledOption_compressPermAt_mem_unitaryGroup S)
    (swapTableOracle_mem_unitaryGroup S))
    (controlledOption_compressPermAt_mem_unitaryGroup S)

theorem cpSwapInverse_mem_unitaryGroup :
    cpSwapInverse S ∈ unitaryGroup ((S × Option S) × PermDatabase S) ℂ := by
  have hF : ((1 : Matrix (S × Option S) (S × Option S) ℂ) ⊗ₖ permFlip S) ∈ unitaryGroup _ ℂ :=
    kronecker_mem_unitary (one_mem _) (permFlip_mem_unitaryGroup (S := S))
  exact mul_mem (mul_mem hF (cpSwapForward_mem_unitaryGroup S)) hF

/-- Carolan–Majenz swap-register two-sided compressed permutation oracle (`arXiv:2609.28469`,
Definition 3.6) over `swapPermSpec S`. -/
@[expose, reducible]
noncomputable def cpSwapOracle :
    EmulatedOracle PermutationPort (fun _ ↦ QReg.of (S × Option S)) where
  S := QReg.of (PermDatabase S)
  init := SubState.basis PermDatabase.empty
  U
    | .forward => cpSwapForward S
    | .inverse => cpSwapInverse S
  unitary
    | .forward => cpSwapForward_mem_unitaryGroup S
    | .inverse => cpSwapInverse_mem_unitaryGroup S

/-- The Carolan–Majenz (`arXiv:2609.28469`, Corollary 4.3) simulation distinguishing error:
`min 1 (120 q / √(N - q + 1) + q (q + 1) / (N - 2 q + 1))` when `2 * q ≤ N`, and `1` otherwise
(avoiding negative denominators when queries exceed half the permutation domain). When used with
additive XOR queries (`qrpmSpec S`), instantiate at `q_swap := 2 * t`. -/
@[expose]
noncomputable def cm26SimError (N q : ℕ) : ℝ≥0∞ :=
  if 2 * q ≤ N then
    min 1 (ENNReal.ofReal
      (120 * (q : ℝ) / Real.sqrt ((N : ℝ) - q + 1) +
        ((q * (q + 1) : ℕ) : ℝ) / ((N : ℝ) - 2 * q + 1)))
  else 1

@[simp]
theorem cm26SimError_zero (N : ℕ) : cm26SimError N 0 = 0 := by
  simp [cm26SimError]

theorem cm26SimError_le_one (N q : ℕ) : cm26SimError N q ≤ 1 := by
  unfold cm26SimError
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- Simulation predicate in the QRPM: for every `t`-query quantum computation over `qrpmSpec S`,
the acceptance probabilities against `R` and against `qrpmEvalDistMap` differ by at most `κ t`. -/
@[expose]
def SimulatesQRPM [AddCommGroup S] (R : QuantumRuntime (qrpmSpec S)) (κ : ℕ → ℝ≥0∞) : Prop :=
  ∀ (t : ℕ) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v} (qrpmSpec S) W A)
    (f : (Σ u, W u) → Bool) (ρ : SubState A), x.IsTotalQueryBound t →
    R.evalDistMap .instruments x ρ f {true} ≤
        qrpmEvalDistMap .instruments x ρ (fun _ ↦ f) {true} + κ t ∧
      qrpmEvalDistMap .instruments x ρ (fun _ ↦ f) {true} ≤
        R.evalDistMap .instruments x ρ f {true} + κ t

end TruncatedAndSwap

end OracleConstruction

end Quantum

