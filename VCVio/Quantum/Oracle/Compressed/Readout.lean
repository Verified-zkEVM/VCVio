/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.TargetDatabase
public import QuantumFoundations.MatrixMap.Norm
import VCVio.Quantum.Foundations.TraceComparison
import QuantumFoundations.MatrixMap.OpNorm
import QuantumFoundations.Pure.Tensor
import QuantumFoundations.Pure.Vector

/-!
# Classical readouts of the decompressed database

A classical computation that reads the random oracle at the end of a run sees the database in the
decompressed basis: every cell is decompressed by `Quantum.cellCompress` (an involution) and then
measured. A predicate `p` of the decompressed database is read by the Kraus operator
`Quantum.readoutKraus p = diag(p) · compressAll`, whose effect is `compressAll · diag(p) ·
compressAll`.

## Target reads on the good subspace

An adaptive reader inspects cells one after another. Its *first* read of a cell `x` happens at a
rank determined by the other cells, since the earlier reads all inspect other cells. A cell of the
good subspace of a target assignment `T` (`Quantum.goodProjector T`) holds no recorded target value
and no component along `|φ₀⟩`, so its decompressed value lies in the target set `t = T x` with
weight at most `|t| / |Y|` times the weight of the blank cell. Hence the first reads at `k` ranks
hit a target with weight at most `k ε` times the incoming trace when every target set has density
at most `ε` (`Quantum.re_trace_conj_readoutKraus_targetRead_le`).

## Splitting off the good subspace

For a contraction `R` and any operator `P`, the root of `tr(R ρ Rᴴ)` is at most the root of
`tr(R P ρ Pᴴ Rᴴ)` plus the root of `tr((1 - P) ρ (1 - P)ᴴ)`
(`Quantum.rpow_inv_two_trace_conj_le_add_of_contraction`). With `P` the good projector, the target
reads of a final state cost the root of `k ε` times its trace plus the root of its weight outside
the good subspace (`Quantum.rpow_inv_two_trace_conj_readoutKraus_targetRead_le`).
-/

public section

open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace Quantum

variable {X Y : Type*}

/-! ## Target predicates -/

/-- The cell values at which a read hits the target set `t`: the values in `t` and the blank
cell, which a cell of the good subspace never shows after decompression. -/
@[expose]
def CellHit (t : Finset Y) : Option Y → Prop
  | none => True
  | some y => y ∈ t

instance [DecidableEq Y] (t : Finset Y) : DecidablePred (CellHit t)
  | none => isTrue trivial
  | some y => inferInstanceAs (Decidable (y ∈ t))

/-- Some first read hits a target: `read m` names the cell read for the first time at rank `m`
(or `none`), and the decompressed value of that cell hits its target set. -/
@[expose]
def TargetRead {ι : Type*} (T : X → Option (Finset Y)) (read : ι → Database X Y → Option X)
    (f : Database X Y) : Prop :=
  ∃ m x t, read m f = some x ∧ T x = some t ∧ CellHit t (f x)

/-- A first read of a cell whose decompressed value hits its target set is a target read. -/
theorem TargetRead.intro {ι : Type*} {T : X → Option (Finset Y)}
    {read : ι → Database X Y → Option X} {f : Database X Y} (m : ι) {x : X} {t : Finset Y}
    (hread : read m f = some x) (hT : T x = some t) (hit : CellHit t (f x)) :
    TargetRead T read f :=
  ⟨m, x, t, hread, hT, hit⟩

@[simp]
theorem cellHit_none (t : Finset Y) : CellHit t none := trivial

@[simp]
theorem cellHit_some (t : Finset Y) (y : Y) : CellHit t (some y) ↔ y ∈ t := Iff.rfl

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! ## The readout Kraus operator -/

/-- The Kraus operator reading the predicate `p` of the decompressed database: decompress every
cell, then keep the databases satisfying `p`. -/
@[expose]
noncomputable def readoutKraus (p : Database X Y → Prop) [DecidablePred p] :
    Matrix (Database X Y) (Database X Y) ℂ :=
  diagonal (fun f => if p f then 1 else 0) * compressAll X Y

/-- A readout is a contraction. -/
theorem l2_opNorm_readoutKraus_le [Nonempty Y] (p : Database X Y → Prop) [DecidablePred p] :
    ‖readoutKraus p‖ ≤ 1 := by
  rw [readoutKraus]
  refine (l2_opNorm_mul _ _).trans ?_
  have h₁ : ‖(diagonal fun f => if p f then 1 else 0 : Matrix (Database X Y) (Database X Y) ℂ)‖
      ≤ 1 := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro f
    split_ifs <;> simp
  have h₂ : ‖compressAll X Y‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self (by
    rw [conjTranspose_compressAll, compressAll_mul_self])
  nlinarith [norm_nonneg (compressAll X Y),
    norm_nonneg (diagonal fun f => if p f then (1 : ℂ) else 0)]

/-! ## One cell -/

section cell

private theorem sum_norm_sq_le_of_cellCompress [Nonempty Y] (ψ : Option Y → ℂ) :
    ∑ c, ‖ψ c‖ ^ 2 ≤ ∑ c, ‖(cellCompress Y *ᵥ ψ) c‖ ^ 2 := by
  have hc : ‖cellCompress Y‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self (by
    rw [conjTranspose_cellCompress, cellCompress_mul_self])
  have h := sum_norm_mulVec_sq_le (cellCompress Y) (cellCompress Y *ᵥ ψ)
  rw [mulVec_mulVec, cellCompress_mul_self, one_mulVec] at h
  have : ‖cellCompress Y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (cellCompress Y)]
  nlinarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) =>
    sq_nonneg ‖(cellCompress Y *ᵥ ψ) c‖]

/-- **One-cell target read.** On the image of the good projector of a target set `t`, the
decompressed cell hits `t` with weight at most `|t| / |Y|` times its total weight. -/
theorem sum_cellHit_norm_sq_cellCompress_le [Nonempty Y] (t : Finset Y) (φ : Option Y → ℂ) :
    ∑ c, (if CellHit t c then ‖(cellCompress Y *ᵥ (cellGoodProjector t *ᵥ φ)) c‖ ^ 2 else 0) ≤
      (t.card / Fintype.card Y : ℝ) *
        ∑ c, ‖(cellCompress Y *ᵥ (cellGoodProjector t *ᵥ φ)) c‖ ^ 2 := by
  set ψ := cellGoodProjector t *ᵥ φ with hψ
  have hsum : ∑ y, ψ (some y) = 0 := sum_cellGoodProjector_mulVec_some t φ
  have htarget (y : Y) (hy : y ∈ t) : ψ (some y) = 0 := by
    rw [hψ, cellGoodProjector_mulVec]
    simp [hy]
  have hnone : (cellCompress Y *ᵥ ψ) none = 0 := by
    simp [mulVec, dotProduct, Fintype.sum_option, ← Finset.mul_sum, hsum]
  have hsome (y : Y) (hy : y ∈ t) : (cellCompress Y *ᵥ ψ) (some y) = cellAmp Y * ψ none := by
    simp only [mulVec, dotProduct, Fintype.sum_option, cellCompress_some_none,
      cellCompress_some_some, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, hsum, mul_zero, sub_zero,
      htarget y hy, add_zero]
  have hamp : ‖cellAmp Y‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
    have h := congrArg (‖·‖) (cellAmp_mul_self Y)
    simp only [norm_mul, norm_inv, Complex.norm_natCast] at h
    rw [sq, h]
  have hleft : ∑ c, (if CellHit t c then ‖(cellCompress Y *ᵥ ψ) c‖ ^ 2 else 0) =
      (t.card / Fintype.card Y : ℝ) * ‖ψ none‖ ^ 2 := by
    rw [Fintype.sum_option, hnone, norm_zero, zero_pow two_ne_zero, ite_self, zero_add]
    calc ∑ y, (if CellHit t (some y) then ‖(cellCompress Y *ᵥ ψ) (some y)‖ ^ 2 else 0)
        = ∑ y, (if y ∈ t then (Fintype.card Y : ℝ)⁻¹ * ‖ψ none‖ ^ 2 else 0) :=
          Finset.sum_congr rfl fun y _ => by
            change (if y ∈ t then _ else _) = _
            split_ifs with hy
            · rw [hsome y hy, norm_mul, mul_pow, hamp]
            · rfl
      _ = _ := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            div_eq_mul_inv]
          ring
  have hnone_le : ‖ψ none‖ ^ 2 ≤ ∑ c, ‖(cellCompress Y *ᵥ ψ) c‖ ^ 2 :=
    (Finset.single_le_sum (f := fun c => ‖ψ c‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ none)).trans (sum_norm_sq_le_of_cellCompress ψ)
  rw [hleft]
  exact mul_le_mul_of_nonneg_left hnone_le (by positivity)

end cell

/-! ## Fibres of a single-cell operator -/

section fibre

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The database with the cell `x` set to `c` and the other cells given by `r`. -/
abbrev splitCell (x : X) (c : Option Y) (r : {j // j ≠ x} → Option Y) : Database X Y :=
  (Equiv.funSplitAt x (Option Y)).symm (c, r)

/-- An operator acting on the cell `x` alone acts on each fibre of the other cells. -/
theorem one_kronecker_piKron_mulSingle_mulVec_splitCell (x : X)
    (K : Matrix (Option Y) (Option Y) ℂ) (w : A × Database X Y → ℂ) (a : A) (c : Option Y)
    (r : {j // j ≠ x} → Option Y) :
    (((1 : Matrix A A ℂ) ⊗ₖ piKron (Pi.mulSingle x K)) *ᵥ w) (a, splitCell x c r) =
      (K *ᵥ fun c' => w (a, splitCell x c' r)) c := by
  classical
  have hprod (c' : Option Y) (r' : {j // j ≠ x} → Option Y) :
      piKron (Pi.mulSingle x K) (splitCell x c r) (splitCell x c' r') =
        if r = r' then K c c' else 0 := by
    rw [piKron_mulSingle_apply]
    have hx : ∀ (c'' : Option Y) r'', splitCell x c'' r'' x = c'' := fun c'' r'' => by
      simp [splitCell, Equiv.funSplitAt_symm_apply]
    have hj : ∀ (c'' : Option Y) r'' (j : X) (h : j ≠ x), splitCell x c'' r'' j = r'' ⟨j, h⟩ :=
      fun c'' r'' j h => by simp [splitCell, Equiv.funSplitAt_symm_apply, h]
    rw [hx, hx]
    by_cases hr : r = r'
    · subst hr
      rw [ite_eq_left_iff.2 fun h => absurd rfl h, Finset.prod_eq_one fun j hj' => by
        rw [hj c r j (Finset.ne_of_mem_erase hj'), hj c' r j (Finset.ne_of_mem_erase hj'),
          Matrix.one_apply_eq], mul_one]
    · rw [ite_eq_right_iff.2 fun h => absurd h hr]
      obtain ⟨⟨j, hjx⟩, hne⟩ := Function.ne_iff.1 hr
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := j)
        (Finset.mem_erase.2 ⟨hjx, Finset.mem_univ j⟩) ?_)
      rw [hj c r j hjx, hj c' r' j hjx, Matrix.one_apply_ne hne]
  have hrow : (((1 : Matrix A A ℂ) ⊗ₖ piKron (Pi.mulSingle x K)) *ᵥ w) (a, splitCell x c r) =
      ∑ f, piKron (Pi.mulSingle x K) (splitCell x c r) f * w (a, f) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  rw [hrow, ← (Equiv.funSplitAt x (Option Y)).symm.sum_comp, Fintype.sum_prod_type]
  change ∑ c', ∑ r', piKron (Pi.mulSingle x K) (splitCell x c r) (splitCell x c' r') *
    w (a, splitCell x c' r') = _
  simp only [hprod, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- A pi-tensor product splits into its factor at the cell `x` and the remaining factors. -/
theorem piKron_eq_mulSingle_mul_update (M : X → Matrix (Option Y) (Option Y) ℂ) (x : X) :
    piKron M = piKron (Pi.mulSingle x (M x)) * piKron (Function.update M x 1) := by
  rw [piKron_mul]
  congr 1
  funext j
  by_cases hj : j = x
  · subst hj
    simp
  · simp [Pi.mulSingle_eq_of_ne hj, Function.update_of_ne hj]

end fibre

/-! ## Target reads -/

section target

variable {A : Type*} [Fintype A] [DecidableEq A]

open Classical in
/-- **Target reads on the good subspace, on vectors.** After the good projector of the targets,
the first reads at the ranks `m : ι` hit a target with weight at most `|ι| ε` times the squared norm
of the incoming vector. -/
theorem sum_norm_sq_readoutKraus_targetRead_le [Nonempty Y] {ι : Type*} [Fintype ι]
    (T : X → Option (Finset Y)) {ε : ℝ}
    (hε : 0 ≤ ε) (hT : ∀ x t, T x = some t → (t.card : ℝ) ≤ ε * Fintype.card Y)
    (read : ι → Database X Y → Option X)
    (off : ∀ m f f' x, read m f = some x → (∀ j, j ≠ x → f j = f' j) → read m f' = some x)
    (v : A × Database X Y → ℂ) :
    ∑ j, ‖(((1 : Matrix A A ℂ) ⊗ₖ (readoutKraus (TargetRead T read) * goodProjector T)) *ᵥ v)
      j‖ ^ 2 ≤ Fintype.card ι * ε * ∑ j, ‖v j‖ ^ 2 := by
  classical
  let M : X → Matrix (Option Y) (Option Y) ℂ := fun j => cellCompress Y * goodCell (T j)
  let u := ((1 : Matrix A A ℂ) ⊗ₖ piKron M) *ᵥ v
  have hCG : compressAll X Y * goodProjector T = piKron M := by
    rw [compressAll, goodProjector, piKron_mul]
  have hu : ((1 : Matrix A A ℂ) ⊗ₖ (readoutKraus (TargetRead T read) * goodProjector T)) *ᵥ v =
      ((1 : Matrix A A ℂ) ⊗ₖ diagonal fun f => if TargetRead T read f then 1 else 0) *ᵥ u := by
    rw [readoutKraus, Matrix.mul_assoc, hCG, mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul]
  have hdiag (j : A × Database X Y) :
      ‖(((1 : Matrix A A ℂ) ⊗ₖ diagonal fun f => if TargetRead T read f then 1 else 0) *ᵥ u)
        j‖ ^ 2 = if TargetRead T read j.2 then ‖u j‖ ^ 2 else 0 := by
    rw [← diagonal_one, diagonal_kronecker_diagonal, mulVec_diagonal]
    split_ifs <;> simp
  -- the read is a single cell, so the target event splits over cells
  let R (m : ι) (x : X) (f : Database X Y) : Prop := read m f = some x
  let Q (x : X) (f : Database X Y) : Prop := ∃ t, T x = some t ∧ CellHit t (f x)
  have hcases (m : ι) (f : Database X Y) : read m f = none ∨ ∃ x, read m f = some x := by
    cases read m f <;> simp
  have hsplit (f : Database X Y) (w : ℝ) (hw : 0 ≤ w) :
      (if TargetRead T read f then w else 0) ≤ ∑ m, ∑ x, if R m x f ∧ Q x f then w else 0 := by
    split_ifs with hf
    · obtain ⟨m, x, t, hr, ht, hc⟩ := hf
      have hle : w ≤ ∑ x', if R m x' f ∧ Q x' f then w else 0 := by
        refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun x' =>
          if R m x' f ∧ Q x' f then w else 0) (fun _ _ => by split_ifs <;> simp [hw])
          (Finset.mem_univ x))
        exact (ite_eq_left_iff.2 fun h => absurd ⟨hr, t, ht, hc⟩ h).symm
      exact hle.trans (Finset.single_le_sum (f := fun m' => ∑ x', if R m' x' f ∧ Q x' f then w
        else 0) (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [hw])
        (Finset.mem_univ m))
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> simp [hw]
  have hread (m : ι) (f : Database X Y) (w : ℝ) (hw : 0 ≤ w) :
      ∑ x, (if R m x f then w else 0) ≤ w := by
    rcases hcases m f with hr | ⟨x, hr⟩
    · simp [R, hr, hw]
    · rw [Finset.sum_eq_single x (fun y _ hy => by simp [R, hr, Ne.symm hy]) (by simp)]
      simp [R, hr]
  -- one cell at a time
  have hcell (m : ι) (x : X) :
      ∑ j : A × Database X Y, (if R m x j.2 ∧ Q x j.2 then ‖u j‖ ^ 2 else 0) ≤
        ε * ∑ j : A × Database X Y, (if R m x j.2 then ‖u j‖ ^ 2 else 0) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← (Equiv.funSplitAt x (Option Y)).symm.sum_comp,
      ← (Equiv.funSplitAt x (Option Y)).symm.sum_comp, Fintype.sum_prod_type_right,
      Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hR (c : Option Y) : R m x (splitCell x c r) ↔ R m x (splitCell x none r) :=
      ⟨fun h => off m _ _ x h fun j hj => by simp [splitCell, Equiv.funSplitAt_symm_apply, hj],
        fun h => off m _ _ x h fun j hj => by simp [splitCell, Equiv.funSplitAt_symm_apply, hj]⟩
    change ∑ c, (if R m x (splitCell x c r) ∧ Q x (splitCell x c r) then
      ‖u (a, splitCell x c r)‖ ^ 2 else 0) ≤
        ε * ∑ c, (if R m x (splitCell x c r) then ‖u (a, splitCell x c r)‖ ^ 2 else 0)
    simp only [hR]
    by_cases hr : R m x (splitCell x none r)
    · simp only [hr, true_and, ite_true]
      have hval (c : Option Y) : splitCell x c r x = c := by
        simp [splitCell, Equiv.funSplitAt_symm_apply]
      rcases Option.eq_none_or_eq_some (T x) with hTx | ⟨t, hTx⟩
      · simp only [Q, hTx, reduceCtorEq, false_and, exists_false, ite_false,
          Finset.sum_const_zero]
        exact mul_nonneg hε (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · let φ : Option Y → ℂ := fun c =>
          (((1 : Matrix A A ℂ) ⊗ₖ piKron (Function.update M x 1)) *ᵥ v) (a, splitCell x c r)
        have hfib (c : Option Y) : u (a, splitCell x c r) =
            (cellCompress Y *ᵥ (cellGoodProjector t *ᵥ φ)) c := by
          change (((1 : Matrix A A ℂ) ⊗ₖ piKron M) *ᵥ v) (a, splitCell x c r) = _
          rw [piKron_eq_mulSingle_mul_update M x, ← Matrix.one_mul (1 : Matrix A A ℂ),
            mul_kronecker_mul, ← mulVec_mulVec, one_kronecker_piKron_mulSingle_mulVec_splitCell,
            mulVec_mulVec]
          simp only [M, hTx, goodCell_some]
          rfl
        have hQ (c : Option Y) : Q x (splitCell x c r) ↔ CellHit t c := by
          simp [Q, hTx, hval]
        simp only [hQ, hfib]
        refine (sum_cellHit_norm_sq_cellCompress_le t φ).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
        exact hT x t hTx
    · simp only [hr, false_and, ite_false, Finset.sum_const_zero, mul_zero, le_refl]
  -- the good projector and the compression do not increase the norm
  have hcontract : ∑ j, ‖u j‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 := by
    have hnorm : ‖(1 : Matrix A A ℂ) ⊗ₖ piKron M‖ ≤ 1 := by
      refine (l2_opNorm_one_kronecker_le _).trans ?_
      rw [← hCG]
      refine (l2_opNorm_mul _ _).trans ?_
      have h₁ : ‖compressAll X Y‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self (by
        rw [conjTranspose_compressAll, compressAll_mul_self])
      have h₂ : ‖goodProjector T‖ ≤ 1 :=
        l2_opNorm_le_one_of_isStarProjection (isStarProjection_goodProjector T)
      nlinarith [norm_nonneg (compressAll X Y), norm_nonneg (goodProjector T)]
    have h := sum_norm_mulVec_sq_le ((1 : Matrix A A ℂ) ⊗ₖ piKron M) v
    have : ‖(1 : Matrix A A ℂ) ⊗ₖ piKron M‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg ((1 : Matrix A A ℂ) ⊗ₖ piKron M)]
    nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖v j‖]
  rw [hu]
  simp only [hdiag]
  have hu0 : 0 ≤ ∑ j, ‖u j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ j : A × Database X Y, (if TargetRead T read j.2 then ‖u j‖ ^ 2 else 0)
      ≤ ∑ j : A × Database X Y, ∑ m, ∑ x, (if R m x j.2 ∧ Q x j.2 then ‖u j‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun j _ => hsplit j.2 _ (sq_nonneg _)
    _ = ∑ m, ∑ x, ∑ j : A × Database X Y, (if R m x j.2 ∧ Q x j.2 then ‖u j‖ ^ 2 else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ ≤ ∑ m, ∑ x, ε * ∑ j : A × Database X Y, (if R m x j.2 then ‖u j‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun x _ => hcell m x
    _ = ∑ m, ε * ∑ j : A × Database X Y, ∑ x, (if R m x j.2 then ‖u j‖ ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ∑ _m : ι, ε * ∑ j, ‖u j‖ ^ 2 :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => hread m j.2 _ (sq_nonneg _)) hε
    _ ≤ ∑ _m : ι, ε * ∑ j, ‖v j‖ ^ 2 :=
        Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left hcontract hε
    _ = Fintype.card ι * ε * ∑ j, ‖v j‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

open Classical in
/-- **Target reads on the good subspace.** Let every target set of `T` have density at most `ε`,
and let `read m` name the cell read for the first time at rank `m`, a cell determined by the other
cells of the decompressed database. Then, on every positive semidefinite input, the weight of the
target hits of these reads after the good projector of `T` is at most `|ι| ε` times the trace. -/
theorem re_trace_conj_readoutKraus_targetRead_le [Nonempty Y] {ι : Type*} [Fintype ι]
    (T : X → Option (Finset Y))
    {ε : ℝ} (hε : 0 ≤ ε) (hT : ∀ x t, T x = some t → (t.card : ℝ) ≤ ε * Fintype.card Y)
    (read : ι → Database X Y → Option X)
    (off : ∀ m f f' x, read m f = some x → (∀ j, j ≠ x → f j = f' j) → read m f' = some x)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (hρ : ρ.PosSemidef) :
    (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ
      (readoutKraus (TargetRead T read) * goodProjector T)) ρ).trace.re ≤
        Fintype.card ι * ε * ρ.trace.re := by
  classical
  have hkε : 0 ≤ Fintype.card ι * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have h := MatrixMap.trace_conj_le_add_of_mulVec
    ((1 : Matrix A A ℂ) ⊗ₖ (readoutKraus (TargetRead T read) * goodProjector T))
    (0 : Matrix (A × Database X Y) (A × Database X Y) ℂ)
    (((√(Fintype.card ι * ε) : ℝ) : ℂ) • (1 : Matrix (A × Database X Y) (A × Database X Y) ℂ))
    (fun v => by
      simp only [zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add, smul_mulVec, one_mulVec,
        Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hkε, ← Finset.mul_sum]
      exact sum_norm_sq_readoutKraus_targetRead_le T hε hT read off v) hρ
  rw [MatrixMap.conj_apply, MatrixMap.conj_apply, MatrixMap.conj_apply, conjTranspose_smul,
    conjTranspose_one, Matrix.zero_mul, Matrix.zero_mul, trace_zero, Complex.zero_re,
    ENNReal.ofReal_zero, zero_add, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, trace_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hkε, Complex.re_ofReal_mul] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hkε hρ.trace_re_nonneg)).1 h

end target

/-! ## Splitting off a projector -/

section split

private theorem sqrt_sum_norm_sq_add_le {W : Type*} [Fintype W] (a b : W → ℂ) :
    √(∑ w, ‖(a + b) w‖ ^ 2) ≤ √(∑ w, ‖a w‖ ^ 2) + √(∑ w, ‖b w‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 a : EuclideanSpace ℂ W) (WithLp.toLp 2 b)
  simpa only [EuclideanSpace.norm_eq, ← WithLp.toLp_add, PiLp.toLp_apply] using h

/-- **Splitting a contraction at an operator.** For a contraction `R` and any operator `P`, the
root of the weight `tr(R ρ Rᴴ)` is at most the root of the weight `tr(R P ρ Pᴴ Rᴴ)` plus the root
of the weight `tr((1 - P) ρ (1 - P)ᴴ)`. For an orthogonal projector `P` the last weight is the
weight `tr((1 - P) ρ)` outside `P`. -/
theorem rpow_inv_two_trace_conj_le_add_of_contraction.{u} {A W : Type u} [Fintype A]
    [DecidableEq A] [Fintype W] (R : Matrix W A ℂ) (hR : ‖R‖ ≤ 1)
    (P : Matrix A A ℂ) {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    ENNReal.ofReal (MatrixMap.conj R ρ).trace.re ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (MatrixMap.conj (R * P) ρ).trace.re ^ (2⁻¹ : ℝ) +
        ENNReal.ofReal (MatrixMap.conj (1 - P) ρ).trace.re ^ (2⁻¹ : ℝ) := by
  have h := MatrixMap.rpow_inv_two_trace_conj_le_add_of_mulVec R (R * P) (1 - P) 1 zero_le_one
    (fun v => by
      have hsplit : R *ᵥ v = (R * P) *ᵥ v + R *ᵥ ((1 - P) *ᵥ v) := by
        rw [mulVec_mulVec, ← add_mulVec, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
      have hc : ∑ w, ‖(R *ᵥ ((1 - P) *ᵥ v)) w‖ ^ 2 ≤ ∑ a, ‖((1 - P) *ᵥ v) a‖ ^ 2 := by
        refine (sum_norm_mulVec_sq_le R _).trans ?_
        have : ‖R‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg R]
        nlinarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg ‖((1 - P) *ᵥ v) a‖]
      rw [one_mul]
      change √(∑ w, ‖(R *ᵥ v) w‖ ^ 2) ≤ _
      rw [hsplit]
      exact (sqrt_sum_norm_sq_add_le _ _).trans
        (add_le_add le_rfl (Real.sqrt_le_sqrt hc))) hρ
  simpa only [one_mul] using h

end split

/-! ## Target reads of a final state -/

section finalState

variable {W : Type*} [Fintype W] [DecidableEq W]

open Classical in
/-- **Target reads of a run's final state.** Let every target set of `T` have density at most
`ε`, and let `read m` name the cell read for the first time at rank `m`, determined by the other
cells. The root of the weight of the target hits of these reads is at most the root of `k ε` times
the trace, for `k` ranks, plus the root of the weight outside the good projector of `T`. -/
theorem rpow_inv_two_trace_conj_readoutKraus_targetRead_le [Nonempty Y] {ι : Type*} [Fintype ι]
    (T : X → Option (Finset Y)) {ε : ℝ}
    (hε : 0 ≤ ε) (hT : ∀ x t, T x = some t → (t.card : ℝ) ≤ ε * Fintype.card Y)
    (read : ι → Database X Y → Option X)
    (off : ∀ m f f' x, read m f = some x → (∀ j, j ≠ x → f j = f' j) → read m f' = some x)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ} (hρ : ρ.PosSemidef) :
    ENNReal.ofReal (MatrixMap.conj ((1 : Matrix W W ℂ) ⊗ₖ readoutKraus (TargetRead T read)) ρ
        ).trace.re ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (Fintype.card ι * ε * ρ.trace.re) ^ (2⁻¹ : ℝ) +
        ENNReal.ofReal (MatrixMap.conj ((1 : Matrix W W ℂ) ⊗ₖ (1 - goodProjector T)) ρ
          ).trace.re ^ (2⁻¹ : ℝ) := by
  have hR : ‖(1 : Matrix W W ℂ) ⊗ₖ readoutKraus (TargetRead T read)‖ ≤ 1 :=
    (l2_opNorm_one_kronecker_le _).trans (l2_opNorm_readoutKraus_le _)
  refine (rpow_inv_two_trace_conj_le_add_of_contraction _ hR
    ((1 : Matrix W W ℂ) ⊗ₖ goodProjector T) hρ).trans (add_le_add ?_ (le_of_eq ?_))
  · rw [← mul_kronecker_mul, Matrix.one_mul]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (re_trace_conj_readoutKraus_targetRead_le T hε hT read off hρ)) (by norm_num)
  · have h : (1 : Matrix (W × Database X Y) (W × Database X Y) ℂ) -
        (1 : Matrix W W ℂ) ⊗ₖ goodProjector T = (1 : Matrix W W ℂ) ⊗ₖ (1 - goodProjector T) := by
      rw [sub_eq_iff_eq_add, ← kronecker_add, sub_add_cancel, one_kronecker_one]
    rw [h]

end finalState

end Quantum
