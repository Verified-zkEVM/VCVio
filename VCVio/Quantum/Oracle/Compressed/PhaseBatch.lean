/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.CellRead
public import VCVio.Quantum.Oracle.Compressed.Readout

/-!
# Marked cells in one coherent phase batch

Characters at repeated addresses add before the database changes. For a fixed
tuple of controls, the compressed oracle acts independently on the remaining
active cells. On an input avoiding all marked answers, the marked masses of
these cells can therefore be summed after a single application of the
one-cell inequality per address.
-/

public section

open Matrix
open scoped BigOperators Kronecker

namespace Quantum.PhaseBatch
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y]

/-- Compression turns character addition into multiplication of cell operators. -/
theorem phaseCell_mul_phaseCell (χ η : AddChar Y ℂ) :
    phaseCell Y χ * phaseCell Y η = phaseCell Y (χ + η) := by
  have diag :
      diagonal (fun a : Option Y => χ (a.getD 0)) *
        diagonal (fun a : Option Y => η (a.getD 0)) =
      diagonal (fun a : Option Y => (χ + η) (a.getD 0)) := by
    rw [diagonal_mul_diagonal]
    rfl
  unfold phaseCell
  let S := cellCompress Y
  let D (ξ : AddChar Y ℂ) := diagonal (fun a : Option Y => ξ (a.getD 0))
  change (S * D χ * S) * (S * D η * S) = S * D (χ + η) * S
  calc
    _ = S * (D χ * ((S * S) * D η)) * S := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [show S * S = 1 from cellCompress_mul_self Y, Matrix.one_mul, diag]

/-- The sum of response characters attached to one address in a tuple of query controls. -/
@[expose] def batchCharacter (slots : List (X × AddChar Y ℂ)) (x : X) : AddChar Y ℂ :=
  (slots.map fun s => if s.1 = x then s.2 else 0).sum

/-- The database block of one phase query, at a fixed address and response character. -/
@[expose] def phaseSlot (s : X × AddChar Y ℂ) : Matrix (Database X Y) (Database X Y) ℂ :=
  piKron fun x => phaseCell Y (if s.1 = x then s.2 else 0)

/-- A phase slot acts on the corresponding block of the compressed phase oracle. -/
theorem phaseSlot_apply (s : X × AddChar Y ℂ) (db' db : Database X Y) :
    phaseSlot s db' db = phaseOracle X Y (s, db') (s, db) := by
  classical
  rw [phaseSlot, piKron_apply, phaseOracle_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1)]
  simp only [true_and]
  have other : (∏ x ∈ Finset.univ.erase s.1, phaseCell Y
      (if s.1 = x then s.2 else 0) (db' x) (db x)) =
      if ∀ x ≠ s.1, db' x = db x then 1 else 0 := by
    calc
      _ = ∏ x ∈ Finset.univ.erase s.1, if db' x = db x then (1 : ℂ) else 0 := by
        apply Finset.prod_congr rfl
        intro x hx
        simp [Ne.symm (Finset.ne_of_mem_erase hx), Matrix.one_apply]
      _ = _ := by simp only [Finset.prod_boole, Finset.mem_erase, Finset.mem_univ, and_true]
  rw [other]
  split_ifs <;> simp

/-- The ordered product of database blocks is one tensor product of grouped characters.
Repeated addresses cancel when their character sum is zero. -/
theorem prod_phaseSlot (slots : List (X × AddChar Y ℂ)) :
    (slots.map phaseSlot).prod = piKron (fun x => phaseCell Y (batchCharacter slots x)) := by
  induction slots with
  | nil => simp [batchCharacter]
  | cons s slots ih =>
      simp only [List.map_cons, List.prod_cons, ih, phaseSlot, piKron_mul,
        phaseCell_mul_phaseCell, batchCharacter, List.sum_cons]

/-- The compressed database action of grouped response characters. -/
@[expose] def action (χ : X → AddChar Y ℂ) : Matrix (Database X Y) (Database X Y) ℂ :=
  piKron fun x => phaseCell Y (χ x)

theorem isometry (χ : X → AddChar Y ℂ) : (action χ)ᴴ * action χ = 1 := by
  rw [action, conjTranspose_piKron, piKron_mul]
  simp only [conjTranspose_phaseCell_mul_self, piKron_one]

private theorem split (χ : X → AddChar Y ℂ) (x : X) :
    action χ = piKron (Pi.mulSingle x (phaseCell Y (χ x))) * action (Function.update χ x 0) := by
  rw [action, action, piKron_mul]
  congr 1
  ext1 i
  by_cases h : i = x <;> simp [h, Pi.mulSingle_eq_of_ne]

private theorem fixed (χ : X → AddChar Y ℂ) (x : X) (h : χ x = 0)
    (ψ : Database X Y → ℂ) {D : Database X Y} (zero : ∀ E : Database X Y, E x = D x → ψ E = 0) :
    (action χ *ᵥ ψ) D = 0 := by
  apply Finset.sum_eq_zero
  intro E _
  by_cases he : E x = D x
  · exact mul_eq_zero_of_right _ (zero E he)
  · apply mul_eq_zero_of_left
    change action χ D E = 0
    rw [action, piKron_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ x)
      (by rw [h, phaseCell_zero, one_apply_ne (Ne.symm he)])

omit [AddCommGroup Y] in
private theorem fibre (x : X) (K : Matrix (Option Y) (Option Y) ℂ)
    (ψ : Database X Y → ℂ) (c : Option Y) (r : {j // j ≠ x} → Option Y) :
    (piKron (Pi.mulSingle x K) *ᵥ ψ) (splitCell x c r) =
      (K *ᵥ fun u => ψ (splitCell x u r)) c := by
  simpa [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply] using
    one_kronecker_piKron_mulSingle_mulVec_splitCell x K
      (fun j : Unit × Database X Y => ψ j.2) () c r

/-- Total squared amplitude. -/
@[expose] def mass (ψ : Database X Y → ℂ) : ℝ := ∑ D, ‖ψ D‖ ^ 2

theorem mass_action (χ : X → AddChar Y ℂ) (ψ : Database X Y → ℂ) :
    mass (action χ *ᵥ ψ) = mass ψ :=
  sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self (isometry χ) ψ

/-- A filled cell contributes the weight of its answer. -/
@[expose] def weight (w : Y → ℝ) (c : Option Y) := c.elim 0 w

theorem cell_le (χ : X → AddChar Y ℂ) (x : X) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y)
    (ψ : Database X Y → ℂ) (clean : ∀ D, weight w (D x) ≠ 0 → ψ D = 0) :
    ∑ D, weight w (D x) * ‖(action χ *ᵥ ψ) D‖ ^ 2 ≤
      6 * (𝔼 y, w y) * mass ψ := by
  let v := action (Function.update χ x 0) *ᵥ ψ
  have hv (D : Database X Y) (h : weight w (D x) ≠ 0) : v D = 0 :=
    fixed _ x (Function.update_self ..) ψ fun E he => clean E (he.symm ▸ h)
  have eq (c : Option Y) (r : {j // j ≠ x} → Option Y) : splitCell x c r x = c := by
    simp [splitCell, Equiv.funSplitAt_symm_apply]
  rw [split χ x, ← mulVec_mulVec, ← mass_action (Function.update χ x 0) ψ]
  let e := (Equiv.funSplitAt x (Option Y)).symm
  unfold mass
  rw [← e.sum_comp, ← e.sum_comp (fun D => ‖v D‖ ^ 2), Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  let u := fun c => v (splitCell x c r)
  have a := phaseCell_weighted_le (χ x) w hw u
  have z : ∑ y, w y * ‖u (some y)‖ ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    by_cases h : w y = 0
    · simp [h]
    · have hy := hv (splitCell x (some y) r) (by rw [eq]; exact h)
      simp [u, hy]
  rw [z, Real.sqrt_zero, zero_add] at a
  change (∑ c, weight w (splitCell x c r x) *
    ‖(piKron (Pi.mulSingle x (phaseCell Y (χ x))) *ᵥ v) (splitCell x c r)‖ ^ 2) ≤ _
  simp only [eq, fibre, Fintype.sum_option, weight, Option.elim, zero_mul, zero_add]
  have b := (Real.sqrt_le_sqrt_iff (mul_nonneg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Finset.expect_nonneg fun y _ => hw y))
    (by positivity : 0 ≤ ∑ c, ‖u c‖ ^ 2))).mp a
  simpa only [Fintype.sum_option] using b

open Classical in
/-- Indicator of the existence of a marked answer at an eligible address. -/
@[expose] def hit (s : Finset X) (p : Y → Prop) (D : Database X Y) : ℝ :=
  if ∃ x ∈ s, ∃ y, D x = some y ∧ p y then 1 else 0

/-- The active addresses exclude repetitions and cancellations. -/
@[expose] def active (s : Finset X) (χ : X → AddChar Y ℂ) := s.filter fun x => χ x ≠ 0

open Classical in
private theorem clean_le (χ : X → AddChar Y ℂ) (s : Finset X) (p : Y → Prop)
    (ψ : Database X Y → ℂ) (clean : ∀ D, hit s p D ≠ 0 → ψ D = 0) :
    ∑ D, hit s p D * ‖(action χ *ᵥ ψ) D‖ ^ 2 ≤
      (active s χ).card * (6 * (𝔼 y, if p y then (1 : ℝ) else 0) * mass ψ) := by
  let w := fun y => if p y then (1 : ℝ) else 0
  have hw (y) : 0 ≤ w y := by unfold w; split <;> norm_num
  have hn (c : Option Y) : 0 ≤ weight w c := by
    cases c with
    | none => exact le_rfl
    | some y => exact hw y
  let v := action χ *ᵥ ψ
  have localBound (D : Database X Y) :
      hit s p D * ‖v D‖ ^ 2 ≤ ∑ x ∈ active s χ, weight w (D x) * ‖v D‖ ^ 2 := by
    have h0 := fun (x : X) (_ : x ∈ active s χ) => mul_nonneg (hn (D x)) (sq_nonneg ‖v D‖)
    unfold hit
    split
    · rename_i h
      obtain ⟨x,hx,y,hy,hp⟩ := h
      by_cases he : χ x = 0
      · have z : v D = 0 := fixed χ x he ψ fun E hE =>
          clean E (by simp [hit, show ∃ j ∈ s, ∃ b, E j = some b ∧ p b from
            ⟨x,hx,y,hE.trans hy,hp⟩])
        simp [z]
      · refine le_trans ?_ (Finset.single_le_sum h0
          (show x ∈ active s χ from Finset.mem_filter.mpr ⟨hx,he⟩))
        simp [hy, weight, w, hp]
    · rw [zero_mul]; exact Finset.sum_nonneg h0
  refine (Finset.sum_le_sum (s := Finset.univ) fun D _ => localBound D).trans ?_
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro x hx
  refine cell_le χ x w hw ψ ?_
  intro D h
  apply clean
  cases he : D x with
  | none => simp [weight, he] at h
  | some y =>
    have hy : p y := by by_contra hn; simp [weight, he, w, hn] at h
    simp [hit, show ∃ j ∈ s, ∃ b, D j = some b ∧ p b from
      ⟨x,(Finset.mem_filter.mp hx).1,y,he,hy⟩]

open Classical in
/-- A batch charges the marked fraction once per active eligible address.
The bound holds for any incoming database vector, including one correlated
with the controls. -/
theorem hit_le (χ : X → AddChar Y ℂ) (s : Finset X) (p : Y → Prop)
    (ψ : Database X Y → ℂ) :
    √(∑ D, hit s p D * ‖(action χ *ᵥ ψ) D‖ ^ 2) ≤
      √(∑ D, hit s p D * ‖ψ D‖ ^ 2) +
        √((active s χ).card * (6 * (𝔼 y, if p y then (1 : ℝ) else 0) * mass ψ)) := by
  let proj (v : Database X Y → ℂ) : EuclideanSpace ℂ (Database X Y) :=
    WithLp.toLp 2 fun D => if hit s p D = 0 then 0 else v D
  let b := (proj ψ).ofLp
  let u := ψ - b
  let U := action χ
  have norm (v : Database X Y → ℂ) : ‖proj v‖ = √(∑ D, hit s p D * ‖v D‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro D _
    simp only [proj, hit]
    split <;> simp
  have left : ‖proj (U *ᵥ b)‖ ≤ ‖proj ψ‖ := by
    rw [norm]
    have eq : ‖proj ψ‖ = √(mass b) := EuclideanSpace.norm_eq _
    rw [eq, ← mass_action χ b]
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum fun D _ => by
      unfold hit
      split <;> simp [U]
  have clean (D) (h : hit s p D ≠ 0) : u D = 0 := by simp [u,b,proj,h]
  have sub : mass u ≤ mass ψ := by
    apply Finset.sum_le_sum
    intro D _
    by_cases h : hit s p D = 0
    · simp [u,b,proj,h]
    · simp [clean D h]
  have right := (clean_le χ s p u clean).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left sub (mul_nonneg (by norm_num)
      (Finset.expect_nonneg fun y _ => by split <;> norm_num))) (Nat.cast_nonneg _))
  have add : proj (U *ᵥ ψ) = proj (U *ᵥ b) + proj (U *ᵥ u) := by
    have hv : U *ᵥ ψ = U *ᵥ b + U *ᵥ u := by rw [← mulVec_add]; simp [u]
    rw [hv]
    ext D
    by_cases h : hit s p D = 0 <;> simp [proj,h]
  rw [← norm, ← norm, add]
  exact (norm_add_le _ _).trans (add_le_add left ((norm _).le.trans (Real.sqrt_le_sqrt right)))

end
end Quantum.PhaseBatch
