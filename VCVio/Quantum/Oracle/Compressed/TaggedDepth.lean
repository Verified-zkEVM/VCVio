/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.BatchPrice
public import VCVio.Quantum.Oracle.ReflectionDepth

/-!
# A finite family of parallel tagged search queries

One hidden value chooses an address and a lane. A batch flips exactly that
lane at the chosen address. The response register starts in the tensor product
of minus states. Its sign records a hit, so address diffusion after each batch
rotates in a two-dimensional invariant plane. The final test rejects the
uniform address state independently of the hidden value.
-/

public section
namespace Quantum.AllowedTable.Parallel.TaggedDepth

open Matrix Real Filter
open scoped ComplexOrder Topology
noncomputable section

/-- There are always at least two addresses. -/
abbrev Addr (n : ℕ) := Fin (n + 2)

/-- A batch has one bit response per lane. -/
abbrev Bits (k : ℕ) := Fin k → ZMod 2

/-- The public registers and the unique empty table. -/
abbrev Idx (n k : ℕ) := (Addr n × Bits k) × (Empty → Unit)

variable {n k : ℕ}

/-- A uniformly chosen address and lane specify the only marked point. -/
@[expose] def read (g : Addr n × Fin k) (_ : Empty → Unit) (x : Addr n) : Bits k :=
  fun i => if g = (x, i) then 1 else 0

/-- Rate per direct evaluation, for a single tag. -/
@[expose] def rate (n k : ℕ) : ℝ := 4 * (1 / ((n + 2 : ℝ) * k))

/-- The hidden search with one public tag admits per-lane price `rate n k`. -/
theorem batchPrice_read (n k : ℕ) [NeZero k] :
    BatchPrice (fun _ : Empty => (∅ : Finset Unit)) (fun _ : Unit => k)
      (fun (_ : Unit) _ _ _ _ => (0 : ZMod 2))
      (fun _ _ (g : Unit → Addr n × Fin k) => read (g ())) (rate n k) := by
  rw [rate, ← add_zero (4 * _), ← mul_zero (8 : ℝ)]
  refine batchPrice_of_tags _ _ _ (fun _ _ _ _ => .inr ())
    _ id (fun _ _ _ _ => ()) (fun _ _ _ z x i => decide (z = (x, i)))
    (fun c => nomatch c) (fun _ _ _ _ _ _ => rfl) Function.injective_id ?_
    (by positivity) ?_ (by intros; simp [laneLoss])
  · intro _ _ g x i hg f
    have h : g () ≠ (x, i) := by simpa using hg () rfl
    simp [read, h]
  · intro _ _ x i _ _
    have e : (Finset.univ.filter fun z : Addr n × Fin k => z = (x, i)) = {(x, i)} := by
      ext; simp
    simp [e, Addr]

/-- Fraction of addresses marked, regardless of the lane in which the hit occurs. -/
@[expose] def q (n : ℕ) := (1 : ℝ) / (n + 2 : ℝ)

/-- Angle of the uniform address relative to the unmarked subspace. -/
@[expose] def angle (n : ℕ) := arcsin (√(q n))

theorem q_mem (n : ℕ) : 0 < q n ∧ q n < 1 := by
  unfold q
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

theorem sin_sq (n : ℕ) : sin (angle n) ^ 2 = q n := by
  have h := q_mem n
  rw [angle, sin_arcsin (by linarith [sqrt_nonneg (q n)])
    (by rw [sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩), sq_sqrt h.1.le]

theorem cos_sq (n : ℕ) : cos (angle n) ^ 2 = 1 - q n := by
  linarith only [sin_sq_add_cos_sq (angle n), sin_sq n]

/-- Address amplitudes scaled so that their mean square is one. -/
@[expose] def wave (a x : Addr n) (φ : ℝ) : ℝ :=
  if x = a then sin (angle n + φ) / sin (angle n)
  else cos (angle n + φ) / cos (angle n)

/-- Normalized sum over the address register. -/
@[expose] def avg (f : Addr n → ℝ) : ℝ := q n * ∑ x, f x

theorem avg_two (a : Addr n) (b c : ℝ) :
    avg (fun x => if x = a then b else c) = q n * b + (1 - q n) * c := by
  have eq (x : Addr n) :
      (if x = a then b else c) = (if x = a then b - c else 0) + c := by split <;> simp
  unfold avg
  simp_rw [eq, Finset.sum_add_distrib]
  simp [q, Addr]
  field_simp
  ring

theorem nonzero (n : ℕ) : sin (angle n) ≠ 0 ∧ cos (angle n) ≠ 0 := by
  have h := q_mem n
  constructor <;> intro e
  · have := sin_sq n
    rw [e] at this
    nlinarith
  · have := cos_sq n
    rw [e] at this
    nlinarith

theorem avg_wave (a : Addr n) (φ : ℝ) : avg (fun x => wave a x φ) = cos φ := by
  unfold wave
  rw [avg_two, ← cos_sq, ← sin_sq]
  obtain ⟨hs,hc⟩ := nonzero n
  field_simp
  linear_combination cos_sub (angle n + φ) (angle n) * (-1) + congrArg cos
    (show angle n + φ - angle n = φ by ring)

theorem avg_sq (a : Addr n) (φ : ℝ) : avg (fun x => wave a x φ ^ 2) = 1 := by
  simp only [wave, ite_pow]
  rw [avg_two, ← cos_sq, ← sin_sq]
  obtain ⟨hs,hc⟩ := nonzero n
  field_simp
  exact sin_sq_add_cos_sq _

end
end Quantum.AllowedTable.Parallel.TaggedDepth
