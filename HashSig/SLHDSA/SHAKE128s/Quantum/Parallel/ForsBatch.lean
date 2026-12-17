/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsMixture
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionQuery
public import VCVio.Quantum.Oracle.Compressed.PhaseBatch
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Union

/-!
# Growth of the FORS live score in one phase batch

The marked-cell bound holds for each possible future disclosure tape.
The score is a convex mixture of one tape and the disjunction of two
independent tapes. The rate is the ledger mean multiplied by 6 (1 + κ)
per active eligible address.
-/

public section

namespace SLHDSA.SHAKE128s.AdaptiveFors.Batch
open Quantum Quantum.PhaseBatch Matrix ForsCoverage
open scoped BigOperators
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  (parse : Y → View) (s : Finset X) (χ : X → AddChar Y ℂ) (ψ : Database X Y → ℂ)

private def energy (parse : Y → View) (s : Finset X) (f : Finset View → ℝ)
    (v : Database X Y → ℂ) : ℝ :=
  ∑ D, f (eligibleViews parse s D) * ‖v D‖ ^ 2

private def Bound (f : Finset View → ℝ) (r : ℝ) : Prop :=
  √(energy parse s f (action χ *ᵥ ψ)) ≤ √(energy parse s f ψ) +
    √((active s χ).card * (6 * r * mass ψ))

private theorem combine {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : I → Finset View → ℝ) (r : I → ℝ)
    (nn : ∀ i, 0 ≤ r i ∧ ∀ S, 0 ≤ f i S)
    (h : ∀ i, Bound parse s χ ψ (f i) (r i)) :
    Bound parse s χ ψ (fun S => ∑ i, w i * f i S) (∑ i, w i * r i) := by
  let c := ((active s χ).card : ℝ) * 6 * mass ψ
  have hc : 0 ≤ c := by unfold c mass; positivity
  have he (i) (v : Database X Y → ℂ) : 0 ≤ w i * energy parse s (f i) v :=
    mul_nonneg (hw i) (Finset.sum_nonneg fun D _ => mul_nonneg ((nn i).2 _) (sq_nonneg _))
  have eq (v) : energy parse s (fun S => ∑ i, w i * f i S) v =
      ∑ i, w i * energy parse s (f i) v := by
    simp only [energy, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have e (a : ℝ) : (active s χ).card * (6 * a * mass ψ) = a * c := by unfold c; ring
  unfold Bound at *
  rw [eq, eq, e, Finset.sum_mul]
  apply sqrt_sum_le _ _ _ (fun i => he i _) (fun i => he i _)
    (fun i => mul_nonneg (mul_nonneg (hw i) (nn i).1) hc)
  intro i
  have hi := h i
  rw [e] at hi
  rw [mul_assoc, Real.sqrt_mul (hw i), Real.sqrt_mul (hw i), Real.sqrt_mul (hw i), ← mul_add]
  exact mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] in
private theorem test_eq (p : View → Prop) (D : Database X Y) :
    test p (eligibleViews parse s D) = hit s (fun y => p (parse y)) D := by
  classical
  have he : (∃ v ∈ eligibleViews parse s D, p v) ↔
      ∃ x ∈ s, ∃ y, D x = some y ∧ p (parse y) := by
    simp only [eligibleViews, Finset.mem_biUnion, Finset.mem_image, Option.mem_toFinset]
    constructor
    · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,hp⟩
      exact ⟨x,hx,y,hy,hp⟩
    · rintro ⟨x,hx,y,hy,hp⟩
      exact ⟨parse y,⟨x,hx,y,hy,rfl⟩,hp⟩
  unfold test hit
  split_ifs <;> grind

private theorem of_mixture {f : Finset View → ℝ} {r : ℝ} (h : Mixture parse f r) :
    Bound parse s χ ψ f r := by
  induction h with
  | sure hr =>
    have eq : mass (action χ *ᵥ ψ) = mass ψ := mass_action _ _
    simp only [Bound, energy, one_mul]
    unfold mass at eq
    rw [eq]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  | leaf p h =>
    simp only [Bound, energy, test_eq]
    refine (hit_le χ s (fun y => p (parse y)) ψ).trans ?_
    have hm : 0 ≤ mass ψ := by unfold mass; positivity
    gcongr
  | @avg f r h ih =>
    have b := combine parse s χ ψ (fun _ : Y => (Fintype.card Y : ℝ)⁻¹)
      (fun _ => by positivity) f r (fun y => (h y).nonneg) ih
    simpa only [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, div_eq_inv_mul] using b

/-- Fixed phase controls, arbitrary incoming database state and arbitrary
remaining disclosure horizon. Only nonzero grouped characters are charged. -/
theorem score_le {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1) (τ : ℝ) (n : ℕ) (d : Disclosures) :
    let score := kappaDatabaseScore κ parse τ n d s
    √(∑ D, score D * ‖(action χ *ᵥ ψ) D‖ ^ 2) ≤
      √(∑ D, score D * ‖ψ D‖ ^ 2) +
      √((active s χ).card * (6 * (1 + κ) * meanCandidatePotential parse n d * mass ψ)) := by
  intro score
  let p := fun S => unionProbability parse τ S n d
  let m := meanCandidatePotential parse n d
  let f := fun i : Bool => if i then (fun S => p S + p S - p S * p S) else p
  let r := fun i : Bool => if i then m + m else m
  let w := fun i : Bool => if i then κ else 1 - κ
  have h := union_mixture parse τ n d
  have hf (i) : Mixture parse (f i) (r i) := by
    cases i
    · exact h
    · exact h.either h
  have hw (i) : 0 ≤ w i := by
    cases i with
    | false => exact sub_nonneg.mpr hκ.2
    | true => exact hκ.1
  have b := combine parse s χ ψ w hw f r (fun i => (hf i).nonneg)
    (fun i => of_mixture parse s χ ψ (hf i))
  have ef : (fun S => ∑ i, w i * f i S) = fun S => kappaScore κ (p S) := by
    funext S
    simp [w, f, kappaScore]; ring
  have er : 6 * (∑ i, w i * r i) = 6 * (1 + κ) * m := by
    simp [w, r]; ring
  rw [ef, Bound, er] at b
  exact b

end
end SLHDSA.SHAKE128s.AdaptiveFors.Batch
