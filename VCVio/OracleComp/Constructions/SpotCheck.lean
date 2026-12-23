/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Derivative.Count
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Spot checks of a frozen object

A history determines a set of passing positions before any challenges are sampled.
Its directions are those positions. Marking a set of directions counts successful samples
without replacement. For independent queries, each such set can occur in several orders
with repetitions, counted by surjections onto it.
-/

public section

open OracleComp Finset Polynomial
open scoped ENNReal

namespace SpotCheck

variable {I H : Type} [Fintype I] [DecidableEq I]

/-- Check every selected position, including the empty sample. -/
@[expose] def verify (good selected : Finset I) : Bool := decide (selected ⊆ good)

/-- The uniform sampler witnesses feasibility of the requested sample size. -/
theorem distinct_pass (good : Finset I) (k : ℕ)
    [SampleableType {s : Finset I // s.card = k}] :
    Pr{let s ← $ᵗ {s : Finset I // s.card = k}}[verify good s.val = true] =
      (good.card.choose k : ℝ≥0∞) / (Fintype.card I).choose k := by
  rw [SampleableType.prEvent_uniformSample, Fintype.card_finset_len,
    ← card_powersetCard k good]
  congr 2
  apply card_bij (fun s _ => s.val)
  · intro s hs
    exact mem_powersetCard.mpr ⟨by simpa [verify] using hs, s.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro s hs
    obtain ⟨h, hk⟩ := mem_powersetCard.mp hs
    exact ⟨⟨s, hk⟩, by simp [verify, h], rfl⟩

/-- A direction records the actual position that passed. -/
abbrev positions (good : H → Finset I) : PFunctor :=
  ⟨H, fun h => ↥(good h)⟩

/-- Each history contributes its mass at the number of passing positions. -/
noncomputable def profile [Fintype H] (hist : ProbComp H) (good : H → Finset I) :
    ℝ≥0∞[X] :=
  (positions good).countWith (fun h => Pr{let x ← hist}[x = h])

omit [Fintype I] [DecidableEq I] in
/-- The expected number of successful unordered samples, before normalization. -/
theorem marks [Fintype H] (hist : ProbComp H) (good : H → Finset I) (k : ℕ) :
    (hasseDeriv k (profile hist good)).eval 1 =
      ∑ h, ((good h).card.choose k : ℝ≥0∞) * Pr{let x ← hist}[x = h] := by
  unfold profile
  rw [PFunctor.hasseDeriv_countWith_eval_one]
  apply sum_congr rfl
  intro h _
  change ((Nat.card ↥(good h)).choose k : ℝ≥0∞) * _ = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Sample a history first, then check a uniform set independent of that history. -/
theorem distinct_pass_eq_hasse [Fintype H] (hist : ProbComp H) (good : H → Finset I) (k : ℕ)
    [SampleableType {s : Finset I // s.card = k}] :
    Pr{let b ← hist >>= fun h =>
      (fun s => verify (good h) s.val) <$> ($ᵗ {s : Finset I // s.card = k})}[b = true]
      = (hasseDeriv k (profile hist good)).eval 1 / (Fintype.card I).choose k := by
  rw [prEvent_bind_eq_sum_fintype, marks, ENNReal.sum_div]
  apply sum_congr rfl
  intro h _
  rw [prEvent_map, distinct_pass, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc,
    mul_comm (Pr{let x ← hist}[x = h])]

/-- Ways to visit exactly a prescribed set of k points in t ordered queries. -/
@[expose] def ontoCount (t k : ℕ) : ℕ :=
  (univ.filter fun f : Fin t → Fin k => ∀ y, ∃ x, f x = y).card

/-- Count successful query vectors by their exact set of distinct positions. -/
theorem card_pass_image (good : Finset I) (t k : ℕ) :
    #{f : Fin t → I | univ.image f ∈ good.powersetCard k} =
      good.card.choose k * ontoCount t k := by
  have hmap : Set.MapsTo (fun f : Fin t → I => univ.image f)
      ↑(univ.filter fun f : Fin t → I => univ.image f ∈ good.powersetCard k)
      ↑(good.powersetCard k) := fun _ hf => (mem_filter.mp hf).2
  rw [card_eq_sum_card_fiberwise hmap, ← card_powersetCard k good, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro s hs
  let e := Fintype.equivFinOfCardEq (α := ↥s) ((Fintype.card_coe s).trans
    (mem_powersetCard.mp hs).2)
  symm
  unfold ontoCount
  apply card_bij (fun (f : Fin t → Fin k) _ i => (e.symm (f i)).val)
  · intro f hf
    have he : univ.image (fun i => (e.symm (f i)).val) = s := by
      ext x
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e.symm _).property
      · intro hx
        obtain ⟨i, hi⟩ := (mem_filter.mp hf).2 (e ⟨x, hx⟩)
        exact ⟨i, by simp [hi]⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he.symm ▸ hs⟩, he⟩
  · intro f _ g _ h
    exact funext fun i => e.symm.injective (Subtype.ext (congrFun h i))
  · intro f hf
    have him : univ.image f = s := (mem_filter.mp hf).2
    have hmem (i) : f i ∈ s := him ▸ mem_image_of_mem f (mem_univ i)
    refine ⟨fun i => e ⟨f i, hmem i⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · intro y
      have hy : (e.symm y).val ∈ univ.image f := by rw [him]; exact (e.symm y).property
      obtain ⟨i, _, hi⟩ := mem_image.mp hy
      exact ⟨i, e.eq_symm_apply.mp (Subtype.ext hi)⟩
    · funext i
      simp

/-- Joint mass of acceptance and exactly k distinct queries when repetitions are allowed. -/
theorem iid_pass_image [Fintype H] (hist : ProbComp H) (good : H → Finset I) (t k : ℕ)
    [SampleableType (Fin t → I)] :
    Pr{let z ← hist >>= fun h => (fun f => (h, f)) <$> ($ᵗ (Fin t → I))}[
      verify (good z.1) (univ.image z.2) = true ∧ (univ.image z.2).card = k] =
      (hasseDeriv k (profile hist good)).eval 1 * ontoCount t k / Fintype.card I ^ t := by
  refine (prEvent_congr _ _ (fun z => univ.image z.2 ∈ (good z.1).powersetCard k)
    (fun _ => by simp [verify, mem_powersetCard])).trans ?_
  rw [prEvent_bind_eq_sum_fintype, marks, sum_mul, ENNReal.sum_div]
  apply sum_congr rfl
  intro h _
  rw [prEvent_map, SampleableType.prEvent_uniformSample]
  dsimp only
  rw [card_pass_image, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc]
  rw [mul_comm (Pr{let x ← hist}[x = h])]

end SpotCheck
