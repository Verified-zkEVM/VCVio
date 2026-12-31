/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.Schemes.Proximity.Distribution
public import VCVio.Schemes.Proximity.Extraction
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.TraceExtraction
import VCVio.CryptoFoundations.GroupModel.LinearFunctional.WeightedTraceExtraction

/-! # Proximity's finite signing functional

The proof cover consists of base indices, even for an infinite slot type. The signing
functional retains chronological coefficient positions. Its scalar interpretations are the
good reduction's linear coefficient and the bad reduction's two mask coefficients.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional

namespace Proximity.AGM

/-- The chronological output and public reply labels of a Proximity execution. -/
abbrev Trace (F Slot G₁ G₂ : Type) (dimension : ℕ) :=
  Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂) ×
    List (Index Slot dimension ⊕ Proximity.Message F Slot dimension)

/-- The weights of a message on a finite proof cover of base indices. -/
@[expose] def weights {F Slot : Type} [Semiring F] [DecidableEq Slot] {dimension : ℕ}
    (S : Finset (Index Slot dimension)) (m : Proximity.Message F Slot dimension) : S → F :=
  weightedValue (fun i => labelWeight S i) (terms m)

/-- The signing functional, with zero at the initial generator and all hash positions. -/
@[expose] def functional {F Slot G₁ G₂ : Type} [Semiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension)) (z : Trace F Slot G₁ G₂ dimension) :
    S → F := evaluate (coefficients z.1)
      ([0] ++ z.2.map (Sum.elim (fun _ => 0) (weights S)))

/-- The difference of target weights and the represented signing weights. -/
@[expose] def gap {F Slot G₁ G₂ : Type} [Ring F] [DecidableEq Slot] {dimension : ℕ}
    (S : Finset (Index Slot dimension)) (z : Trace F Slot G₁ G₂ dimension) : S → F :=
  weights S z.1.value.data - functional S z

/-- The message weights interpret to the weighted scalar hash, using zero outside the cover. -/
theorem linearCombination_weights {F Slot : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension)) (ρ : S → F)
    (m : Proximity.Message F Slot dimension) :
    Fintype.linearCombination F ρ (weights S m) =
      weightedValue (extendTable S 0 ρ) (terms m) := by
  rw [weights, ← weightedValue_map]
  congr 1
  funext i
  simpa only [Fintype.linearCombination_apply, smul_eq_mul] using sum_labelWeight_mul S i ρ

/-- A linear map acts on an evaluation over an initial entry and chronological replies through
its value at each of them. -/
private theorem map_evaluate_elim {F I M V W : Type} [Semiring F] [AddCommMonoid V] [Module F V]
    [AddCommMonoid W] [Module F W] (f : V →ₗ[F] W) (coeff : List F) (v : V) (g : I → V)
    (h : M → V) (tr : List (I ⊕ M)) :
    f (evaluate coeff ([v] ++ tr.map (Sum.elim g h))) =
      evaluate coeff ([f v] ++ tr.map (Sum.elim (fun i => f (g i)) (fun m => f (h m)))) := by
  rw [← evaluate_map, List.map_append, List.map_map, Sum.comp_elim]
  rfl

/-- Applying a linear map to the signing functional preserves every chronological position. -/
theorem functional_map {F Slot G₁ G₂ V : Type} [Semiring F] [DecidableEq Slot]
    [AddCommMonoid V] [Module F V] {dimension : ℕ}
    (S : Finset (Index Slot dimension)) (z : Trace F Slot G₁ G₂ dimension)
    (f : (S → F) →ₗ[F] V) :
    f (functional S z) = evaluate (coefficients z.1)
      ([0] ++ z.2.map (Sum.elim (fun _ => 0) (fun m => f (weights S m)))) := by
  simpa only [functional, map_zero] using
    map_evaluate_elim f (coefficients z.1) 0 (fun _ => 0) (weights S) z.2

/-- The good reduction's linear coefficient is the scalar interpretation of signing weights. -/
theorem functional_good {F Slot G₁ G₂ : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension)) (ρ : S → F)
    (z : Trace F Slot G₁ G₂ dimension) :
    (goodRepresentation (extendTable S 0 ρ) z.1 z.2).lin =
      Fintype.linearCombination F ρ (functional S z) := by
  simp only [functional_map, linearCombination_weights]
  exact map_evaluate_elim (LinearMap.snd F F F) _ _ _ _ _

/-- The good verification gap is the finite linear functional of the scalar table. -/
theorem gap_eq {F Slot G₁ G₂ : Type} [CommRing F] [DecidableEq Slot] {dimension : ℕ}
    (S : Finset (Index Slot dimension)) (ρ : S → F) (z : Trace F Slot G₁ G₂ dimension) :
    weightedValue (extendTable S 0 ρ) (terms z.1.value.data) -
        (goodRepresentation (extendTable S 0 ρ) z.1 z.2).lin =
      ∑ i, gap S z i * ρ i := by
  rw [functional_good, ← linearCombination_weights, ← map_sub, Fintype.linearCombination_apply]
  rfl

/-- Each covered base has exactly the direct scheme's coordinate weight. -/
theorem weights_apply {F Slot : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension))
    (m : Proximity.Message F Slot dimension) (i : S) :
    weights S m i = coordinateWeight i.val m := by
  rcases hi : i.val.1 with _ | k <;>
    simp [weights, weightedValue, terms, labelWeight, List.map_ofFn, List.sum_ofFn,
      coordinateWeight, hi, Prod.ext_iff, eq_comm]
  by_cases hs : m.2 = i.val.2 <;> simp [hs]

/-- Summing one coordinate's weights across the covered slots recovers that vector entry. -/
theorem weights_coordinate {F Slot : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension))
    (m : Proximity.Message F Slot dimension) (h : ∀ p ∈ terms m, p.1 ∈ S)
    (k : Fin dimension) :
    Fintype.linearCombination F (fun i : S => if i.val.1 = some k then 1 else 0) (weights S m) =
      m.1 k := by
  classical
  have hm : (some k, m.2) ∈ S := h ((some k, m.2), m.1 k) (by simp [terms])
  rw [Fintype.linearCombination_apply, Fintype.sum_eq_single ⟨(some k, m.2), hm⟩]
  · simp [weights_apply, coordinateWeight]
  · intro i hi
    by_cases hk : i.val.1 = some k
    · have hs : i.val.2 ≠ m.2 := fun hs => hi (Subtype.ext (Prod.ext hk hs))
      simp [weights_apply, coordinateWeight, hs]
    · simp [hk]

/-- Projection of covered base weights to their vector coordinates. -/
@[expose] def vectorMap {F Slot : Type} [CommSemiring F] {dimension : ℕ}
    (S : Finset (Index Slot dimension)) : (S → F) →ₗ[F] (Fin dimension → F) :=
  LinearMap.pi fun k => Fintype.linearCombination F (fun i : S => if i.val.1 = some k then 1 else 0)

/-- The covered weights of a message project to its actual vector. -/
theorem vectorMap_weights {F Slot : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension))
    (m : Proximity.Message F Slot dimension) (h : ∀ p ∈ terms m, p.1 ∈ S) :
    vectorMap S (weights S m) = m.1 :=
  funext (weights_coordinate S m h)

/-- The same projection sends the signing functional to the source's signing-vector sum. -/
theorem vectorMap_functional {F Slot G₁ G₂ : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension)) (z : Trace F Slot G₁ G₂ dimension)
    (h : ∀ q ∈ z.2, Sum.elim (fun i => i ∈ S) (fun m => ∀ p ∈ terms m, p.1 ∈ S) q) :
    vectorMap S (functional S z) = signingVector (coefficients z.1) z.2 := by
  rw [functional_map, signingVector]
  congr 2
  exact List.map_congr_left fun
    | .inl _, _ => rfl
    | .inr m, hq => vectorMap_weights S m (h _ hq)

/-- Each covered coordinate of the signing functional is the signing weight of that base. -/
theorem functional_apply {F Slot G₁ G₂ : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension)) (z : Trace F Slot G₁ G₂ dimension)
    (i : S) : functional S z i = signingWeight (coefficients z.1) z.2 i.val := by
  change (LinearMap.proj i : (S → F) →ₗ[F] F) (functional S z) = _
  rw [functional_map, signingWeight]
  simp [weights_apply]

/-- A base whose slot is neither the message's slot nor covered has weight zero in it. -/
private theorem coordinateWeight_eq_zero_of_not_mem {F Slot : Type} [Semiring F]
    [DecidableEq Slot] {dimension : ℕ} (S : Finset (Index Slot dimension))
    (m : Proximity.Message F Slot dimension) (hm : ∀ p ∈ terms m, p.1 ∈ S)
    (i : Index Slot dimension) (hi : i ∉ S) : coordinateWeight i m = 0 := by
  refine ite_eq_right fun hs => hi ?_
  rcases i with ⟨_ | k, s⟩ <;> obtain rfl : s = m.2 := hs
  · exact hm ((none, m.2), 1) (by simp [terms])
  · exact hm ((some k, m.2), m.1 k) (by simp [terms])

/-- A fresh forgery outside the affine-collision event has a nonzero gap at some covered base. -/
theorem gap_ne_zero_of_not_freshAffineCollision {F Slot G₁ G₂ : Type} [CommRing F]
    [DecidableEq Slot] {dimension : ℕ} (S : Finset (Index Slot dimension))
    (z : Trace F Slot G₁ G₂ dimension)
    (htarget : ∀ p ∈ terms z.1.value.data, p.1 ∈ S)
    (htrace : ∀ q ∈ z.2, Sum.elim (fun i => i ∈ S) (fun m => ∀ p ∈ terms m, p.1 ∈ S) q)
    (hnc : ¬ ∀ i, coordinateWeight i z.1.value.data = signingWeight (coefficients z.1) z.2 i) :
    ∃ i : S, gap S z i ≠ 0 := by
  push Not at hnc
  obtain ⟨i, hi⟩ := hnc
  have hmem : i ∈ S := by
    by_contra hS
    refine hi ?_
    rw [coordinateWeight_eq_zero_of_not_mem S _ htarget i hS, signingWeight, List.singleton_append,
      evaluate_eq_zero _ _ (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_map.2 ?_⟩)]
    exact fun
      | .inl _, _ => rfl
      | .inr m, hq => coordinateWeight_eq_zero_of_not_mem S m (htrace _ hq) i hS
  refine ⟨⟨i, hmem⟩, ?_⟩
  simpa only [gap, Pi.sub_apply, weights_apply, functional_apply] using sub_ne_zero.mpr hi

/-- An affine collision is a collision of vectors: summing a coordinate's base weights over the
slots recovers that coordinate. -/
theorem FreshAffineCollision.freshCollision {F Slot G₁ G₂ : Type} [CommSemiring F]
    [DecidableEq Slot] {dimension : ℕ}
    {out : Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂)}
    {tr : List (Index Slot dimension ⊕ Proximity.Message F Slot dimension)}
    (h : FreshAffineCollision out tr) : FreshCollision out tr := by
  classical
  refine ⟨h.1, ?_⟩
  let S : Finset (Index Slot dimension) := ((terms out.value.data).map Prod.fst ++
    tr.flatMap (Sum.elim (fun i => [i]) (fun m => (terms m).map Prod.fst))).toFinset
  have htarget : ∀ p ∈ terms out.value.data, p.1 ∈ S := fun p hp =>
    List.mem_toFinset.2 (List.mem_append_left _ (List.mem_map_of_mem hp))
  have hmem {i q} (hq : q ∈ tr)
      (hi : i ∈ Sum.elim (fun i => [i]) (fun m => (terms m).map Prod.fst) q) : i ∈ S :=
    List.mem_toFinset.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, hi⟩))
  have htrace : ∀ q ∈ tr, Sum.elim (fun i => i ∈ S) (fun m => ∀ p ∈ terms m, p.1 ∈ S) q := fun
    | .inl i, hq => hmem hq (List.mem_singleton_self i)
    | .inr _, hq => fun _ hp => hmem hq (List.mem_map_of_mem hp)
  have hw : weights S out.value.data = functional S (out, tr) :=
    funext fun i => by rw [weights_apply, functional_apply, h.2]
  rw [← vectorMap_weights S _ htarget, hw, vectorMap_functional S (out, tr) htrace]

/-- With at most one signed message on slot `s`, evaluation at any base of slot `s` sees at most
that message, scaled by one coefficient. -/
private theorem evaluate_slot {F Slot : Type} [Semiring F] [DecidableEq Slot] {dimension : ℕ}
    (s : Slot) : ∀ (ms : List (Proximity.Message F Slot dimension)) (cs : List F),
      (ms.filter fun m => m.2 = s).length ≤ 1 →
      (∀ i : Index Slot dimension, i.2 = s → evaluate cs (ms.map (coordinateWeight i)) = 0) ∨
      ∃ c, ∃ m₀ ∈ ms, m₀.2 = s ∧ ∀ i : Index Slot dimension, i.2 = s →
        evaluate cs (ms.map (coordinateWeight i)) = c * coordinateWeight i m₀
  | [], _, _ => Or.inl fun i _ => by simp [evaluate]
  | m :: ms, cs, h => by
    have hoff (m' : Proximity.Message F Slot dimension) (hm' : m'.2 ≠ s)
        (i : Index Slot dimension) (hi : i.2 = s) : coordinateWeight i m' = 0 := by
      simp [coordinateWeight, hi, hm'.symm]
    simp only [List.map_cons, evaluate_cons]
    by_cases hm : m.2 = s
    · have hrest : ∀ m' ∈ ms, m'.2 ≠ s := by
        simpa [List.filter_cons, hm, List.filter_eq_nil_iff] using h
      refine Or.inr ⟨cs.headD 0, m, List.mem_cons_self, hm, fun i hi => ?_⟩
      rw [evaluate_eq_zero cs.tail _ (List.forall_mem_map.2 fun m' hm' =>
        hoff m' (hrest m' hm') i hi), add_zero, smul_eq_mul]
    · rcases evaluate_slot s ms cs.tail (by simpa [List.filter_cons, hm] using h) with
        h0 | ⟨c, m₀, hm₀, hs, hc⟩
      · exact Or.inl fun i hi => by rw [h0 i hi, hoff m hm i hi, smul_zero, add_zero]
      · exact Or.inr ⟨c, m₀, List.mem_cons_of_mem _ hm₀, hs, fun i hi => by
          rw [hc i hi, hoff m hm i hi, smul_zero, zero_add]⟩

/-- When the forged slot was signed at most once, a fresh forgery is never an affine collision:
with no signature on the slot its constant base has represented weight zero, and with one
signature the coefficients would reproduce the signed message itself. -/
theorem not_freshAffineCollision_of_admissible {F Slot G₁ G₂ : Type} [CommSemiring F]
    [Nontrivial F] [DecidableEq Slot] {dimension : ℕ}
    (out : Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂))
    (tr : List (Index Slot dimension ⊕ Proximity.Message F Slot dimension))
    (hadm : Admissible out.value.data (weightedSignedMessages tr)) :
    ¬ FreshAffineCollision out tr := by
  rintro ⟨hfresh, hw⟩
  simp only [signingWeight, List.singleton_append, evaluate_cons, smul_zero, zero_add,
    evaluate_signingCoefficients] at hw
  rcases evaluate_slot out.value.data.2 (weightedSignedMessages tr)
      (signingCoefficients (coefficients out).tail tr) hadm with h0 | ⟨c, m₀, hm₀, hs, hc⟩
  · simpa [h0 (none, _) rfl, coordinateWeight] using hw (none, out.value.data.2)
  · have h1 : c = 1 := by
      simpa [hc (none, _) rfl, coordinateWeight, hs, eq_comm] using hw (none, out.value.data.2)
    have hv (k) : out.value.data.1 k = m₀.1 k := by
      simpa [hc (some k, _) rfl, coordinateWeight, hs, h1] using hw (some k, out.value.data.2)
    exact hfresh (by rwa [show out.value.data = m₀ from Prod.ext (funext hv) hs.symm])

/-- The affine signing representation consists of the two interpretations of the functional. -/
theorem functional_bad {F Slot G₁ G₂ : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension)) (a b : S → F)
    (z : Trace F Slot G₁ G₂ dimension) :
    evaluate (coefficients z.1) ([(0, 0)] ++ z.2.map
      (Sum.elim (fun _ => ((0 : F), (0 : F)))
        (fun m => (weightedValue (extendTable S 0 a) (terms m),
          weightedValue (extendTable S 0 b) (terms m))))) =
      (Fintype.linearCombination F a (functional S z),
        Fintype.linearCombination F b (functional S z)) := by
  have h := functional_map S z
    ((Fintype.linearCombination F a).prod (Fintype.linearCombination F b))
  simpa only [LinearMap.prod_apply, Function.prod, Prod.zero_eq_mk, linearCombination_weights]
    using h.symm

end Proximity.AGM
