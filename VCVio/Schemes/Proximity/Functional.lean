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
    Weighted.Transcript (Index Slot dimension) (Proximity.Message F Slot dimension)

/-- The weights of a message on a finite proof cover of base indices. -/
@[expose] def weights {F Slot : Type} [Semiring F] [DecidableEq Slot] {dimension : ℕ}
    (S : Finset (Index Slot dimension)) (m : Proximity.Message F Slot dimension) : S → F :=
  Weighted.value (fun i => labelWeight S i) (terms m)

/-- The signing functional, with zero at the initial generator and all hash positions. -/
@[expose] def functional {F Slot G₁ G₂ : Type} [Semiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension)) (z : Trace F Slot G₁ G₂ dimension) :
    S → F := evaluate (coefficients z.1)
      ([0] ++ z.2.map (Sum.elim (fun _ => 0) (weights S)))

/-- The difference of target weights and the represented signing weights. -/
@[expose] def gap {F Slot G₁ G₂ : Type} [Ring F] [DecidableEq Slot] {dimension : ℕ}
    (S : Finset (Index Slot dimension)) (z : Trace F Slot G₁ G₂ dimension) : S → F :=
  weights S z.1.value.data - functional S z

/-- The scalar linear map interpreting a finite coefficient vector. -/
@[expose] def tableEval {F ι : Type} [CommSemiring F] [Fintype ι]
    (ρ : ι → F) : (ι → F) →ₗ[F] F := ∑ i, ρ i • LinearMap.proj i

/-- A finite coefficient vector is interpreted by its scalar dot product. -/
theorem tableEval_apply {F ι : Type} [CommSemiring F] [Fintype ι]
    (ρ v : ι → F) : tableEval ρ v = ∑ i, v i * ρ i := by
  simp [tableEval, mul_comm]

/-- The message weights interpret to the weighted scalar hash, using zero outside the cover. -/
theorem tableEval_weights {F Slot : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension)) (ρ : S → F)
    (m : Proximity.Message F Slot dimension) :
    tableEval ρ (weights S m) = Weighted.value (extendTable S 0 ρ) (terms m) := by
  rw [weights, ← Weighted.value_map]
  congr 1
  funext i
  simpa only [tableEval_apply] using sum_labelWeight_mul S i ρ

/-- Applying a linear map to the signing functional preserves every chronological position. -/
theorem functional_map {F Slot G₁ G₂ V : Type} [Semiring F] [DecidableEq Slot]
    [AddCommMonoid V] [Module F V] {dimension : ℕ}
    (S : Finset (Index Slot dimension)) (z : Trace F Slot G₁ G₂ dimension)
    (f : (S → F) →ₗ[F] V) :
    f (functional S z) = evaluate (coefficients z.1)
      ([0] ++ z.2.map (Sum.elim (fun _ => 0) (fun m => f (weights S m)))) := by
  rw [functional, ← evaluate_map]
  congr 1
  simp only [List.map_append, List.map_cons, List.map_nil, map_zero, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  cases q <;> simp

/-- The good reduction's linear coefficient is the scalar interpretation of signing weights. -/
theorem functional_good {F Slot G₁ G₂ : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension)) (ρ : S → F)
    (z : Trace F Slot G₁ G₂ dimension) :
    (goodRepresentation (extendTable S 0 ρ) z.1 z.2).lin = tableEval ρ (functional S z) := by
  rw [functional_map]
  unfold goodRepresentation
  have h := evaluate_map (LinearMap.snd F F F) (coefficients z.1)
    ([(1, 0)] ++ z.2.map (Sum.elim (fun i => (extendTable S 0 ρ i, (0 : F)))
      (fun m => ((0 : F), Weighted.value (extendTable S 0 ρ) (terms m)))))
  simp only [LinearMap.snd_apply] at h
  dsimp only
  rw [← h]
  congr 1
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map,
    LinearMap.snd_apply]
  congr 1
  apply List.map_congr_left
  intro q _
  cases q <;> simp [tableEval_weights]

/-- The good verification gap is the finite linear functional of the scalar table. -/
theorem gap_eq {F Slot G₁ G₂ : Type} [CommRing F] [DecidableEq Slot] {dimension : ℕ}
    (S : Finset (Index Slot dimension)) (ρ : S → F) (z : Trace F Slot G₁ G₂ dimension) :
    Weighted.value (extendTable S 0 ρ) (terms z.1.value.data) -
        (goodRepresentation (extendTable S 0 ρ) z.1 z.2).lin =
      ∑ i, gap S z i * ρ i := by
  rw [functional_good, ← tableEval_weights, ← map_sub, tableEval_apply]
  rfl

/-- Each covered base has exactly the direct scheme's coordinate weight. -/
theorem weights_apply {F Slot : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension))
    (m : Proximity.Message F Slot dimension) (i : S) :
    weights S m i = coordinateWeight i.val m := by
  rcases hi : i.val.1 with _ | k <;>
    simp [weights, Weighted.value, terms, labelWeight, List.map_ofFn, List.sum_ofFn,
      coordinateWeight, hi, Prod.ext_iff, eq_comm]
  by_cases hs : m.2 = i.val.2 <;> simp [hs]

/-- Summing one coordinate's weights across the covered slots recovers that vector entry. -/
theorem weights_coordinate {F Slot : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension))
    (m : Proximity.Message F Slot dimension) (h : ∀ p ∈ terms m, p.1 ∈ S)
    (k : Fin dimension) :
    tableEval (fun i : S => if i.val.1 = some k then 1 else 0) (weights S m) = m.1 k := by
  classical
  have hm : (some k, m.2) ∈ S := h ((some k, m.2), m.1 k) (by simp [terms])
  rw [tableEval_apply, Finset.sum_eq_single (⟨(some k, m.2), hm⟩ : S)]
  · simp [weights_apply, coordinateWeight]
  · intro i _ hi
    by_cases hk : i.val.1 = some k
    · have hs : i.val.2 ≠ m.2 := by
        intro hs
        apply hi
        exact Subtype.ext (Prod.ext hk hs)
      simp [weights_apply, coordinateWeight, hs]
    · simp [hk]
  · simp

/-- Projection of covered base weights to their vector coordinates. -/
@[expose] def vectorMap {F Slot : Type} [CommSemiring F] {dimension : ℕ}
    (S : Finset (Index Slot dimension)) : (S → F) →ₗ[F] (Fin dimension → F) :=
  LinearMap.pi fun k => tableEval (fun i : S => if i.val.1 = some k then 1 else 0)

/-- The covered weights of a message project to its actual vector. -/
theorem vectorMap_weights {F Slot : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension))
    (m : Proximity.Message F Slot dimension) (h : ∀ p ∈ terms m, p.1 ∈ S) :
    vectorMap S (weights S m) = m.1 := by
  funext k
  exact weights_coordinate S m h k

/-- The same projection sends the signing functional to the source's signing-vector sum. -/
theorem vectorMap_functional {F Slot G₁ G₂ : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension)) (z : Trace F Slot G₁ G₂ dimension)
    (h : ∀ q ∈ z.2, Sum.elim (fun i => i ∈ S) (fun m => ∀ p ∈ terms m, p.1 ∈ S) q) :
    vectorMap S (functional S z) = signingVector (coefficients z.1) z.2 := by
  rw [functional_map]
  unfold signingVector
  congr 2
  apply List.map_congr_left
  intro q hq
  cases q with
  | inl i => rfl
  | inr m => exact vectorMap_weights S m (h (.inr m) hq)

/-- Each covered coordinate of the signing functional is the signing weight of that base. -/
theorem functional_apply {F Slot G₁ G₂ : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension)) (z : Trace F Slot G₁ G₂ dimension)
    (i : S) : functional S z i = signingWeight (coefficients z.1) z.2 i.val := by
  change (LinearMap.proj i : (S → F) →ₗ[F] F) (functional S z) = _
  rw [functional, ← evaluate_map, signingWeight]
  congr 1
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  cases q <;> simp [weights_apply]

private theorem evaluate_eq_zero_of_forall {F : Type} [Semiring F] (coeff : List F)
    (inputs : List F) (h : ∀ x ∈ inputs, x = 0) : evaluate coeff inputs = 0 := by
  simp only [evaluate, List.mapIdx_eq_ofFn, List.sum_ofFn]
  apply Finset.sum_eq_zero
  intro i _
  rw [h _ (List.get_mem inputs i), smul_zero]

/-- A base whose slot is neither the message's slot nor covered has weight zero in it. -/
private theorem coordinateWeight_eq_zero_of_not_mem {F Slot : Type} [Semiring F]
    [DecidableEq Slot] {dimension : ℕ} (S : Finset (Index Slot dimension))
    (m : Proximity.Message F Slot dimension) (hm : ∀ p ∈ terms m, p.1 ∈ S)
    (i : Index Slot dimension) (hi : i ∉ S) : coordinateWeight i m = 0 := by
  unfold coordinateWeight
  split_ifs with hs
  · exfalso
    apply hi
    rcases i with ⟨_ | k, s⟩
    · have hs' : s = m.2 := hs
      subst hs'
      exact hm ((none, m.2), 1) (by simp [terms])
    · have hs' : s = m.2 := hs
      subst hs'
      exact hm ((some k, m.2), m.1 k) (by simp [terms])
  · rfl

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
    apply hi
    rw [coordinateWeight_eq_zero_of_not_mem S _ htarget i hS, signingWeight]
    symm
    apply evaluate_eq_zero_of_forall
    intro x hx
    simp only [List.singleton_append, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨q, hq, rfl⟩
    · rfl
    · cases q with
      | inl _ => rfl
      | inr m => exact coordinateWeight_eq_zero_of_not_mem S m (htrace (.inr m) hq) i hS
  refine ⟨⟨i, hmem⟩, ?_⟩
  simp only [gap, Pi.sub_apply, weights_apply, functional_apply]
  exact sub_ne_zero.mpr hi

/-- An affine collision is a collision of vectors: summing a coordinate's base weights over the
slots recovers that coordinate. -/
theorem FreshAffineCollision.freshCollision {F Slot G₁ G₂ : Type} [CommSemiring F]
    [DecidableEq Slot] {dimension : ℕ}
    {out : Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂)}
    {tr : Weighted.Transcript (Index Slot dimension) (Proximity.Message F Slot dimension)}
    (h : FreshAffineCollision out tr) : FreshCollision out tr := by
  classical
  refine ⟨h.1, ?_⟩
  let S : Finset (Index Slot dimension) := ((terms out.value.data).map Prod.fst ++
    tr.flatMap (Sum.elim (fun i => [i]) (fun m => (terms m).map Prod.fst))).toFinset
  have htarget : ∀ p ∈ terms out.value.data, p.1 ∈ S := fun p hp => by
    simp only [S, List.mem_toFinset, List.mem_append, List.mem_map]
    exact Or.inl ⟨p, hp, rfl⟩
  have htrace : ∀ q ∈ tr, Sum.elim (fun i => i ∈ S) (fun m => ∀ p ∈ terms m, p.1 ∈ S) q := by
    intro q hq
    cases q with
    | inl i =>
      simp only [Sum.elim_inl, S, List.mem_toFinset, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨.inl i, hq, by simp⟩
    | inr m =>
      intro p hp
      simp only [S, List.mem_toFinset, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨.inr m, hq, List.mem_map_of_mem (f := Prod.fst) hp⟩
  have hw : weights S out.value.data = functional S (out, tr) := by
    funext i
    rw [weights_apply, functional_apply]
    exact h.2 i.val
  change out.value.data.1 = signingVector (coefficients (out, tr).1) (out, tr).2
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
    have hoff : ∀ m' : Proximity.Message F Slot dimension, m'.2 ≠ s →
        ∀ i : Index Slot dimension, i.2 = s → coordinateWeight i m' = 0 := by
      intro m' hm' i hi
      simp [coordinateWeight, hi, Ne.symm hm']
    by_cases hm : m.2 = s
    · have hrest : ∀ m' ∈ ms, m'.2 ≠ s := by
        have h' : (ms.filter fun m => m.2 = s).length = 0 := by
          simp only [List.filter_cons, hm, decide_true, ite_true, List.length_cons] at h
          omega
        intro m' hm' hs'
        have : m' ∈ ms.filter fun m => m.2 = s := List.mem_filter.mpr ⟨hm', by simpa using hs'⟩
        simp [List.length_eq_zero_iff.mp h'] at this
      refine Or.inr ⟨cs.headD 0, m, List.mem_cons_self .., hm, fun i hi => ?_⟩
      rw [List.map_cons, evaluate_cons,
        evaluate_eq_zero_of_forall cs.tail _ (fun x hx => by
          obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hx
          exact hoff m' (hrest m' hm') i hi),
        add_zero, smul_eq_mul]
    · have h' : (ms.filter fun m => m.2 = s).length ≤ 1 := by
        simpa [List.filter_cons, hm] using h
      rcases evaluate_slot s ms cs.tail h' with h0 | ⟨c, m₀, hm₀, hs, hc⟩
      · refine Or.inl fun i hi => ?_
        rw [List.map_cons, evaluate_cons, h0 i hi, hoff m hm i hi, smul_zero, add_zero]
      · refine Or.inr ⟨c, m₀, List.mem_cons_of_mem _ hm₀, hs, fun i hi => ?_⟩
        rw [List.map_cons, evaluate_cons, hc i hi, hoff m hm i hi, smul_zero, zero_add]

/-- When the forged slot was signed at most once, a fresh forgery is never an affine collision:
with no signature on the slot its constant base has represented weight zero, and with one
signature the coefficients would reproduce the signed message itself. -/
theorem not_freshAffineCollision_of_admissible {F Slot G₁ G₂ : Type} [CommSemiring F]
    [Nontrivial F] [DecidableEq Slot] {dimension : ℕ}
    (out : Explained F (Proximity.Message F Slot dimension) (Group G₁ G₂))
    (tr : Weighted.Transcript (Index Slot dimension) (Proximity.Message F Slot dimension))
    (hadm : admissible out.value.data (weightedSignedMessages tr)) :
    ¬ FreshAffineCollision out tr := by
  rintro ⟨hfresh, hw⟩
  have hsw : ∀ i, signingWeight (coefficients out) tr i =
      evaluate (signingCoefficients (coefficients out).tail tr)
        ((weightedSignedMessages tr).map (coordinateWeight i)) := by
    intro i
    rw [signingWeight, List.singleton_append, evaluate_cons, smul_zero, zero_add,
      evaluate_signingCoefficients]
  rcases evaluate_slot out.value.data.2 (weightedSignedMessages tr)
      (signingCoefficients (coefficients out).tail tr) hadm with h0 | ⟨c, m₀, hm₀, hs, hc⟩
  · have e0 : coordinateWeight (none, out.value.data.2) out.value.data = (1 : F) := by
      simp [coordinateWeight]
    have h1 := hw (none, out.value.data.2)
    rw [hsw, h0 _ rfl, e0] at h1
    exact one_ne_zero h1
  · have e0 : coordinateWeight (none, out.value.data.2) out.value.data = (1 : F) := by
      simp [coordinateWeight]
    have e1 : coordinateWeight (none, out.value.data.2) m₀ = (1 : F) := by
      simp [coordinateWeight, hs]
    have h1 := hw (none, out.value.data.2)
    rw [hsw, hc _ rfl, e0, e1, mul_one] at h1
    have hv : out.value.data.1 = m₀.1 := funext fun k => by
      have e2 : coordinateWeight (some k, out.value.data.2) out.value.data =
          out.value.data.1 k := by simp [coordinateWeight]
      have e3 : coordinateWeight (some k, out.value.data.2) m₀ = m₀.1 k := by
        simp [coordinateWeight, hs]
      have hk := hw (some k, out.value.data.2)
      rw [hsw, hc _ rfl, e2, e3, ← h1, one_mul] at hk
      exact hk
    exact hfresh (by rwa [show out.value.data = m₀ from Prod.ext hv hs.symm])

/-- The affine signing representation consists of the two interpretations of the functional. -/
theorem functional_bad {F Slot G₁ G₂ : Type} [CommSemiring F] [DecidableEq Slot]
    {dimension : ℕ} (S : Finset (Index Slot dimension)) (a b : S → F)
    (z : Trace F Slot G₁ G₂ dimension) :
    evaluate (coefficients z.1) ([(0, 0)] ++ z.2.map
      (Sum.elim (fun _ => ((0 : F), (0 : F)))
        (fun m => (Weighted.value (extendTable S 0 a) (terms m),
          Weighted.value (extendTable S 0 b) (terms m))))) =
      (tableEval a (functional S z), tableEval b (functional S z)) := by
  have h := functional_map S z ((tableEval a).prod (tableEval b))
  simpa only [LinearMap.prod_apply, Function.prod, Prod.zero_eq_mk, tableEval_weights] using h.symm

end Proximity.AGM
