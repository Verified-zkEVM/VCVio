/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.Constructions.RandomPermutation.Conditioning
import VCVio.EvalDist.ProbabilityBounds

/-!
# Avoiding a target under a uniform permutation

A fixed list of distinct inputs misses a target at most as often under a uniform permutation
as under independent uniform draws. The same bound holds after conditioning on a consistent
trace of misses if every listed input is fresh. Each miss leaves every target available and
reduces the number of available outputs by one.
-/

public section

open OracleComp
open scoped ENNReal

namespace OracleComp.PermutationConditioning

variable {α : Type}

section Trace

variable [DecidableEq α] [Fintype α] (trace : List (α × α)) (x : UnusedInputs trace)
    (ht : Nonempty (Extensions trace))

/-- Every target remains in the smaller pool of unused outputs after a trace of misses. -/
private theorem prEvent_miss_unused_le (C : α → Prop) (hC : ∀ e ∈ trace, ¬ C e.2) :
    Pr{let y ← uniformUnusedOutputs trace x ht}[¬ C y.1] ≤
      (Nat.card {y // ¬ C y} : ℝ≥0∞) / Nat.card α := by
  classical
  let _ : Nonempty α := ⟨x.1⟩
  let _ := SampleableType.ofFintype α
  let _ := unusedOutputs_nonempty trace x ht
  let _ := SampleableType.ofFintype (UnusedOutputs trace)
  have hall : Pr{let y ← $ᵗ α}[¬ C y] =
      (Nat.card {y // ¬ C y} : ℝ≥0∞) / Nat.card α := by
    rw [SampleableType.prEvent_uniformSample, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hall, prEvent_not_eq_one_sub, prEvent_not_eq_one_sub]
  apply tsub_le_tsub_left
  change _ ≤ Pr{let y ← $ᵗ (UnusedOutputs trace)}[C y.1]
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine ENNReal.div_le_div (Nat.cast_le.mpr ?_) (Nat.cast_le.mpr (Fintype.card_subtype_le _))
  let f : {y // C y} → {y : UnusedOutputs trace // C y.1} := fun y =>
    ⟨⟨y.1, fun e he h => hC e he (h ▸ y.2)⟩, y.2⟩
  exact Fintype.card_le_of_injective f fun _ _ h =>
    Subtype.ext (congrArg (fun y => y.val.val) h)

/-- Conditioning on one more answer amounts to adding its edge to the trace. -/
private theorem prEvent_uniformAnswerFiber_eq (y : UnusedOutputs trace) (P : Equiv.Perm α → Prop) :
    Pr{let p ← uniformAnswerFiber trace x ht y}[P p.1] =
      Pr{let p ← (uniformExtensions ((x.1, y.1) :: trace)
        (extensions_cons_nonempty trace x y ht))}[P p.1] := by
  let _ := UniformPreimage.preimage_nonempty (answer trace x) (answer_surjective trace x ht) y
  let _ : SampleableType (AnswerFiber trace x y) := SampleableType.ofFintype _
  let _ := extensions_cons_nonempty trace x y ht
  let _ := SampleableType.ofFintype (Extensions ((x.1, y.1) :: trace))
  change Pr{let p ← Subtype.val <$> ($ᵗ (AnswerFiber trace x y))}[P p.1] = _
  rw [prEvent_map]
  exact SampleableType.prEvent_uniformSample_equiv (answerFiberEquivExtended trace x y)
    (fun p => P p.1)

/-- After a trace of misses, the probability of missing `C` on all the distinct fresh
inputs in `xs` is at most the independent sampling bound. The trace may repeat edges. -/
theorem prEvent_uniformExtensions_misses_le (C : α → Prop) (hC : ∀ e ∈ trace, ¬ C e.2)
    (xs : List α) (hd : xs.Nodup) (hf : ∀ a ∈ xs, ∀ e ∈ trace, a ≠ e.1) :
    Pr{let p ← uniformExtensions trace ht}[∀ a ∈ xs, ¬ C (p.1 a)] ≤
      ((Nat.card {y // ¬ C y} : ℝ≥0∞) / Nat.card α) ^ xs.length := by
  induction xs generalizing trace with
  | nil => simp
  | cons a xs ih =>
    let u : UnusedInputs trace := ⟨a, hf a (List.mem_cons_self ..)⟩
    rw [(evalDistEq_iff_evalDist_eq.mpr (uniformExtensions_eq_bind_fibers trace u ht)).prEvent_eq,
      List.length_cons, pow_succ']
    refine le_trans ?_ (mul_le_mul' (prEvent_miss_unused_le trace u ht C hC) le_rfl)
    apply prEvent_bind_le_prEvent_mul_of_forall_le
    · intro y hy
      rw [prEvent_uniformAnswerFiber_eq trace u ht y (fun p => ∀ b ∈ a :: xs, ¬ C (p b))]
      refine le_trans (prEvent_mono _ _ (fun p => ∀ b ∈ xs, ¬ C (p.1 b))
        (fun _ h b hb => h b (List.mem_cons_of_mem _ hb))) ?_
      refine ih _ _ ?_ hd.of_cons ?_
      · exact List.forall_mem_cons.mpr ⟨hy, hC⟩
      · intro b hb
        exact List.forall_mem_cons.mpr ⟨fun he => hd.notMem ((show b = a from he) ▸ hb),
          hf b (List.mem_cons_of_mem _ hb)⟩
    · intro y hy
      rw [prEvent_uniformAnswerFiber_eq trace u ht y (fun p => ∀ b ∈ a :: xs, ¬ C (p b))]
      apply (prEvent_eq_zero_iff _ _).mpr
      intro p _ h
      have he : p.1 a = y.1 := p.2 _ (List.mem_cons_self ..)
      exact hy (he ▸ h a (List.mem_cons_self ..))

end Trace

/-- On a fixed list of distinct inputs, the probability that a uniform permutation avoids
`C` is bounded by the probability that the same number of independent uniform draws avoid it. -/
theorem prEvent_misses_le [SampleableType (Equiv.Perm α)] (C : α → Prop)
    (xs : List α) (hd : xs.Nodup) :
    Pr{let p ← $ᵗ (Equiv.Perm α)}[∀ a ∈ xs, ¬ C (p a)] ≤
      ((Nat.card {y // ¬ C y} : ℝ≥0∞) / Nat.card α) ^ xs.length := by
  classical
  rcases xs with _ | ⟨a, xs⟩
  · simp
  -- With an input in hand, finiteness of the permutation space implies finiteness of α.
  let _ : Finite α := Finite.of_injective (fun y => Equiv.swap a y) fun y z h => by
    simpa using congrArg (fun p : Equiv.Perm α => p a) h
  let _ := Fintype.ofFinite α
  let ht : Nonempty (Extensions ([] : List (α × α))) := ⟨⟨1, by simp⟩⟩
  let _ := SampleableType.ofFintype (Extensions ([] : List (α × α)))
  let e : Extensions ([] : List (α × α)) ≃ Equiv.Perm α := Equiv.subtypeUnivEquiv (by simp)
  rw [← SampleableType.prEvent_uniformSample_equiv e]
  exact prEvent_uniformExtensions_misses_le [] ht C (by simp) _ hd (by simp)

end OracleComp.PermutationConditioning
