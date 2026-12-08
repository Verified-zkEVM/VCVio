/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Measure semantics for applicative sequencing

This file computes `𝒟[·]` (`evalDist`) of the applicative operations `<*>`, `<*` and `*>` in a
monad `m` with `EvalDistSemantics m` and `LawfulEvalDistSemantics m` (defined in PolyFun's
`PolyFun.Control.Monad.Measure`). In `Prod.mk <$> mx <*> my` the computation `my` does not read
the result of `mx`, and the pair has Mathlib's product measure `𝒟[mx].prod 𝒟[my]`. When one of
the two results is discarded, the other measure is scaled by the total mass of the discarded
computation, which is below one when that computation can fail.

The laws hold on arbitrary measurable spaces and do not assume that any computation is lossless
(has total mass one). They need no `MonadAttach` support, no discrete measurable space and no
measurable space on a function type.

## Main statements

* `evalDist_seq_map_prod_mk`: `Prod.mk <$> mx <*> my` has the product measure.
* `evalDist_seq_map`: `f <$> mx <*> my` has the pushforward of the product measure along
  `Function.uncurry f`.
* `evalDist_seqLeft`, `evalDist_seqRight`: `mx <* my` and `mx *> my` have the kept measure
  scaled by the total mass of the discarded computation.
-/

public section

open MeasureTheory

universe u v

variable {m : Type u → Type v} [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α β γ : Type u}

section
variable [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Independently sampled applicative pairs have the product of their output measures. -/
@[simp high, grind norm]
theorem evalDist_seq_map_prod_mk (mx : m α) (my : m β) :
    𝒟[Prod.mk <$> mx <*> my] = 𝒟[mx].prod 𝒟[my] := by
  simpa only [seq_eq_bind_map, map_eq_bind_pure_comp, bind_assoc, Function.comp_def,
    pure_bind] using evalDist_pair mx my

/-- An applicative binary operation pushes its product law forward along the uncurried operation.
Only that operation's joint measurability is needed, without a measurable function space. -/
theorem evalDist_seq_map (mx : m α) (my : m β) (f : α → β → γ)
    (hf : Measurable (Function.uncurry f)) :
    𝒟[f <$> mx <*> my] = (𝒟[mx].prod 𝒟[my]).map (Function.uncurry f) := by
  have h : f <$> mx <*> my = Function.uncurry f <$> (Prod.mk <$> mx <*> my) := by
    simp [map_seq, Functor.map_map, Function.comp_def, Function.uncurry]
  rw [h, evalDist_map _ hf, evalDist_seq_map_prod_mk]

/-- Keeping the first result scales its measure by the second computation's successful mass. -/
@[simp high, grind norm]
theorem evalDist_seqLeft (mx : m α) (my : m β) :
    𝒟[mx <* my] = 𝒟[my] Set.univ • 𝒟[mx] := by
  have h : mx <* my = (Prod.fst : α × β → α) <$> (Prod.mk <$> mx <*> my) := by
    simp only [seqLeft_eq_bind, seq_eq_bind_map, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind]
  rw [h, evalDist_map _ measurable_fst, evalDist_seq_map_prod_mk, Measure.map_fst_prod]

/-- Keeping the second result scales its measure by the first computation's successful mass. -/
@[simp high, grind norm]
theorem evalDist_seqRight (mx : m α) (my : m β) :
    𝒟[mx *> my] = 𝒟[mx] Set.univ • 𝒟[my] := by
  rw [seqRight_eq_bind, evalDist_bind_const]

end

section
variable [MeasurableSpace β] [MeasurableSpace γ]

/-- Mapping the retained first output commutes with discarding the second output.
No measurable space or measurability obligation is needed for the intermediate first output. -/
@[simp high, grind norm]
theorem evalDist_map_seqLeft (mx : m α) (my : m β) (f : α → γ) :
    𝒟[f <$> (mx <* my)] = 𝒟[my] Set.univ • 𝒟[f <$> mx] := by
  have h : f <$> (mx <* my) = (f <$> mx) <* my := by
    simp only [seqLeft_eq_bind, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind]
  rw [h, evalDist_seqLeft]

end

section
variable [MeasurableSpace α] [MeasurableSpace γ]

/-- Mapping the retained second output commutes with discarding the first output.
No measurable space or measurability obligation is needed for the intermediate second output. -/
@[simp high, grind norm]
theorem evalDist_map_seqRight (mx : m α) (my : m β) (f : β → γ) :
    𝒟[f <$> (mx *> my)] = 𝒟[mx] Set.univ • 𝒟[f <$> my] := by
  have h : f <$> (mx *> my) = mx *> (f <$> my) := by
    simp only [seqRight_eq_bind, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
  rw [h, evalDist_seqRight]

end

section
variable [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- If `mx` and `my` are lossless, then `Prod.mk <$> mx <*> my` is lossless. -/
instance evalDist.instIsProbabilityMeasureSeqMapProdMk (mx : m α) (my : m β)
    [IsProbabilityMeasure 𝒟[mx]] [IsProbabilityMeasure 𝒟[my]] :
    IsProbabilityMeasure 𝒟[Prod.mk <$> mx <*> my] := by
  rw [evalDist_seq_map_prod_mk]
  infer_instance

/-- If `mx` and `my` are lossless, then `mx <* my` is lossless. -/
instance evalDist.instIsProbabilityMeasureSeqLeft (mx : m α) (my : m β)
    [IsProbabilityMeasure 𝒟[mx]] [IsProbabilityMeasure 𝒟[my]] :
    IsProbabilityMeasure 𝒟[mx <* my] := by
  rw [evalDist_seqLeft, measure_univ, one_smul]
  infer_instance

/-- If `mx` and `my` are lossless, then `mx *> my` is lossless. -/
instance evalDist.instIsProbabilityMeasureSeqRight (mx : m α) (my : m β)
    [IsProbabilityMeasure 𝒟[mx]] [IsProbabilityMeasure 𝒟[my]] :
    IsProbabilityMeasure 𝒟[mx *> my] := by
  rw [evalDist_seqRight, measure_univ, one_smul]
  infer_instance

end

section events

universe v'

variable {m : Type → Type v'} [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α β : Type}

/-- A final event about the first result retains the second computation's successful mass.
The retained result type needs no measurable-space argument. -/
@[simp, grind norm]
theorem prEvent_seqLeft [MeasurableSpace β] (mx : m α) (my : m β) (p : α → Prop) :
    Pr{let x ← mx <* my}[p x] = 𝒟[my] Set.univ * Pr{let x ← mx}[p x] := by
  have h : p <$> (mx <* my) = (p <$> mx) <* my := by
    simp [seqLeft_eq_bind]
  rw [prEvent_def, h, evalDist_seqLeft, smul_apply, smul_eq_mul, evalDist_singleton_true]

/-- A final event about the second result retains the first computation's successful mass.
The retained result type needs no measurable-space argument. -/
@[simp, grind norm]
theorem prEvent_seqRight [MeasurableSpace α] (mx : m α) (my : m β) (p : β → Prop) :
    Pr{let y ← mx *> my}[p y] = 𝒟[mx] Set.univ * Pr{let y ← my}[p y] := by
  rw [prEvent_def, seqRight_eq_bind, map_bind, evalDist_bind_const, smul_apply,
    smul_eq_mul, evalDist_singleton_true]

end events
