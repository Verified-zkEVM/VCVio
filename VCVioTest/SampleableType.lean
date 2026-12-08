/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio

/-!
# Regression tests for `SampleableType` instance coverage

The cardinality of array-backed vectors at an infinite entry type and length zero, the one
`Fintype (BitVec n)` instance that sampling and enumeration share, the uniform event on `BitVec n`
through `simp`, and compiled uses of the function, sum, `Finset`, `Sym`, permutation and embedding
samplers and of uniform selection from vectors and arrays, which fail if the instance that search
finds is noncomputable.
-/

public section

open OracleComp ProbComp ENNReal

section SampleableType

-- The array-backed vector type has `|α| ^ n` elements, also for an infinite `α` and at `n = 0`.
example : Nat.card (Vector ℕ 0) = 1 := by simp [Nat.card_arrayVector]

-- BitVec sampling and finite enumeration share Mathlib's canonical FinEnum-derived Fintype.
example (n : ℕ) : (inferInstance : Fintype (BitVec n)) = FinEnum.instFintype := rfl

example (n : ℕ) (x : BitVec n) : Pr{let y ← $ᵗ (BitVec n)}[y = x] = (2 ^ n : ℝ≥0∞)⁻¹ := by
  simp [Finset.filter_eq']

/-- Compiled, so it fails if the noncomputable `instSampleableTypePiFintype` outranks the
computable function samplers. -/
example : SampleableType (Fin 3 → Bool) := inferInstance

/-- Compiled at a `Fin` domain, where search finds `instSampleableTypeFinFunc`, not the general
`FinEnum`-domain instance `instSampleableTypeFunc`; it fails if the `Fin`-domain sampler becomes
noncomputable or is outranked by `instSampleableTypePiFintype`. -/
example : SampleableType (Fin 4 → Fin 2) := inferInstance

/-- These three `example`s check that the sum and `Finset` samplers compile (a noncomputable
instance fails them): `Sum`-typed sampling goes via `FinEnum.sum` and `FinEnum.SampleableType`, and
`Finset α` for a `FinEnum` element type is drawn uniformly from the `2^|α|` subsets. -/
example : SampleableType (Fin 2 ⊕ Fin 3) := inferInstance

example : SampleableType (Finset (Fin 3)) := inferInstance
example : SampleableType (Finset (Fin 4 ⊕ Fin 2)) := inferInstance

/-- Size-`n` multisets over a nonempty `FinEnum` type, sampled uniformly and *computably*. -/
example : SampleableType (Sym Bool 3) := inferInstance

/-- Permutations of a `FinEnum` type: `n!` outcomes, sampled uniformly and *computably*. -/
example : SampleableType (Equiv.Perm (Fin 3)) := inferInstance

/-- Function embeddings (injections) between `FinEnum` types, sampled uniformly and *computably*.
The `Nonempty (β ↪ α)` hypothesis amounts to `card β ≤ card α`, which is supplied at use-site. -/
example : SampleableType (Fin 2 ↪ Fin 3) :=
  haveI : Nonempty (Fin 2 ↪ Fin 3) :=
    ⟨⟨Fin.castLE (by omega), Fin.castLE_injective _⟩⟩
  inferInstance

end SampleableType

section HasUniformSelect

-- These three `example`s check that uniform selection from a `Vector`, a `List.Vector` and an
-- `Array` compiles (a noncomputable instance fails them).
example : HasUniformSelect! (Vector Bool 3) Bool := inferInstance
example : HasUniformSelect! (List.Vector Bool 3) Bool := inferInstance
example : HasUniformSelect (Array Bool) Bool := inferInstance

end HasUniformSelect
