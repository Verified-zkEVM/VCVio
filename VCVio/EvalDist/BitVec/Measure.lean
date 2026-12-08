/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Measure.UniformTable
public import ToCslib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Data.LawfulXor.Equiv

/-!
# Measure laws for XOR on bit vectors

XOR by a fixed bit vector is a permutation of `BitVec n`. A computation whose measure is
uniform on `BitVec n` therefore stays uniform after XOR with any fixed vector, whatever sampler
produces it. This file states that law and the one-time-pad laws that follow from it: XOR with
an independent uniform key hides a message drawn by another computation. The measures come from
`EvalDistSemantics m` with `LawfulEvalDistSemantics m`, and uniformity is a hypothesis such as
`𝒟[keys] = uniformOn Set.univ`.

## Main statements

* `evalDist_xor_uniform`: XOR with a fixed vector keeps a uniform measure uniform.
* `evalDist_pair_xor_uniform`: if `a` is drawn from `mx` and then a key from a uniform `keys`,
  the pair `(a, message a ^^^ key)` has the product measure of `𝒟[mx]` and the uniform measure.
  The ciphertext is independent of `a`, and `mx` may lose mass.
* `evalDist_bind_xor_uniform`: the ciphertext `key ^^^ message a` alone is uniform when `mx` is
  lossless (has total mass one).
-/

public section

open MeasureTheory ProbabilityTheory

universe v

/-- If `𝒟[mx]` is uniform on `BitVec n`, then so is the measure of `msg ^^^ k` for `k` drawn
from `mx`. -/
theorem evalDist_xor_uniform {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {n : ℕ}
    (mx : m (BitVec n)) (msg : BitVec n)
    (huniform : 𝒟[mx] = uniformOn Set.univ) :
    𝒟[(fun k : BitVec n => msg ^^^ k) <$> mx] = uniformOn Set.univ := by
  rw [evalDist_map_of_discrete, huniform]
  exact uniformOn_univ_map_equiv (Equiv.xor msg)

/-- `evalDist_xor_uniform` for `k ^^^ msg`, the order of key and message in a one-time-pad
ciphertext. -/
theorem evalDist_xor_uniform_right {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {n : ℕ}
    (mx : m (BitVec n)) (msg : BitVec n)
    (huniform : 𝒟[mx] = uniformOn Set.univ) :
    𝒟[(fun k : BitVec n => k ^^^ msg) <$> mx] = uniformOn Set.univ := by
  have hmap : (fun k : BitVec n => k ^^^ msg) = (msg ^^^ ·) := by
    funext k
    exact BitVec.xor_comm k msg
  rw [hmap]
  exact evalDist_xor_uniform mx msg huniform

/-- Draw `a` from `mx`, then an independent key from a uniform `keys`, and return
`(a, message a ^^^ key)`. The output measure is the product of `𝒟[mx]` and the uniform measure
on `BitVec n`: the ciphertext is independent of `a`. The draw `mx` may lose mass. -/
theorem evalDist_pair_xor_uniform {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {n : ℕ}
    (mx : m α) (keys : m (BitVec n)) (message : α → BitVec n)
    (hkeys : 𝒟[keys] = uniformOn Set.univ) :
    𝒟[do
      let a ← mx
      let key ← keys
      return (a, message a ^^^ key)] =
        𝒟[mx].prod (uniformOn Set.univ : Measure (BitVec n)) := by
  rw [evalDist_bind_of_discrete]
  have hinner (a : α) :
      𝒟[keys >>= fun key => pure (a, message a ^^^ key)] =
        (uniformOn Set.univ : Measure (BitVec n)).map
          (fun key => (a, message a ^^^ key)) := by
    simpa only [map_eq_bind_pure_comp, Function.comp_def, hkeys] using
      (evalDist_map_of_discrete keys (fun key : BitVec n => (a, message a ^^^ key)))
  simp_rw [hinner]
  exact bind_uniformOn_map_equiv_eq_prod 𝒟[mx] (fun a => Equiv.xor (message a))

/-- `evalDist_pair_xor_uniform` for the ciphertext `key ^^^ message a`. -/
theorem evalDist_pair_xor_uniform_right {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {n : ℕ}
    (mx : m α) (keys : m (BitVec n)) (message : α → BitVec n)
    (hkeys : 𝒟[keys] = uniformOn Set.univ) :
    𝒟[do
      let a ← mx
      let key ← keys
      return (a, key ^^^ message a)] =
        𝒟[mx].prod (uniformOn Set.univ : Measure (BitVec n)) := by
  simpa only [BitVec.xor_comm] using evalDist_pair_xor_uniform mx keys message hkeys

/-- If `mx` is lossless and `keys` is uniform, the ciphertext `key ^^^ message a`, for `a` drawn
from `mx` and an independent key, is uniform on `BitVec n`. -/
theorem evalDist_bind_xor_uniform {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {n : ℕ}
    (mx : m α) (keys : m (BitVec n)) (message : α → BitVec n)
    (hmx : 𝒟[mx] Set.univ = 1) (hkeys : 𝒟[keys] = uniformOn Set.univ) :
    𝒟[do
      let a ← mx
      let key ← keys
      return key ^^^ message a] = uniformOn Set.univ := by
  rw [evalDist_bind_of_discrete]
  have hinner (a : α) :
      𝒟[keys >>= fun key => pure (key ^^^ message a)] = uniformOn Set.univ := by
    simpa only [map_eq_bind_pure_comp, Function.comp_def] using
      evalDist_xor_uniform_right keys (message a) hkeys
  simp_rw [hinner]
  rw [Measure.bind_const, hmx, one_smul]
