/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.EvalDist.BitVec.Measure
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# One-time pad with uniform bit vectors

This file states the one-time-pad laws for the canonical uniform sampler `$ᵗ BitVec n`. The
sampler is `FinEnum.SampleableType` for Mathlib's enumeration of `BitVec n`: one uniform index,
drawn with a single `unifSpec` query. Its output measure is uniform
(`SampleableType.evalDist_bitVec`). A uniform XOR key gives a uniform
ciphertext and makes the ciphertext independent of the message. The general laws for any uniform
bit-vector computation are in `VCVio/EvalDist/BitVec/Measure.lean`.

## Main statements

* `evalDist_xor_uniformSample`: `k ^^^ msg` is uniform for a uniform key `k`.
* `evalDist_pair_xor_uniformSample`: the pair of a message and its ciphertext has the product of
  the message distribution and the uniform measure.
* `evalDist_cipher_from_pair_uniformSample`: the ciphertext is uniform for any message
  distribution.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal MeasureTheory ProbabilityTheory

/-- XOR with a sampled uniform bit vector has a uniform output measure. -/
theorem evalDist_xor_uniformSample (sp : ℕ) (msg : BitVec sp) :
    𝒟[(fun k : BitVec sp => k ^^^ msg) <$> ($ᵗ BitVec sp)] = uniformOn Set.univ :=
  evalDist_xor_uniform_right _ msg (SampleableType.evalDist_bitVec sp)

/-- A sampled key makes the one-time-pad ciphertext independent of the message. -/
theorem evalDist_pair_xor_uniformSample (sp : ℕ) (mx : ProbComp (BitVec sp)) :
    𝒟[do
      let msg ← mx
      let key ← $ᵗ BitVec sp
      return (msg, key ^^^ msg)] =
        𝒟[mx].prod (uniformOn Set.univ : Measure (BitVec sp)) :=
  evalDist_pair_xor_uniform_right mx ($ᵗ BitVec sp) id
    (SampleableType.evalDist_bitVec sp)

/-- A sampled key gives every ciphertext the uniform output measure. -/
theorem evalDist_cipher_from_pair_uniformSample
    (sp : ℕ) (mx : ProbComp (BitVec sp)) :
    𝒟[do
      let msg ← mx
      let key ← $ᵗ BitVec sp
      return key ^^^ msg] = uniformOn Set.univ := by
  exact evalDist_bind_xor_uniform mx ($ᵗ BitVec sp) id
    (OracleComp.evalDist_apply_univ_eq_one mx)
    (SampleableType.evalDist_bitVec sp)
