/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.Support
public import VCVio.OracleComp.ReachableWhen
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure

/-!
# One-Way Functions and Trapdoor Permutations

This file defines the inversion experiments for one-way functions (OWFs) and trapdoor
permutations (TDPs). A function `f : X → Y` is one-way when every adversary that receives
`f x` for a uniform `x` finds a preimage, an `x'` with `f x' = f x`, only with small
probability. A trapdoor permutation has a key generator that outputs a public key `pk` and a
secret key `sk`, a forward map `forward pk` and an inverse map `inverse sk`. It is one-way when
inverting `forward pk` is hard given only `pk`. The secret key, the trapdoor, lets its holder
invert.

Both advantages are success probabilities: the probability that the experiment returns `true`.

## Main definitions

* `OneWay.OWFAdversary X Y`: an adversary that receives `f x` and outputs a candidate preimage.
* `OneWay.owfExperiment f adversary`: sample a uniform `x`, run the adversary on `f x` and check
  that its output `x'` satisfies `f x' = f x`.
* `OneWay.owfAdvantage f adversary`: `Pr[owfExperiment f adversary = true]`.
* `OneWay.TrapdoorPermutation PK SK X`: a key generator with forward and inverse maps on `X`.
* `OneWay.TrapdoorPermutation.Correct`: on every key pair the generator can output, the inverse
  map undoes the forward map.
* `OneWay.TDPAdversary PK X`: an adversary that receives `pk` and a challenge and outputs a
  candidate preimage.
* `OneWay.tdpExperiment tdp adversary`: generate keys, sample a uniform `x`, run the adversary on
  `pk` and `forward pk x` and check that its output `x'` satisfies
  `forward pk x' = forward pk x`.
* `OneWay.tdpAdvantage tdp adversary`: `Pr[tdpExperiment tdp adversary = true]`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace OneWay

variable {X Y : Type}

/-! ## One-Way Functions -/

/-- An OWF adversary receives `f(x)` and tries to find a preimage. -/
def OWFAdversary (X Y : Type) := Y → ProbComp X

/-- Sample a challenge and the adversary's candidate preimage. -/
def owfRun [SampleableType X] (f : X → Y) (adversary : OWFAdversary X Y) :
    ProbComp (X × X) := do
  let x ← $ᵗ X
  let x' ← adversary (f x)
  return (x, x')

/-- One-wayness experiment: sample `x` uniformly, give the adversary `f(x)`,
and check whether the adversary's output is a valid preimage. -/
def owfExperiment [SampleableType X] [DecidableEq Y] (f : X → Y) (adversary : OWFAdversary X Y) :
    ProbComp Bool := do
  let (x, x') ← owfRun f adversary
  return decide (f x' = f x)

/-- OWF advantage: the probability that `owfExperiment f adversary` outputs `true`, that is, that
the adversary finds some preimage of `f x` for a uniform `x`. -/
noncomputable def owfAdvantage [SampleableType X] [DecidableEq Y] (f : X → Y)
    (adversary : OWFAdversary X Y) : ℝ≥0∞ :=
  𝒟[owfExperiment f adversary] {true}

/-! ## Trapdoor Permutations -/

variable {PK SK : Type}

/-- A trapdoor permutation with public keys `PK`, secret keys `SK` and domain `X`. The forward map
uses only the public key and the inverse map uses the secret key, the trapdoor. The structure is
intended to be a permutation, but no field requires `forward pk` to be bijective.
`TrapdoorPermutation.Correct` states that `inverse sk` undoes `forward pk` on honestly generated
keys. -/
structure TrapdoorPermutation (PK SK X : Type) where
  /-- Sample a public key together with its trapdoor. -/
  keygen : ProbComp (PK × SK)
  /-- Evaluate the permutation in the forward direction under the public key. -/
  forward : PK → X → X
  /-- Invert the permutation using the trapdoor. -/
  inverse : SK → X → X

/-- A trapdoor permutation is correct if inversion recovers the original input
for all honestly generated key pairs. -/
def TrapdoorPermutation.Correct (tdp : TrapdoorPermutation PK SK X) : Prop :=
  ∀ pk sk, (pk, sk) ∈ support tdp.keygen →
    ∀ x, tdp.inverse sk (tdp.forward pk x) = x

/-- A TDP adversary receives the public key and a challenge `y = forward pk x`,
and tries to find a preimage of `y`. -/
def TDPAdversary (PK X : Type) := PK → X → ProbComp X

/-- Generate keys, sample a challenge, and retain the adversary's candidate preimage. -/
def tdpRun [SampleableType X] (tdp : TrapdoorPermutation PK SK X)
    (adversary : TDPAdversary PK X) : ProbComp ((PK × X) × X) := do
  let (pk, _) ← tdp.keygen
  let x ← $ᵗ X
  let x' ← adversary pk (tdp.forward pk x)
  return ((pk, x), x')

/-- TDP inversion experiment: generate `(pk, sk)`, sample `x` uniformly, run the adversary on
`pk` and `forward pk x`, and return whether its output `x'` satisfies
`forward pk x' = forward pk x`. The adversary does not see `sk`. -/
def tdpExperiment [SampleableType X] [DecidableEq X] (tdp : TrapdoorPermutation PK SK X)
    (adversary : TDPAdversary PK X) : ProbComp Bool := do
  let ((pk, x), x') ← tdpRun tdp adversary
  return decide (tdp.forward pk x' = tdp.forward pk x)

/-- TDP advantage: the probability that `tdpExperiment tdp adversary` outputs `true`. -/
noncomputable def tdpAdvantage [SampleableType X] [DecidableEq X]
    (tdp : TrapdoorPermutation PK SK X) (adversary : TDPAdversary PK X) : ℝ≥0∞ :=
  𝒟[tdpExperiment tdp adversary] {true}

end OneWay
