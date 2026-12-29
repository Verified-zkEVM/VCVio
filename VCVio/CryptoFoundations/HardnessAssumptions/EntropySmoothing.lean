/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.SecExp.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import VCVio.OracleComp.Support
public import VCVio.OracleComp.ReachableWhen
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Entropy Smoothing

This file defines the entropy-smoothing distinguishing game used by hashed ElGamal-style
constructions: the adversary distinguishes a real hash output `hash hk (z • g)` from an
independent uniform element of the output space. Here `hash : HK → G → M` is a keyed hash
family, the key `hk` is uniform and public, and the scalar `z : F` is uniform and secret.

## Main definitions

* `EntropySmoothing.realExperiment`: the adversary receives `(hk, hash hk (z • g))`.
* `EntropySmoothing.idealExperiment`: the adversary receives `(hk, h)` for a uniform `h : M`.
* `EntropySmoothing.advantage`: `|Pr[real = true] - Pr[ideal = true]|`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace EntropySmoothing

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [AddCommGroup G] [Module F G]
variable {HK : Type} [SampleableType HK]
variable {M : Type} [AddCommGroup M] [SampleableType M] [DecidableEq M]

/-- The real entropy-smoothing experiment. It samples a uniform key `hk : HK` and an
independent uniform scalar `z : F`, gives the adversary `(hk, hash hk (z • g))`, and returns the
adversary's output bit. -/
def realExperiment (g : G) (hash : HK → G → M) (adversary : HK × M → ProbComp Bool) :
    ProbComp Bool := do
  let hk ← $ᵗ HK
  let z ← $ᵗ F
  adversary (hk, hash hk (z • g))

/-- The ideal entropy-smoothing experiment. It samples a uniform key `hk : HK` and an
independent uniform `h : M`, gives the adversary `(hk, h)`, and returns the adversary's output
bit. -/
def idealExperiment (adversary : HK × M → ProbComp Bool) : ProbComp Bool := do
  let hk ← $ᵗ HK
  let h ← $ᵗ M
  adversary (hk, h)

/-- The entropy-smoothing advantage: the Boolean distance
`|Pr[realExperiment F g hash adversary = true] - Pr[idealExperiment adversary = true]|`
between the real and ideal experiments. -/
noncomputable def advantage (g : G) (hash : HK → G → M)
    (adversary : HK × M → ProbComp Bool) : ℝ≥0∞ :=
  𝒟[realExperiment F g hash adversary].boolDist 𝒟[idealExperiment adversary]

end EntropySmoothing
