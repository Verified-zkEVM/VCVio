/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure

/-!
# Hard Relations

This file defines relations with a generator of instances and witnesses, and the experiment that
states their hardness.
A relation `r : X → W → Bool` relates instances `x : X` to witnesses `w : W`. A
`GenerableRelation X W r` packages a probabilistic generator of pairs `(x, w)` with `r x w`. The
relation is hard for this generator when every adversary that receives a generated instance `x`
outputs a witness `w` with `r x w = true` only with small probability.

## Main definitions

* `GenerableRelation X W r`: a generator of instance-witness pairs that satisfy `r`.
* `hardRelationExperiment hr adversary`: generate `(x, w)`, give `x` to the adversary and return
  `r x w'` for its output `w'`.

## Implementation notes

The definitions are concrete: they take no security parameter and give no asymptotic notion of
hardness. The file defines no advantage. A security statement bounds the probability that
`hardRelationExperiment hr adversary` returns `true`.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

/-- A generator for the relation `r : X → W → Bool`: a probabilistic computation `gen` that
outputs instance-witness pairs, with a proof that every pair it can output satisfies `r`. -/
structure GenerableRelation
    (X W : Type) (r : X → W → Bool) where
  /-- The probabilistic computation that outputs instance-witness pairs. -/
  gen : ProbComp (X × W)
  /-- Every pair in the support of `gen` satisfies the relation `r`. -/
  gen_sound (x : X) (w : W) : (x, w) ∈ support gen → r x w

/-- The hard-relation experiment. It samples `(x, w)` from `hr.gen`, runs the adversary on the
instance `x` alone and returns `r x w'` for the adversary's output `w'`. The adversary wins when
the experiment returns `true`; its success probability is the probability of `true`. The
adversary need not find the generated witness `w`: any `w'` with `r x w'` wins. -/
def hardRelationExperiment {X W : Type} {r : X → W → Bool} (hr : GenerableRelation X W r)
    (adversary : X → ProbComp W) : ProbComp Bool := do
  let ⟨x, _⟩ ← hr.gen
  let w ← adversary x
  return r x w

