/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.ProgramLogic.Relational.Basic

/-!
# Coupled expectations of oracle computations

A postcondition assigns a nonnegative reward to a pair of outputs. The two computations and
their oracle answer measures fix the marginal laws. Choosing a coupling determines which
outputs occur together and hence the expected reward. `eRelWP` takes the supremum over
these choices. For a relation, `RelPost.indicator` rewards pairs satisfying it with one.

These definitions apply to arbitrary oracle response types. Composition rules and the
connection to statistical distance are in `VCVio.ProgramLogic.Relational.Quantitative`.

## Main definitions

* `OracleComp.ProgramLogic.Relational.eRelWP oa ob g`: the supremum over couplings of the
  expected value of `g`.
* `OracleComp.ProgramLogic.Relational.RelPost.indicator R`: the `0`/`1`-valued indicator of a
  relation `R`.
* `OracleComp.ProgramLogic.Relational.ApproxRelTriple ε oa ob R`: the bound
  `1 - ε ≤ eRelWP oa ob (RelPost.indicator R)`.

## Implementation notes

This file holds only the definitions. Files that need only the definitions, such as the
notation file `VCVio.ProgramLogic.NotationCore`, do not import the proofs.
-/

@[expose] public section

open ENNReal OracleSpec OracleComp

universe u

namespace OracleComp.ProgramLogic.Relational

variable {ι₁ : Type u} {ι₂ : Type u}
variable {spec₁ : OracleSpec.{u, 0} ι₁} {spec₂ : OracleSpec.{u, 0} ι₂}
variable [AnswerMeasure spec₁] [AnswerMeasure spec₂]
variable {α β : Type}

/-- Supremum of the lower integral of `g` over couplings of the two output laws.
Each marginal uses the discrete measurable space on its output type. A particular coupling
therefore gives a lower bound on `eRelWP oa ob g`. -/
noncomputable def eRelWP (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β)
    (g : α → β → ℝ≥0∞) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  letI : MeasurableSpace β := ⊤
  ExpectationWP.eRelWP oa ob g

/-- The reward is one on pairs satisfying `R` and zero elsewhere. -/
noncomputable def RelPost.indicator (R : RelPost α β) (a : α) (b : β) : ℝ≥0∞ :=
  letI := Classical.dec (R a b)
  if R a b then 1 else 0

/-- The supremum of the coupled expectations of the indicator of `R` is at least `1 - ε`.
A coupling reaching that threshold suffices. At `ε = 0` the required supremum is one.
For `1 ≤ ε` the threshold is zero and the judgment holds for every relation. -/
def ApproxRelTriple (ε : ℝ≥0∞) (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β)
    (R : RelPost α β) : Prop :=
  1 - ε ≤ eRelWP oa ob (RelPost.indicator R)

end OracleComp.ProgramLogic.Relational
