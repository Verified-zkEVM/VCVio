/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.ProgramLogic.Relational.Basic

/-!
# Quantitative Relational Logic: Definitions

This file defines the quantitative relational logic for `OracleComp`, in the style of eRHL
(quantitative probabilistic relational Hoare logic). Its postconditions take values in `ℝ≥0∞`
instead of `Prop`. The relational weakest precondition `eRelWP oa ob g` is the supremum, over
all couplings of the output distributions of `oa` and `ob`, of the expected value of `g`. With
the indicator of a relation `R` as `g`, it is the best probability of `R` that a coupling
achieves. This gives approximate relational triples, which allow `R` to fail with probability
at most `ε`.

## Main definitions

* `OracleComp.ProgramLogic.Relational.eRelWP oa ob g`: the supremum over couplings of the
  expected value of `g`.
* `OracleComp.ProgramLogic.Relational.RelPost.indicator R`: the `0`/`1`-valued indicator of a
  relation `R`.
* `OracleComp.ProgramLogic.Relational.ApproxRelTriple ε oa ob R`: the bound
  `1 - ε ≤ eRelWP oa ob (RelPost.indicator R)`.

## Implementation notes

This file holds only the definitions. The rules and theorems about them are in
`VCVio.ProgramLogic.Relational.Quantitative`. Files that need only the definitions, such as the
notation file `VCVio.ProgramLogic.NotationCore`, do not import those proofs.
-/

@[expose] public section

open ENNReal OracleSpec OracleComp

universe u

namespace OracleComp.ProgramLogic.Relational

variable {ι₁ : Type u} {ι₂ : Type u}
variable {spec₁ : OracleSpec.{u, 0} ι₁} {spec₂ : OracleSpec.{u, 0} ι₂}
variable [AnswerMeasure spec₁] [AnswerMeasure spec₂]
variable {α β : Type}

/-- The quantitative relational weakest precondition of eRHL for `OracleComp`.
`eRelWP oa ob g` is the supremum, over couplings of the output distributions of `oa` and `ob`, of
the expected value of `g a b` under the coupling. Both output types carry the discrete
measurable structure. -/
noncomputable def eRelWP (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β)
    (g : α → β → ℝ≥0∞) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  letI : MeasurableSpace β := ⊤
  ExpectationWP.eRelWP oa ob g

/-- Indicator postcondition: lifts a `Prop`-valued relation to an `ℝ≥0∞`-valued one. -/
noncomputable def RelPost.indicator (R : RelPost α β) (a : α) (b : β) : ℝ≥0∞ :=
  letI := Classical.dec (R a b)
  if R a b then 1 else 0

/-- The ε-approximate relational triple: `1 - ε ≤ eRelWP oa ob (RelPost.indicator R)`. The
supremum over couplings of the output distributions of the probability of `R` is at least
`1 - ε`; informally, `R` holds except with probability at most `ε`. With `R` equality it is a
statistical distance bound (`approxRelTriple_eqRel_iff_statEDist_le`). -/
def ApproxRelTriple (ε : ℝ≥0∞) (oa : OracleComp spec₁ α) (ob : OracleComp spec₂ β)
    (R : RelPost α β) : Prop :=
  1 - ε ≤ eRelWP oa ob (RelPost.indicator R)

end OracleComp.ProgramLogic.Relational
