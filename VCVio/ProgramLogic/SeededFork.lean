/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.SeededFork
public import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# Seeded Forking Lemma as a Hoare Triple

This file states the seeded forking lemma of `VCVio.CryptoFoundations.SeededFork` as a
quantitative Hoare triple `OracleComp.ProgramLogic.Triple`, for proofs that work with triples.
The precondition is the lower bound of `OracleComp.le_prEvent_isSome_seededFork` and the
postcondition is the indicator that the fork succeeds.

## Main statements

* `OracleComp.ProgramLogic.triple_seededFork`: `OracleComp.seededFork` succeeds with probability
  at least the bound of `OracleComp.le_prEvent_isSome_seededFork`.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

namespace OracleComp.ProgramLogic

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
  [∀ i, SampleableType (spec.Range i)] [∀ i, DecidableEq (spec.Range i)] [unifSpec ⊂ₒ spec]
  {α : Type}

variable (main : OracleComp spec α) (qb : ι → ℕ)
    (js : List ι) (i : ι) (cf : α → Option (Fin (qb i + 1)))
    [unifSpec ˡ⊂ₒ spec]
    [OracleSpec.UniformAnswerMeasure spec]

/-- Seeded forking lemma as a quantitative Hoare triple: `seededFork main qb js i cf` returns
`some` with probability at least `acc * (acc / q - h⁻¹)`. Here `acc` is the probability that `cf`
chooses a fork point (returns `some s`) on the output of `main`, `q = qb i + 1` is the number of
possible fork points, and `h` is the number of answers of oracle `i`. The bound is
`OracleComp.le_prEvent_isSome_seededFork`. -/
theorem triple_seededFork [Fintype (spec.Range i)] :
    Triple (spec := spec)
      (let acc : ℝ≥0∞ := ∑ s, Pr{let x ← main}[cf x = some s]
       let h : ℝ≥0∞ := Fintype.card (spec.Range i)
       let q := qb i + 1
       acc * (acc / q - h⁻¹))
      (seededFork main qb js i cf)
      (fun r => if r.isSome then 1 else 0) :=
  triple_ofLE <| le_trans
    (OracleComp.le_prEvent_isSome_seededFork main qb js i cf)
    (triple_toLE (triple_prEvent_indicator (seededFork main qb js i cf) fun r ↦ r.isSome))

end OracleComp.ProgramLogic
