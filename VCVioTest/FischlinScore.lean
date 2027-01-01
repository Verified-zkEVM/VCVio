/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.Fischlin.Score
public import VCVioTest.FiatShamirKnowledgeExtraction

/-!
# Exact honest acceptance with two one-bit minima

Two Boolean challenges give each repetition a probability 1/4 of keeping the value one.
The cutoff is inclusive. Only the two simultaneous ones cause rejection.
-/

public section

open OracleComp OracleSpec Fischlin FiatShamirKnowledgeExtractionTest Polynomial Finset
open scoped ENNReal

namespace FischlinScoreTest

private theorem complete : protocol.PerfectlyComplete := by
  intro x w _ c
  simp [protocol]

private theorem coefficients :
    minimumMass 1 2 0 = 3 / 4 ∧ minimumMass 1 2 1 = 1 / 4 := by
  norm_num [minimumMass]
  rw [ENNReal.div_self (by norm_num) (by finiteness), one_pow, ← ENNReal.inv_pow,
    show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
  refine ⟨?_, rfl⟩
  symm
  apply ENNReal.eq_sub_of_add_eq (by finiteness)
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

-- The original bound at the identical parameters is 1/2.
example : completenessError 2 1 1 2 = (1 / 2 : ℝ≥0∞) := by
  unfold completenessError
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num

/-- Acceptance of the actual experiment on a perfectly complete instance. -/
theorem accepts :
    (runtime 2 1 Unit).evalDist (do
      let (pk, sk) ←
        (Fischlin (m := OracleComp (unifSpec + fischlinROSpec Unit Bool Bool Unit 2 1 Unit))
          protocol relation 2 1 1 Unit).keygen
      let sig ←
        (Fischlin (m := OracleComp (unifSpec + fischlinROSpec Unit Bool Bool Unit 2 1 Unit))
          protocol relation 2 1 1 Unit).sign pk sk ()
      (Fischlin (m := OracleComp (unifSpec + fischlinROSpec Unit Bool Bool Unit 2 1 Unit))
        protocol relation 2 1 1 Unit).verify pk () sig) {true} = 15 / 16 := by
  rw [acceptance_eq_massThrough protocol relation 2 1 1 Unit complete (),
    show FinEnum.card Bool = 2 from rfl, scorePolynomial, PFunctor.countWith_ofArity]
  erw [Fin.sum_univ_two]
  simp only [coefficients.1, coefficients.2, ProbComp.massThrough, Finset.sum_range_succ,
    pow_two, add_mul, mul_add, monomial_mul_monomial, coeff_add, coeff_monomial]
  norm_num
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end FischlinScoreTest
