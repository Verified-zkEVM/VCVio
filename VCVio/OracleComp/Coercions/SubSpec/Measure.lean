/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.Coercions.SubSpec.Basic
public import VCVio.OracleComp.EvalDist.Measure
public import ToMathlib.MeasureTheory.Measure.UniformTable

/-!
# Distributions of lifted computations

This file shows when lifting along an inclusion `spec ⊂ₒ superSpec` keeps output distributions.
The distributions come from `OracleSpec.AnswerMeasure` instances on `spec` and `superSpec`. If
each lifted query `liftM (query t)` has, in `superSpec`, the distribution of `query t` in
`spec`, then every lifted computation `OracleComp.liftComp mx superSpec` has the distribution
of `mx`. Along a lawful inclusion between specifications with uniform answers
(`OracleSpec.UniformAnswerMeasure`) this holds for each query, because the answer translation
is a bijection and maps the uniform distribution on a finite type to the uniform distribution.

## Main statements

* `OracleComp.evalDist_liftComp_of_evalDistEq`: if each lifted query has the distribution of the
  original query, each lifted computation has the distribution of the original computation.
* `OracleComp.evalDistEq_liftM_query_uniform`: along a lawful inclusion between uniform
  specifications, a lifted query has the distribution of the original query.
* `OracleComp.evalDistEq_liftComp_uniform`: along a lawful inclusion between uniform
  specifications, a lifted computation has the distribution of the original computation.
-/

public section

open OracleSpec OracleComp MeasureTheory ProbabilityTheory
open scoped OracleSpec.PrimitiveQuery

universe u v

namespace OracleComp

variable {ι : Type u} {τ : Type v} {spec : OracleSpec ι} {superSpec : OracleSpec τ}
  [h : spec ⊂ₒ superSpec]

/-- If each lifted query `liftM (query t)` has the same distribution as `query t`, then
`liftComp mx superSpec` has the same output distribution as `mx`. -/
theorem evalDist_liftComp_of_evalDistEq [OracleSpec.AnswerMeasure spec]
    [OracleSpec.AnswerMeasure superSpec]
    (hMeasure : ∀ t, (liftM (spec.query t) : OracleComp superSpec (spec.Range t)) =ᵈ
      (liftM (spec.query t) : OracleComp spec (spec.Range t)))
    {α : Type} [MeasurableSpace α] (mx : OracleComp spec α) :
    𝒟[liftComp mx superSpec] = 𝒟[mx] := by
  induction mx using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    simp only [liftComp_bind, liftComp_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query, evalDist_bind_of_discrete]
    simp_rw [ih]
    rw [(hMeasure t).evalDist_eq]

/-- Along a lawful inclusion between specifications with uniform answers, a lifted query has the
same distribution as the original query: the bijective answer translation maps the uniform
distribution to the uniform distribution. -/
theorem evalDistEq_liftM_query_uniform [spec ˡ⊂ₒ superSpec]
    [OracleSpec.UniformAnswerMeasure spec] [OracleSpec.UniformAnswerMeasure superSpec]
    (t : spec.Domain) :
    (liftM (spec.query t) : OracleComp superSpec (spec.Range t)) =ᵈ
      (liftM (spec.query t) : OracleComp spec (spec.Range t)) := by
  let : MeasurableSpace (spec.Range t) := ⊤
  let : MeasurableSpace (superSpec.Range (h.onQuery t)) := ⊤
  have := OracleSpec.UniformAnswerMeasure.finite_range t
  have := OracleSpec.UniformAnswerMeasure.finite_range (h.onQuery t)
  have hsup : 𝒟[(liftM (spec.query t) : OracleComp superSpec (spec.Range t))] =
      𝒟[(liftM (spec.query t) : OracleComp spec (spec.Range t))] := by
    rw [liftM_eq_liftM_liftM]
    rw [show (liftM (spec.query t) : OracleQuery superSpec (spec.Range t)) =
        ⟨h.onQuery t, h.onResponse t⟩ from h.liftM_eq_lift _, liftM_eq_map_query]
    change 𝒟[h.onResponse t <$>
      (liftM (OracleSpec.query (h.onQuery t)) : OracleComp superSpec _)] = _
    rw [evalDist_map _ Measurable.of_discrete,
      evalDist_liftM_query_uniform (spec := superSpec) (h.onQuery t),
      evalDist_liftM_query_uniform (spec := spec) t]
    exact uniformOn_univ_map_equiv (Equiv.ofBijective _ (LawfulSubSpec.onResponse_bijective t))
  exact EvalDistEq.of_evalDist_eq hsup

/-- Along a lawful inclusion between specifications with uniform answers, `liftComp mx superSpec`
has the same output distribution `𝒟[mx]` as `mx`. -/
theorem evalDist_liftComp_uniform [spec ˡ⊂ₒ superSpec]
    [OracleSpec.UniformAnswerMeasure spec] [OracleSpec.UniformAnswerMeasure superSpec]
    {α : Type} [MeasurableSpace α] (mx : OracleComp spec α) :
    𝒟[liftComp mx superSpec] = 𝒟[mx] :=
  evalDist_liftComp_of_evalDistEq (fun t ↦ evalDistEq_liftM_query_uniform t) mx

/-- Along a lawful inclusion between specifications with uniform answers, `liftComp mx superSpec`
is equal in distribution to `mx`. -/
theorem evalDistEq_liftComp_uniform [spec ˡ⊂ₒ superSpec]
    [OracleSpec.UniformAnswerMeasure spec] [OracleSpec.UniformAnswerMeasure superSpec]
    {α : Type} (mx : OracleComp spec α) : liftComp mx superSpec =ᵈ mx :=
  letI : MeasurableSpace α := ⊤
  EvalDistEq.of_evalDist_eq (evalDist_liftComp_uniform mx)

end OracleComp
