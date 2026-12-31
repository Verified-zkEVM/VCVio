/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.Coercions.SubSpec.Basic
public import VCVio.OracleComp.Coercions.SubSpec.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# Query bounds and oracle-spec inclusions

This file contains preservation lemmas for structural query bounds under
`SubSpec` lifting.
-/

@[expose] public section

open OracleSpec

universe u

namespace OracleComp

variable {ι τ : Type u}
variable {spec : OracleSpec ι} {superSpec : OracleSpec τ}
variable {α : Type u}

/-- Predicate-targeted query bounds are preserved by lifting along a `SubSpec`
when the target predicate agrees with the source predicate on lifted queries.

No `LawfulSubSpec` assumption is needed: query bounds only inspect query indices,
not the distribution of responses. -/
theorem IsQueryBoundP.liftComp_subSpec
    [h : spec ⊂ₒ superSpec]
    {oa : OracleComp spec α}
    {p : spec.Domain → Prop} [DecidablePred p]
    {q : superSpec.Domain → Prop} [DecidablePred q]
    {n : ℕ}
    (hpq : ∀ t, p t ↔ q (h.onQuery t))
    (hoa : oa.IsQueryBoundP p n) :
    (liftComp oa superSpec).IsQueryBoundP q n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure x => simp
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hoa
      have hlift : liftComp (liftM (spec.query t) >>= mx) superSpec =
          liftM (superSpec.query (h.onQuery t)) >>= fun u =>
            liftComp (mx (h.onResponse t u)) superSpec := by
        rw [liftComp_bind, liftComp_query]
        exact congrArg (· >>= _) (congrArg liftM (h.liftM_eq_lift (spec.query t)))
      simp only [hlift, isQueryBoundP_query_bind_iff, ← hpq]
      exact ⟨hoa.1, fun u => ih _ (hoa.2 _)⟩

end OracleComp
