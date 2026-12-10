/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.Coinductive.DynSystem

/-!
# Transcripts under handlers that agree on a prefix

A program run against a deterministic handler chooses each query from the answers to the earlier
ones. So if two handlers give the same answers to the first `n` queries of the run against one of
them, both runs ask the same first `n + 1` queries
(`OracleComp.take_map_fst_transcript_eq_of_agree`).
-/

public section

universe u v

namespace OracleComp

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α : Type v}

/-- **Adaptive prefixes.** If the handler `h'` answers each of the first `n` queries of the run of
`oa` against `h` as `h` does, then the runs against `h` and `h'` ask the same first `n + 1`
queries. -/
theorem take_map_fst_transcript_eq_of_agree (h h' : OracleHandler spec) (oa : OracleComp spec α)
    (n : ℕ) (agree : ∀ e ∈ (transcript h oa).take n, h' e.1 = h e.1) :
    ((transcript h' oa).map Sigma.fst).take (n + 1) =
      ((transcript h oa).map Sigma.fst).take (n + 1) := by
  induction oa generalizing n with
  | pure x => rfl
  | queryBind t k ih =>
    rw [transcript_queryBind] at agree
    rw [transcript_queryBind, transcript_queryBind]
    cases n with
    | zero => rfl
    | succ m =>
      rw [List.take_succ_cons] at agree
      have ht : h' t = h t := agree ⟨t, h t⟩ List.mem_cons_self
      rw [ht, List.map_cons, List.map_cons, List.take_succ_cons, List.take_succ_cons,
        ih (h t) m fun e he => agree e (List.mem_cons_of_mem _ he)]

end OracleComp
