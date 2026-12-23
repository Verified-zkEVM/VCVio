/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.OracleComp.QueryTracking.RandomOracle.TableProjection

/-! # Completed tables for fixed-table runs

Forgetting the cache and log of a fixed-table execution whose table completes the initial cache
gives direct interpretation of the program by that table
(`fixedTableLoggedRun_completeTable_project`). Together with
`evalDist_simulateQ_romImpl_run'_eq_completeTable`, one sampled table then interprets an entire
adaptive execution, including later extraction lookups, while uniform queries stay independent.
-/

public section

open OracleComp OracleSpec

namespace GroupModel.LinearFunctional

/-- Forgetting the cache and log of a completed fixed-table execution gives direct table
interpretation. The completion preserves all answers already present in the initial cache. -/
theorem fixedTableLoggedRun_completeTable_project {D α : Type} {R : D → Type}
    [DecidableEq D] (oa : OracleComp (unifSpec + ofFn R) α)
    (c : (ofFn R).QueryCache) (g : ∀ d, R d) :
    (fun z => z.1.1) <$> fixedTableLoggedRun oa (completeTable c g) c =
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable c g))) oa :=
  OracleComp.fixedTableLoggedRun_completeTable_project oa c g

end GroupModel.LinearFunctional
