/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.WeightedLabels

/-! # Finite-cover bridges for chronological Proximity execution

The shared weighted-interface cover bounds the private lookups of the label-recording
handler and its final verification target. The shared extractor's finite-table law also
retains the chronological representations through `indexedWeightedTableOracle_run_eq`.
The finite cover is used only in proofs and never enumerated by the executable reduction.
-/

public section

open OracleComp OracleSpec GroupModel.LinearFunctional

namespace Proximity.Weighted

/-- Chronological execution uses only the public program's covered bases. -/
theorem oracle_covered {F I M R G α : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (S : Finset I) (target : α → M) (hash sign : R → G)
    (oa : OracleComp (weightedInterfaceSpec I M G) α)
    (h : WeightedInterfaceCovered S terms target oa) :
    QueriesCovered S ((simulateQ (weightedLabelOracle terms hash sign) oa).run []) := by
  simpa only [bind_pure] using indexedWeighted_bind_covered S terms target hash (fun _ => sign)
    (fun i _ => Sum.inl i) (fun m _ => Sum.inr m) oa h []
    pure (fun _ _ _ => allQueriesSatisfy_pure _ _)

/-- The verification target and every chronological query use covered bases. -/
theorem targetProgram_covered {F I M R G α : Type} [AddMonoid R] [SMul F R]
    (terms : M → List (I × F)) (S : Finset I) (target : α → M) (hash sign : R → G)
    (oa : OracleComp (weightedInterfaceSpec I M G) α)
    (h : WeightedInterfaceCovered S terms target oa) :
    QueriesCovered S (weightedLabelTargetProgram terms target hash sign oa) := by
  unfold weightedLabelTargetProgram
  apply indexedWeighted_bind_covered S terms target hash (fun _ => sign)
    (fun i _ => Sum.inl i) (fun m _ => Sum.inr m) oa h []
  intro out tr hout
  exact allQueriesSatisfy_bind (weightedQuery_covered S (terms (target out)) hout)
    (fun _ => allQueriesSatisfy_pure _ _)

/-- The shared lazy weighted extractor has the law of one finite table, jointly with its
output, chronological coefficient basis, and final target. -/
theorem extractionProgram_evalDistEq_finite_table {F I M R G V α : Type}
    [AddMonoid R] [SMul F R] [DecidableEq I] [SampleableType R]
    (terms : M → List (I × F)) (S : Finset I) (target : α → M)
    (hash sign : R → G) (hashRep signRep : R → V) (initial : List V)
    (oa : OracleComp (weightedInterfaceSpec I M G) α)
    (h : WeightedInterfaceCovered S terms target oa) (fallback : R) :
    (simulateQ (I →ₒ R).romImpl
      (indexedWeightedExtractionProgram terms target hash (fun _ => sign)
        (fun _ => hashRep) (fun _ => signRep) initial oa)).run' ∅ =ᵈ
      (do let table ← $ᵗ (S → R)
          let ρ := extendTable S fallback table
          let z ← weightedFixedRun (hash ∘ ρ) (fun m => sign (weightedValue ρ (terms m))) oa
          return (z.1, initial ++ z.2.map
            (Sum.elim (hashRep ∘ ρ) (fun m => signRep (weightedValue ρ (terms m)))),
            weightedValue ρ (terms (target z.1)))) := by
  have he := indexedWeightedExtractionProgram_evalDistEq_finite_table terms target
    hash (fun _ => sign) (fun _ => hashRep) (fun _ => signRep) initial oa S fallback
    (indexedWeightedExtractionProgram_covered S terms target hash (fun _ => sign)
      (fun _ => hashRep) (fun _ => signRep) initial oa h)
  simpa only [indexedWeightedTableOracle_run_eq, Functor.map_map, bind_pure_comp, weightedValue,
    Function.comp_def] using he

end Proximity.Weighted
