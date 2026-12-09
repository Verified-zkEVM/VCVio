# Shared weighted execution

Proximity, OOPS and SynchronizedPS now run one extraction program,
`indexedWeightedExtractionProgram`. The Proximity-specific copy and the
message-independent `weighted*` wrappers are gone. Names below are in
`GroupModel.LinearFunctional` unless a namespace is given.

## Modules

Both modules are deleted.

| Old import | New import |
|---|---|
| `VCVio.CryptoFoundations.GroupModel.LinearFunctional.WeightedExecution` | `VCVio.CryptoFoundations.GroupModel.LinearFunctional.IndexedWeightedExecution` |
| `VCVio.Schemes.Proximity.Weighted` | `VCVio.CryptoFoundations.GroupModel.LinearFunctional.WeightedLabels` |

`VCVio.Schemes.Proximity.Reductions` no longer re-exports `WeightedLabels`. A module that uses
`weightedLabelOracle` or `weightedLabelTargetProgram` and got them through `Reductions` must import
`VCVio.CryptoFoundations.GroupModel.LinearFunctional.WeightedLabels` directly.

## Message-independent wrappers

The indexed declarations take the same arguments, with `fun _ =>` in front of each callback
that ignored the message or label:

```lean
-- before
weightedExtractionProgram terms target hash sign hashRep signRep initial oa
-- after
indexedWeightedExtractionProgram terms target hash (fun _ => sign)
  (fun _ => hashRep) (fun _ => signRep) initial oa
```

| Old declaration | New declaration |
|---|---|
| `weightedOracle` | `indexedWeightedOracle` |
| `weightedExtractionProgram` | `indexedWeightedExtractionProgram` |
| `weightedTableOracle` | `indexedWeightedTableOracle` |
| `weightedTableOracle_run_eq` | `indexedWeightedTableOracle_run_eq` |
| `weightedExtractionProgram_table` | `indexedWeightedExtractionProgram_table` |
| `weightedExtractionProgram_covered` | `indexedWeightedExtractionProgram_covered` |
| `weightedExtractionProgram_evalDistEq_finite_table` | `indexedWeightedExtractionProgram_evalDistEq_finite_table` |

`indexedWeightedExtractionProgram` is no longer `@[reducible]`. A `simp` call that relied on
unfolding it must name it, for example
`simp [hashReduction, reductionRun, indexedWeightedExtractionProgram]`.

## `Proximity.Weighted`

Chronological execution with labelled replies is now `weightedLabelOracle` and
`weightedLabelTargetProgram`. Both are abbreviations of the indexed declarations with
`(fun _ => sign) (fun i _ => .inl i) (fun m _ => .inr m)`, so a `simp` set that unfolds
`weightedLabelTargetProgram` must also name `indexedWeightedExtractionProgram`.

| Old name | New name |
|---|---|
| `Proximity.Weighted.interfaceSpec I M G` | `weightedInterfaceSpec I M G` |
| `Proximity.Weighted.Transcript I M` | `List (I ⊕ M)` |
| `Proximity.Weighted.value`, `value_map` | `weightedValue`, `weightedValue_map` |
| `Proximity.AGM.value_pair`, `value_affine` | `weightedValue_pair`, `weightedValue_affine` |
| `Proximity.Weighted.oracle` | `weightedLabelOracle` |
| `Proximity.Weighted.oracle_run_random`, `oracle_run_hash`, `oracle_run_sign` | `weightedLabelOracle_run_random`, `weightedLabelOracle_run_hash`, `weightedLabelOracle_run_sign` |
| `Proximity.Weighted.oracle_table`, `oracle_covered`, `oracle_scalar_table` | `weightedLabelOracle_table`, `weightedLabelOracle_covered`, `weightedLabelOracle_scalar_table` |
| `Proximity.Weighted.oracle_apply` | removed; use the three `weightedLabelOracle_run_*` lemmas, or `indexedWeightedOracle_apply` without unfolding `weightedLabelOracle` (adding `weightedLabelOracle` to the same `simp` call makes it fail) |
| `Proximity.Weighted.targetProgram` | `weightedLabelTargetProgram` |
| `Proximity.Weighted.targetProgram_table`, `targetProgram_covered`, `targetProgram_scalar_table` | `weightedLabelTargetProgram_table`, `weightedLabelTargetProgram_covered`, `weightedLabelTargetProgram_scalar_table` |
| `Proximity.Weighted.extractionProgram_evalDistEq_finite_table` | `indexedWeightedExtractionProgram_evalDistEq_labelTable` |
| `Proximity.Weighted.replyPredicate` | `weightedReplyPredicate` |
| `Proximity.Weighted.fixedRun_count_le` | removed; `weightedLabelRun_count_le` bounds the count on the support of the lazy run `(simulateQ (weightedLabelOracle terms hash sign) oa).run []` |

`indexedWeightedExtractionProgram_evalDistEq_labelTable` takes the same callbacks as the
indexed program, so wrap the old label-independent ones:

```lean
-- before
Proximity.Weighted.extractionProgram_evalDistEq_finite_table terms S target
  hash sign hashRep signRep initial oa h fallback
-- after
indexedWeightedExtractionProgram_evalDistEq_labelTable terms S target
  hash (fun _ => sign) (fun _ => hashRep) (fun _ => signRep) initial oa h fallback
```

The conclusion also has the indexed form, `hashRep i (ρ i)` and `signRep m (weightedValue ρ (terms m))`.

## Statements written with `weightedValue`

`weightedValue` now lives in `WeightedQuery`. These declarations keep their names, but their
statements write `weightedValue table (terms m)` where they wrote the sum out:
`indexedWeightedTableOracle` and `indexedWeightedTableOracle_apply`,
`indexedWeightedTableOracle_run_eq`, `indexedWeightedExtractionProgram_table` and
`indexedWeightedExtractionProgram_evalDistEq_finite_table`. The two forms are definitionally
equal, so `exact` still works. A `rw`, `simp only` or `simpa` that matches the old sum must add
`weightedValue` to its simp set.

## Other changes

| Old | New |
|---|---|
| `Proximity.admissible` | `Proximity.Admissible` |
| `Proximity.affineCollisionProbability_eq A qh qs hq hg₁` | `Proximity.affineCollisionProbability_eq A qh qs hq` |
