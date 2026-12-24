# Fixed-table runs and direct table interpretation

`GroupModel.LinearFunctional.fixedTableLoggedRun_completeTable_project` is replaced by
`OracleComp.fst_fst_map_fixedTableLoggedRun`, in
`VCVio.OracleComp.QueryTracking.RandomOracle.TableProjection`. The run may now use any table `g`,
and the program is interpreted by `completeTable c g`.

| Existing client code | Update |
|---|---|
| `fixedTableLoggedRun_completeTable_project oa ∅ g` | `OracleComp.fst_fst_map_fixedTableLoggedRun oa g ∅` |
| `fixedTableLoggedRun_completeTable_project oa c g`, a run from `completeTable c g` | `OracleComp.fst_fst_map_fixedTableLoggedRun oa (completeTable c g) c`, then rewrite with `completeTable_idempotent` |

The module `VCVio.CryptoFoundations.GroupModel.LinearFunctional.LazyTable` is removed. Import
`TableProjection` for the lemma. A file that used `LazyTable` for its imports needs
`VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable`, `.LoggedRun` or `.Simulation`.
