# Runs against a logged oracle

| Existing client code | Update |
|---|---|
| `ProbCompRuntime.rom_evalDist_true_le x y h` | Rewrite both sides with `ProbCompRuntime.rom_evalDist_singleton`, then use `h` |
| `SignatureAlg.map_prodMap_nil_append x` | `id_map x` |

`ProbCompRuntime.rom_evalDist_singleton` is an equality for any output and any initial cache. Import
`VCVio.OracleComp.QueryTracking.RandomOracle.Simulation` for it. The module
`VCVio.CryptoFoundations.SignatureAlg.Buff` no longer imports that file or
`VCVio.EvalDist.ProbabilityBounds`.
