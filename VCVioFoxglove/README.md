# VCVioFoxglove

`OracleComp` programs in [Foxglove](https://github.com/NethermindEth/Foxglove), a
probabilistic separation logic in the style of Bluebell and Amaryllis, built on
[iris-lean](https://github.com/leanprover-community/iris-lean).

Foxglove reasons about programs of coin flips (`Foxglove.Interp.BernoulliM`). This package
compiles VCVio's `OracleComp` into those programs, so that Foxglove's weakest precondition
`wp`, its stateful variant `wpSt`, and their rules apply to VCVio programs. It is a nested
package so that VCVio's core libraries, and their dependents, do not depend on Foxglove or
iris-lean.

| Module | Contents |
| --- | --- |
| `VCVioFoxglove.OracleComp.Interp` | `OracleBernoulliInterpretable` and `interp`, the compilation of `OracleComp` into Foxglove's programs, with `unifSpec` answered by rejection sampling |
| `VCVioFoxglove.OracleComp.UnifSpec` | `wp_unifSpec_query`: a `unifSpec` query is uniform |
| `VCVioFoxglove.OracleComp.ROM` | Lazily sampled random oracles, interpreted with the cache as state |
| `VCVioFoxglove.OracleComp.ROMRules` | `WP_ST_HASH_QUERY`, the rule for one random-oracle query, and `WP_ST_HASH_LAW`: every program over the random oracle has the law `lawSt` |
| `VCVioFoxglove.OracleComp.ROMProb` | Bounds on `lawSt`: fresh answers, fresh hits on a target, and the birthday bound |
| `VCVioFoxgloveExamples.MultiExtractability` | Chiesa–Yogev's multi-extractability of the hash commitment, proved as a `wpSt` triple and read back onto the game's own run by Foxglove's adequacy theorem |

Build from this directory:

```sh
lake exe cache get && lake build
```
