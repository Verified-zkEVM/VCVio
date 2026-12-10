# Polynomial runs for computational complexity

PolyFun's polynomial runs are the one way to state that an oracle program runs in polynomial time.
VCVio's backend-relative layer over PolyFun's quantitative realizability is removed. See the
[design](../../design/computational-complexity.md).

## Removed modules

In `VCVio.CryptoFoundations.Asymptotics`: `OracleClosure`, `RankedRun`, `PathSemantics` and
`ComplexityTactics`. `ComputationalComplexity` keeps its name and has new contents.

## Replacements

| Old, in `OracleComp.Complexity` | Use |
|---|---|
| `IsOraclePPTBy Q bd contract program`, `OracleProgram.IsOraclePPTBy`, `IsStrictPPTBy` | PolyFun's `IsPolyRealizableOn C bd allows dom program` or `IsPolyRealizableWithSilentOn`, which take an `OracleComp` program as it is |
| `IsPPTBy`, with `fairCoinContract` | The same predicates over `coinSpec`, with `allows := fun _ _ => True` |
| `SecurityFamily.IsOraclePPTBy`, `SecurityFamily.IsOraclePPTByContract`, `SecurityFamily.IsCoinPPTByUnder` | `OracleComp.SecurityFamily.IsPolyRealizableWithSilentOn` |
| `OracleContract` and its family form, `SecurityFamily.ResourceContract` | The relation `allows` on answers, with any bound on their size stated in it |
| `PureCertificate` | `isPolyRealizableOn_ofFn` |
| `BindCertificate` | `IsPolyRealizableOn.bindWith` |
| `HandlerCertificate` | `IsPolyRealizableOn.substitute` |
| `RankedPPTCertificate` | The loop rules `iterateM`, `foldlM` and `findSomeM?` |
| `StrictPPTWitness.isTotalRollBound` | `OracleComp.SecurityFamily.IsPolyRealizableWithSilentOn.exists_isTotalQueryBound` for a family. For one program, `DynComputation.Implements.resolvesInUnder_init_iff_costUnder_le` at the run's `resolves` |
| `StrictPPTWitness.expectedQueryCount_le` | `PFunctor.FreeM.expectedQueryCount_le_of_isTotalRollBound` at that bound |
| the tactic `ppt` and the attribute `@[ppt_primitive]` | PolyFun's rules; on machines, cslib-frontier's `ppt` and `polytime` |

The names in the right column without `OracleComp` are in `PFunctor.DynSystem.DynComputation`.

`ResourcePolynomial`, `OracleModulus`, `OracleResourceModel` and the certificates in
`OracleComp.Complexity.RankedRun` were abbreviations of PolyFun's quantitative realizability layer. A
polynomial run states its bounds with `StepClass.IsPolyBounded` instead.

A contract that admits several reply-length models, with one machine and one second-order polynomial for
all of them, has no replacement. `allows` is one relation, fixed before the machine.

`oneTimePad.coinBitVecFamily` and `oneTimePad.CoinBitVecFamily.IsPPTByUnder` are removed. The latter
was a proposition with no proof. `VCVioFrontierExamples.OneTimePad.Machine` proves the corresponding
statements on a machine.
