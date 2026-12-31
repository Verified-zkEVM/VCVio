# VCVioFoxglove

`OracleComp` programs in [Foxglove](https://github.com/NethermindEth/Foxglove), a
probabilistic separation logic in the style of Bluebell and Amaryllis, built on
[iris-lean](https://github.com/leanprover-community/iris-lean).

Foxglove reasons about programs of coin flips (`Foxglove.Interp.BernoulliM`). This package
compiles VCVio's `OracleComp` into those programs, so that Foxglove's weakest precondition `wp`
and its rules apply to VCVio programs, and proves that the compiled programs have the
probabilities VCVio's own semantics gives them. It is a nested package so that VCVio's core
libraries, and their dependents, do not depend on Foxglove or iris-lean.

A stateless spec such as `unifSpec` is an instance of `OracleBernoulliInterpretable`, and `wp`
applies to its programs directly. A stateful interpretation is a handler into
`StateT σ BernoulliM`, chosen explicitly: a program `oa` run through the handler `impl` from the
state `s` is the coin-flip program `lowerState s (simulateQ impl oa)`, which returns the result
paired with the final state. The random oracle is the handler `hashImpl k`, with the cache as
state.

| Module | Contents |
| --- | --- |
| `VCVioFoxglove.OracleComp.Interp` | `OracleBernoulliInterpretable`, the handler `bernoulliImpl` and the compilation `interp = simulateQ (bernoulliImpl spec)`, with `unifSpec` answered by `split`; `sumStateImpl` combines stateful handlers on a sum of specs |
| `VCVioFoxglove.OracleComp.UnifSpec` | `wp_unifSpec_query`: a `unifSpec` query is uniform |
| `VCVioFoxglove.OracleComp.ProbSpec` | `wp_probSpec_query`: a `probSpec` query at `(n, m)` is uniform on `Fin (m + 1)` |
| `VCVioFoxglove.OracleComp.CoinSpec` | `wp_coinSpec_query`: a `coinSpec` query is a fair coin. Its interpretation is a scoped instance (`open scoped Foxglove.CoinSpec`), because `coinSpec` unfolds to `Unit →ₒ Bool` and a global instance would also answer a random oracle of that type with fresh coins |
| `VCVioFoxglove.OracleComp.ROM` | The lazily sampled random oracles `romImpl` and `hashImpl k` for `hashSpec k : List Bool →ₒ BitVec k`, handlers with the cache as state |
| `VCVioFoxglove.OracleComp.ROMRules` | `WP_HASH_QUERY`, the rule for one random-oracle query, and `WP_HASH_LAW`: every program over the random oracle has the law `lawSt` |
| `VCVioFoxglove.OracleComp.Bridge` | Agreement with VCVio's semantics: `prEvent_eq_lawOf` for `ProbComp`, `prEvent_randomOracle_run_eq_lawSt` and `evalDist_randomOracle_run_eq_lawSt` for `(hashSpec k).randomOracle` from any cache, and `prEvent_randomOracle_run_le_of_wp`, which turns a Foxglove triple into a bound on `Pr{…}[…]`. `OracleComp.prEvent_run_simulateQ_randomOracle_eq_cachingOracle` equates the runs through `randomOracle` and `cachingOracle` for any spec with uniform answers |
| `VCVioFoxglove.OracleComp.ROMProb` | Bounds on `lawSt`: fresh answers, and VCVio's fresh-hit and birthday bounds for `cachingOracle`, which hold for `lawSt` by the bridge |
| `VCVioFoxglove.OracleComp.FoxgloveROMProb` | The same facts as `wp` triples whose postcondition gives the result some law `μ` with the stated property, proved with the rules: `wp_bind_exists_law` (sequencing, by `C_SKOLEM` and `C_BIND`), the induction `WP_HASH_IND`, and `WP_HASH_EXTENDS`, `WP_HASH_FRESH_EQ`, `WP_HASH_FRESH_HIT`, `WP_HASH_COLLISION` |
| `VCVioFoxgloveExamples.MultiExtractability` | Chiesa–Yogev's multi-extractability of the hash commitment, as a `wp` triple (`cm_multiExtractable`) and as a bound in VCVio's semantics (`cm_multiExtractGame_prEvent`) |
| `VCVioFoxgloveExamples.FramedQuery` | A random-oracle query under a frame and a conditioning, with `WP_FRAME` and `C_WP_SWAP` |
| `VCVioFoxgloveTest` | Regressions: a Foxglove proof read as a VCVio probability, private randomness next to a random oracle through `sumStateImpl`, the query bound of the example, and the scope of the `coinSpec` interpretation |

## What the example proves

`cm_multiExtractGame_prEvent` is about the game run through VCVio's lazily sampled random oracle
`(hashSpec k).randomOracle` from the empty cache. For `N` commitments and an adversary making at
most `t` hash queries on every path of its program (`IsTotalQueryBound`, a syntactic bound),
with `t ≥ 2N`, the extractor fails with probability at most `½·t²/2ᵏ + N·t/2ᵏ`.

- The adversary starts from a fixed state and has hash access alone.
  `cm_multiExtractGame_prEvent_of_coins` gives the same bound for an adversary that first draws
  private coins, when the query bound holds for every value of the coins in their support.
- `t ≥ 2N` is needed: `VCVioFoxgloveTest.QueryBound` has a zero-query adversary that wins with
  probability `1/2` at `N = 1`, `k = 1`.
- The book also bounds the extractor's running time. That bound is not formalized: the query
  budget does not restrict the length of the queries, and `decode` indexes a list repeatedly.

## Known issue: `⊤` is ambiguous

iris-lean declares `notation "⊤" => top` globally (`Iris/Std/Classes.lean`), so a module that
imports this package sees two readings of `⊤`: Iris's and Mathlib's `Top.top`. A `⊤` whose type
is not fixed where it is elaborated, as in `x ≤ ⊤` or `(⊤ : ℝ≥0∞) = ⊤`, fails with "Ambiguous
term". Write `Top.top`, or give each `⊤` a type ascription. The fix is to scope the notation in
iris-lean: [leanprover-community/iris-lean#781](https://github.com/leanprover-community/iris-lean/issues/781).

## Building

From this directory:

```sh
lake exe cache get && lake build VCVioFoxglove VCVioFoxgloveExamples VCVioFoxgloveTest
```

The lockfile follows the root pins. To change the Foxglove revision or to follow a root pin
change, see *Nested Package Lockfiles* in [`CONTRIBUTING.md`](../CONTRIBUTING.md).
