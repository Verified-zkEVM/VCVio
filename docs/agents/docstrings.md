# Docstring Guide

VCVio follows the
[PolyFun docstring guide](https://github.com/Verified-zkEVM/PolyFun/blob/main/docs/development/docstrings.md).
It gives the Mathlib module layout, how much of it each kind of file needs, what a declaration
docstring says, and five rules that keep docstrings true as the code changes. This page adds what
VCVio's own declarations need. [CONTRIBUTING.md](../../CONTRIBUTING.md#documentation-expectations)
gives the requirements. The [writing guide](writing.md) gives advice on the prose itself.

In VCVio, `VCVio/OracleComp/OracleComp.lean` is an API file, `VCVio/OracleComp/Support.lean` is a
lemma file, and `VCVio.lean` is an umbrella file. A Main list names the declarations that a reader
of a security proof looks for, not every lemma.

## Declarations in VCVio

Some kinds of declaration need specific content:

- **Handler.** Say what one query does and what state or log it adds. A transformer such as
  `QueryImpl.withCaching` acts on any handler `so`. An oracle such as
  `OracleSpec.cachingOracle` is the transformer applied to `QueryImpl.id'`. Say which of the two
  the declaration is.
- **Security game or assumption.** Say what the game samples, what the adversary receives, what
  it must output, and when it wins. Give the advantage as the code computes it. For example,
  `MeasureTheory.Measure.boolBias` is `|Pr[true] - Pr[false]|`, which is twice the textbook
  `|Pr[b' = b] - 1/2|` for a guessing game.
- **Bound or budget.** Say what is counted: every query, distinct queries, or queries of one
  kind. "At most `q` queries" is not the same claim as "at most `q` fresh queries".
- **Distribution.** Say which semantics gives the probabilities: a handler run with `simulateQ`,
  or an answer distribution such as `OracleSpec.UniformAnswerMeasure.coinSpec`.

## Laws proved in PolyFun

For a law that PolyFun proves and VCVio uses, the PolyFun declaration states the general law and
its hypotheses, and the VCVio docstring gives the concrete use. Do not restate the general law in
VCVio. When a PolyFun docstring is unclear or wrong, fix it in a PolyFun pull request.

## Examples

| Before | After | Reason |
|---|---|---|
| "Returns `true` for computations that don't query any oracles or fail, else `false`." (`OracleComp.isPure`) | "Returns `true` when the computation is `pure x`, and `false` when it starts with a query." | `OracleComp` has no failure. Write only what the code shows. |
| "Any lawful lift of `OracleQuery spec` into `m` gives query capability in `m`." | "Any lift of `OracleQuery spec` into `m` gives query capability in `m`." | The instance assumes no lawfulness. Write only what the code shows. |
| "This is the explicit abstraction boundary for generic PolyFun constructions; downstream semantics should use this function." | "Generic PolyFun constructions enter `OracleComp` through this function." | Plain statement, no reference to callers. |
