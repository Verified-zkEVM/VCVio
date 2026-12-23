# Uniform table imports

`VCVio.EvalDist.Monad.UniformTable` now imports `VCVio.EvalDist.Monad.DependentTable`, and no longer
the other way round. If a file imports only `VCVio.EvalDist.Monad.DependentTable` and uses a lemma
about tables `D → R`, such as `evalDist_bind_bind_update`, replace that import with
`import VCVio.EvalDist.Monad.UniformTable`, which also exports the dependent-table laws.

A file can also have received these lemmas through another module that imports
`VCVio.EvalDist.Monad.DependentTable`, such as
`VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable`. If such a file no longer finds one of
them, add `import VCVio.EvalDist.Monad.UniformTable`.
