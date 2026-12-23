# State invariants for simulations

`OracleComp.simulateQ_run_preserves_inv_of_query` now takes a base monad `m` with
`LawfulMonadAttach`. Lean infers it from the handler in ordinary applications.

If a call specifies `(spec' := target)`, replace it with `(m := OracleComp target)`.
Drop any explicit `(ι' := ...)` argument. The handler, invariant and proof of the
per-query step stay the same.
