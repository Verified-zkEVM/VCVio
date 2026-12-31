# Single-query lemmas

- Replace `OracleQuery.input_apply` and `OracleQuery.cont_apply` with `OracleQuery.input_mk` and
  `OracleQuery.cont_mk`.
- Replace `OracleComp.pure_ne_query t u` with `OracleComp.pure_ne_liftM u (spec.query t)`.
  In the other direction, replace `OracleComp.query_ne_pure t u` with
  `OracleComp.liftM_ne_pure (spec.query t) u`. Both replacements are `simp` lemmas.
- For `OracleComp.pure_eq_query_iff_false` and `OracleComp.query_eq_pure_iff_false`, use `simp`
  or apply `iff_false_intro` to the corresponding inequality.
