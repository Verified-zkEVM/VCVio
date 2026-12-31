# Single-query lemmas

- Replace `OracleQuery.input_apply` and `OracleQuery.cont_apply` with `OracleQuery.input_mk` and
  `OracleQuery.cont_mk`.
- For `OracleComp.pure_eq_query_iff_false` and `OracleComp.query_eq_pure_iff_false`, use `simp`
  or apply `iff_false_intro` to `OracleComp.pure_ne_query t u` or `OracleComp.query_ne_pure t u`.
