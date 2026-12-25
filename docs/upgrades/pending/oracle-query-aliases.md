# Removed duplicates of single-query lemmas

Six lemmas that restate another lemma about a single oracle query are removed:

- For `OracleQuery.input_apply` and `OracleQuery.cont_apply`, use `OracleQuery.input_mk` and
  `OracleQuery.cont_mk`.
- For `OracleComp.pure_ne_query` and `OracleComp.query_ne_pure`, use `OracleComp.pure_ne_liftM` and
  `OracleComp.liftM_ne_pure`, which hold for every lifted query and are `simp` lemmas.
- For `OracleComp.pure_eq_query_iff_false` and `OracleComp.query_eq_pure_iff_false`, use `simp`, or
  `iff_false_intro` with `OracleComp.pure_ne_liftM` or `OracleComp.liftM_ne_pure`.
