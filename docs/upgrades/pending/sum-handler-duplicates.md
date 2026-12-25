# Removed duplicates of the sum-handler lifting lemmas

Three lemmas about running a lifted computation under a sum of handlers had the same statement as
another lemma, and are removed:

- For `OracleComp.simulateQ_add_liftComp_sum_left`, use `QueryImpl.simulateQ_add_liftComp_left`.
- For `OracleComp.simulateQ_add_liftM_sum_left`, use `QueryImpl.simulateQ_add_liftM_left`.
- For `OracleComp.liftComp_eq_liftM_add_add`, use `OracleComp.liftComp_eq_liftM`.
