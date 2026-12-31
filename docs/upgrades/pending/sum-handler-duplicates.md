# Lifting with a sum of handlers

For `p : OracleComp (a + b) α`, the general lemmas also apply when the target is
`(a + b) + c`. Replace each call as follows.

| Old call | New call |
|---|---|
| `OracleComp.simulateQ_add_liftComp_sum_left hab hc p` | `QueryImpl.simulateQ_add_liftComp_left hab hc p` |
| `OracleComp.simulateQ_add_liftM_sum_left hab hc p` | `QueryImpl.simulateQ_add_liftM_left hab hc p` |
| `OracleComp.liftComp_eq_liftM_add_add p` | `OracleComp.liftComp_eq_liftM p` |
