# GXMSS subtree disjointness for any index

`GXMSS.IntervalMerkle.Subtree.disjointFromInterval_child_of_parent` and
`Subtree.disjointFromInterval_descendant` take a subtree index `i : ℕ` instead of an epoch
`e : Fin (2 ^ h)`, and the heights come before the index:

- `disjointFromInterval_child_of_parent I z i (hp : DisjointFromInterval I (z + 1) (i / 2)) :
  DisjointFromInterval I z i`
- `disjointFromInterval_descendant I z k i (hzk : z ≤ k)
  (hk : DisjointFromInterval I k (i / 2 ^ (k - z))) : DisjointFromInterval I z i`

For the epoch forms, take `i := e.val / 2 ^ z` and rewrite the ancestor index. Replace
`Subtree.disjointFromInterval_child_of_parent I e z hp` with

```lean
Subtree.disjointFromInterval_child_of_parent I z (e.val / 2 ^ z)
  (by rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hp)
```

and `Subtree.disjointFromInterval_descendant I e z k hzk hk` with

```lean
Subtree.disjointFromInterval_descendant I z k (e.val / 2 ^ z) hzk
  (by rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hzk]; exact hk)
```
