# GXMSS interval key root

`GXMSS.Interval.keys` computes its public root with `GXMSS.IntervalMerkle.prunedRoot … h 0`
instead of `GXMSS.IntervalMerkle.root`. The key pair has the same value. Unfolding `keys` gives
`prunedRoot`, which is not definitionally equal to `root`.

Where a proof unfolds `GXMSS.Interval.keys` and then needs `root`, rewrite with
`GXMSS.Interval.keys_eq` instead: for example, replace `simp [Consistent, keys, GXMSS.keys]`
with `simp [Consistent, keys_eq, GXMSS.keys]`. Where a proof closes a goal by `rfl` against a
program that computes `root`, rewrite with `keys_eq` before `rfl`. To turn a `root` into a
`prunedRoot`, use `GXMSS.IntervalMerkle.prunedRoot_eq_subtreeRoot` after unfolding `root`.
