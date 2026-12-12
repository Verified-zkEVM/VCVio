# GXMSS inactive frontier construction

`GXMSS.IntervalMerkle.Subtree.isInactiveFrontier_iff_expanded` is removed. Build
`Subtree.IsInactiveFrontier` with its anonymous constructor, and obtain the height bound from
`Subtree.DisjointFromInterval.height_lt`:

```lean
theorem Subtree.DisjointFromInterval.height_lt {I : Interval h} {subtreeHeight subtreeIndex : ℕ}
    (hd : Subtree.DisjointFromInterval I subtreeHeight subtreeIndex)
    (hspan : (subtreeIndex + 1) * 2 ^ subtreeHeight ≤ 2 ^ h) : subtreeHeight < h
```

Replace `(Subtree.isInactiveFrontier_iff_expanded I z i).2 ⟨hz, hspan, hd, Or.inr hparent⟩` with
`⟨hd.height_lt hspan, hspan, hd, hparent⟩`. The alternative `z = h` cannot occur, because
`hd.height_lt hspan` proves `z < h`.
For the forward direction, use `hf.height_le` and the fields `hf.span_le`, `hf.disjoint` and
`Or.inr hf.parent_not_disjoint`.
