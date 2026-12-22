# Unfolding SLH-DSA padding

`SLHDSA.SHAKE128s.DigestTape.padding` now unfolds to `OracleComp.replicate`.
For a proof that took one recursive step with `rw [DigestTape.padding]`, use
`rw [DigestTape.padding_zero]` at length zero or `rw [DigestTape.padding_succ]`
at length `n + 1`. Use `DigestTape.padding_eq_replicate` to reason about the whole list.

Three restatements of existing lemmas are removed from `SLHDSA.SHAKE128s`:

- For `BlockViews.cons_bijective n`, use
  `(Fin.consEquiv fun _ : Fin (n + 1) => HashOutput).bijective`.
- For `TapeFactor.sum_tsum_comm`, use the symmetric form of `Summable.tsum_finsetSum`, with
  `CompleteLattice.summable` for summability.
- `TapeFactor.eq_of_getElem?_set` has no replacement. `List.getElem?_set_self` gives the value of
  an overwritten cell.
