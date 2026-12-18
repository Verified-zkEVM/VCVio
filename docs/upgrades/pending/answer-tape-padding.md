# Unfolding SLH-DSA padding

`SLHDSA.SHAKE128s.DigestTape.padding` now unfolds to `OracleComp.replicate`.
For a proof that took one recursive step with `rw [DigestTape.padding]`, use
`rw [DigestTape.padding_zero]` at length zero or `rw [DigestTape.padding_succ]`
at length `n + 1`. Use `DigestTape.padding_eq_replicate` to reason about the whole list.
