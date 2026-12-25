# BLS coefficients without the `isEmpty` guard

The left-hand sides of `BLS.Generic.extractionProgram_toAlgebraic` and
`BLS.Generic.explainProgram_transcript_view` read the adversary's first coefficient vector as
`(a.1.coefficients false).headD []`. They were
`if (a.1.value.groups false).isEmpty then [] else (a.1.coefficients false).headD []`. Their
right-hand sides and hypotheses are unchanged. `BLS.goodReduction` and `BLS.badReduction` evaluate
the private BLS `coefficients`, which changed in the same way. The two forms differ only when
`a.1.value.groups false` is empty and `a.1.coefficients false` is not, so only on outputs that are
not valid. Every output of an algebraic adversary's run is valid, so the two reductions compute the
same values on every run that the BLS security theorems measure. For a valid output,
`Explained.evaluate_headD` gives the evaluation directly.

A proof that states the left-hand side of `explainProgram_transcript_view` writes the new term:

```lean
-- before
(fun a => (a.1.value.data,
  (if (a.1.value.groups false).isEmpty then []
    else (a.1.coefficients false).headD []), a.2)) <$> _
-- after
(fun a => (a.1.value.data, (a.1.coefficients false).headD [], a.2)) <$> _
```

The left-hand side of `extractionProgram_toAlgebraic` evaluates `(a.1.coefficients false).headD []`
in place of the guarded list in the same way. A caller that keeps the guarded form for one valid
output `out`, with `h : out.Valid inputs`, rewrites it to the new one:

```lean
have hc : (if (out.value.groups false).isEmpty then [] else (out.coefficients false).headD []) =
    (out.coefficients false).headD [] := by
  split_ifs with he
  · have h0 : out.coefficients false = [] := by
      simpa [List.isEmpty_iff.mp he] using h false
    simp [h0]
  · rfl
```
