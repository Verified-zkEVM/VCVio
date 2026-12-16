# Proximity coefficients without the `isEmpty` guard

`Proximity.AGM.coefficients out` was
`if (out.value.groups false).isEmpty then [] else (out.coefficients false).headD []` and is now
`(out.coefficients false).headD []`. Its name and type are unchanged. The two bodies differ only
when `out.value.groups false` is empty and `out.coefficients false` is not, so only on outputs that
are not valid. For a valid output, `Explained.evaluate_headD` gives the evaluation directly. A
proof that unfolded the guard with `split_ifs` or `List.isEmpty_iff` drops that step:

```lean
-- before
have hc : coefficients out = (out.coefficients false).headD [] := by
  unfold coefficients
  split_ifs with he
  · have h0 : out.coefficients false = [] := by
      simpa [List.isEmpty_iff.mp he] using h false
    simp [h0]
  · rfl
have hv := Explained.evaluate_headD out inputs h false
rw [← hc] at hv
-- after
have hv := Explained.evaluate_headD out inputs h false
change evaluate (coefficients out) (inputs false) = (out.value.groups false).headD 0 at hv
```

A `simp` call that unfolds `Proximity.AGM.coefficients` no longer needs the lemmas that evaluated
the guard, such as `List.isEmpty_iff` or the definition of the output's group lists, and reports
them as unused arguments: remove them.
