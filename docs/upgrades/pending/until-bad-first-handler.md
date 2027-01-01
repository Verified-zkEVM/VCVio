# Identical until bad needs only the first handler to keep bad states bad

The exact identical-until-bad bounds no longer take `h_mono₂`, the hypothesis that the second
handler keeps bad states bad:

- `measureETVDist_simulateQ_run_le_prEvent_bad` and `measureETVDist_simulateQ_run'_le_prEvent_bad`
- `measureETVDist_simulateQ_run'_le_prEvent_bad_of_run_eq` and
  `measureETVDist_simulateQ_run'_le_prEvent_bad_of_evalDistEq`

Drop that argument at each call:

```lean
-- before
measureETVDist_simulateQ_run'_le_prEvent_bad impl₁ impl₂ bad h_agree h_mono₁ h_mono₂ oa s₀
-- after
measureETVDist_simulateQ_run'_le_prEvent_bad impl₁ impl₂ bad h_agree h_mono₁ oa s₀
```

`by_upto bad` leaves two goals where it left three: agreement from good states, and preservation
of bad states by the first handler. Delete the tactic block that closed the third goal.

The equalities `prEvent_simulateQ_run_and_not_bad_eq` and `prEvent_simulateQ_run_bad_eq` still
take both hypotheses.
