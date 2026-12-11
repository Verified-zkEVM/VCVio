# The body of `prEvent` is hidden

PolyFun no longer exposes the body of `prEvent` (Verified-zkEVM/PolyFun#656). In an importing
module, `Pr{let x ← mx}[p x]` no longer unfolds by `rfl`, `change`, `unfold prEvent` or
`simp [prEvent]`. Rewrite with its equations instead:

- `prEvent_def` states `prEvent mx = evalDist mx {True}`. Its reverse, `evalDist_singleton_true`,
  is a `simp` lemma.
- `prEvent_eq_evalDist_map` states the same for an event `p <$> mx`.
- `prEvent_eq_evalDist` and `prEvent_eq_evalDist_singleton` give the mass of a measurable set or
  of one output.

For example, replace `show evalDist _ {True} = _` or `unfold prEvent` with `rw [prEvent_def]`.

`signAttemptAbortProbability_eq_prEvent` is no longer a `simp` lemma, because `simp` now derives
it through `evalDist_singleton_true`. A proof that needs the rewrite can name it:
`rw [signAttemptAbortProbability_eq_prEvent]`.
