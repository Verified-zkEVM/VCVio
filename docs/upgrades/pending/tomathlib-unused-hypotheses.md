# Unused hypotheses of three `ToMathlib` lemmas

Three lemmas no longer take hypotheses that their proofs do not need. Drop the matching arguments.

- `ENNReal.one_sub_add_one_sub_mul` no longer assumes `a ≤ 1` and `b ≤ 1`, and `a` and `b` are now
  explicit. Write `ENNReal.one_sub_add_one_sub_mul a b` for
  `ENNReal.one_sub_add_one_sub_mul ha hb`.
- `InformationTheory.rnDeriv_le_of_le_smul` no longer assumes `c ≠ 0` or that `μ` is σ-finite.
  Write `rnDeriv_le_of_le_smul h` for `rnDeriv_le_of_le_smul hc h`.
- `InformationTheory.integrable_toReal_rnDeriv_rpow` no longer assumes `0 ≤ a` or that `μ` is
  σ-finite. Write `integrable_toReal_rnDeriv_rpow a μ ν h` for
  `integrable_toReal_rnDeriv_rpow a ha μ ν h`.

`InformationTheory.renyiMGF_le_of_le_smul` no longer assumes that `μ` is finite. Its callers do not
change.
