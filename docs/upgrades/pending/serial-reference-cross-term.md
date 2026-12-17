# SHAKE-128s serial verifier cross term

The arguments of `CanonicalOverlay.Serial.referenceTerm q s` are unchanged.
The verifier hit and target reads still contribute `2 * Bridge.verifierCap / 2^128`.
The signing allowance remains `(s + 1) / 2^128`.

## Updating an expanded bound

A proof by `rfl` of the following expansion no longer closes.

```lean
(2 * (Bridge.verifierCap : ℝ)) / 2 ^ 128 + ((s : ℝ) + 1) / 2 ^ 128 +
  potentialTerm q + 2 * √(potentialTerm q)
```

Use the smaller coefficient on the last term. The target-read amplitude
is at most `63 / 2^64` because the verifier reads at most 3824 cells
and `3824 ≤ 63^2`. The new expansion is

```lean
(2 * (Bridge.verifierCap : ℝ)) / 2 ^ 128 + ((s : ℝ) + 1) / 2 ^ 128 +
  potentialTerm q + 2 * (63 / 2 ^ 64) * √(potentialTerm q)
```

Rewriting with `Bridge.verifierCap_eq` after unfolding still works.
The [public API test](../../../HashSigTest/ModuleAPI/QuantumStrongUnforgeabilitySerial.lean)
checks the following example in the serial namespace.

```lean
example (q s : ℕ) : referenceTerm q s =
    (2 * (3824 : ℝ)) / 2 ^ 128 + ((s : ℝ) + 1) / 2 ^ 128 +
      potentialTerm q + 2 * (63 / 2 ^ 64) * √(potentialTerm q) := by
  rw [referenceTerm, Bridge.verifierCap_eq, Nat.cast_ofNat]
```

Use `sq_rpow_add_le_verifier` for the sharper cross term.
The coarser `sq_rpow_add_le_referenceTerm` retains its original statement.
The hypotheses of `slhDsa_qrom_sufCma_serial_le` are unchanged.
