# Upgrading a downstream project

## From v4.36.0 to v4.37.0

Move the Lean toolchain and VCVio pin to v4.37.0 together. Align any direct Mathlib, PolyFun and Verso pins with that toolchain, refresh the Lake manifest and build the first failing proof module. The [v4.37.0 notes](v4.37.0.md) list every import and declaration change. Most proofs that break do so for one of these reasons:

- `Std.WP.wp` no longer unfolds by definition. Rewrite with its value equations. [Lean, Mathlib and PolyFun](v4.37.0.md#lean-mathlib-and-polyfun)
- The body of `prEvent` is hidden. Rewrite with `prEvent_def`. [Event probabilities](v4.37.0.md#the-body-of-prevent-is-hidden)
- `vcstep` applies one core `@[spec]` rule, so a goal may take several. [Program-logic steps](v4.37.0.md#vcstep-as-one-step-of-core-vcgen)
- Facts about membership in `support` follow from its public lemmas, because the underlying return predicate is inductive. [PolyFun repin](https://github.com/Verified-zkEVM/VCVio/pull/1204)
- Polynomial time is stated through PolyFun's polynomial runs. [Replacements](v4.37.0.md#polynomial-runs-for-computational-complexity)

## From v4.35.0 to v4.36.0

Move the Lean toolchain and VCVio pin to v4.36.0 together. Align any direct Mathlib and Verso pins with that toolchain, refresh the Lake manifest and build the first failing proof module.

- Replace uses of VCVio’s exhaustive `vcgen` tactic with `pvcgen`. Lean core supplies its own `vcgen`.
- Review statistical-distance lemmas by their definition. VCVio's supremum over events has different normalization from Mathlib's total variation. A blanket text replacement can change a theorem. [Probability migration guide](../agents/probability-migration.md)
- Replace removed measure-semantics forwarding imports with the PolyFun, ToCslib and Mathlib modules in the migration guide. Clients of the retired Std.Do bridges should use the native WP interface. [v4.36.0 import and declaration lookup](v4.36.0.md)

## Earlier upgrades

The first tagged snapshot is v4.18.0. Each row compares the two named Git trees, including patch and release-candidate snapshots. Import counts cover removed or moved modules. Declaration counts cover distinct named source spellings that disappear across the listed library trees. The lookup omits anonymous instances, generated declarations and names that still occur in another namespace. An upstreamed declaration can still be available through an import.

| From | To | Changed import paths | Disappearing spellings |
|---|---|---:|---:|
| v4.18.0 | [v4.18.0-update-04-24-25](v4.18.0-update-04-24-25.md) | 1 | 0 |
| v4.18.0-update-04-24-25 | [v4.19.0](v4.19.0.md) | 0 | 2 |
| v4.19.0 | [v4.20.0](v4.20.0.md) | 0 | 0 |
| v4.20.0 | [v4.21.0-rc3](v4.21.0-rc3.md) | 0 | 2 |
| v4.21.0-rc3 | [v4.22.0-rc2](v4.22.0-rc2.md) | 0 | 0 |
| v4.22.0-rc2 | [v4.22.0](v4.22.0.md) | 2 | 41 |
| v4.22.0 | [v4.23.0](v4.23.0.md) | 8 | 2 |
| v4.23.0 | [v4.24.0-rc1](v4.24.0-rc1.md) | 0 | 0 |
| v4.24.0-rc1 | [v4.26.0](v4.26.0.md) | 15 | 593 |
| v4.26.0 | [v4.27.0](v4.27.0.md) | 0 | 1 |
| v4.27.0 | [v4.28.0](v4.28.0.md) | 0 | 0 |
| v4.28.0 | [v4.29.0](v4.29.0.md) | 13 | 70 |
| v4.29.0 | [v4.30.0](v4.30.0.md) | 36 | 440 |
| v4.30.0 | [v4.31.0](v4.31.0.md) | 0 | 2 |
| v4.31.0 | [v4.32.0](v4.32.0.md) | 1 | 56 |
| v4.32.0 | [v4.32.2](v4.32.2.md) | 14 | 10 |
| v4.32.2 | [v4.33.0](v4.33.0.md) | 0 | 14 |
| v4.33.0 | [v4.33.1](v4.33.1.md) | 0 | 9 |
| v4.33.1 | [v4.34.0](v4.34.0.md) | 20 | 344 |
| v4.34.0 | [v4.35.0](v4.35.0.md) | 55 | 1522 |
| v4.35.0 | [v4.36.0](v4.36.0.md) | 97 | 1381 |
| v4.36.0 | [v4.37.0](v4.37.0.md) | 148 | 1425 |
