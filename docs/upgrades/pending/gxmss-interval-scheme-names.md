# GXMSS interval scheme names

The interval scheme's declarations in `GXMSS.Interval` take names of their own, so they no longer
share the names of the complete scheme's declarations in `GXMSS`:

- `keys` → `intervalKeys`, `keygen` → `intervalKeygen`, `sign` → `intervalSign`,
  `scheme` → `intervalScheme`, `SecretKey` → `IntervalSecretKey`, `Consistent` →
  `IntervalConsistent`;
- `keys_eq` → `intervalKeys_eq`, `keys_full` → `intervalKeys_full`, `keygen_full` →
  `intervalKeygen_full`, `sign_full` → `intervalSign_full`, `sign_not_isActive` →
  `intervalSign_not_isActive`, `consistent_keys` → `intervalConsistent_intervalKeys`,
  `consistent_of_mem_support_keygen` → `intervalConsistent_of_mem_support_intervalKeygen`.

Replace `GXMSS.Interval.scheme hash enc K I` with `GXMSS.Interval.intervalScheme hash enc K I`, and
likewise for the other names. Inside `namespace GXMSS.Interval` and its sub-namespaces, the bare
names `keys`, `keygen`, `sign`, `scheme`, `SecretKey` and `Consistent` now resolve to the complete
scheme's `GXMSS.keys`, …, `GXMSS.Consistent`. The exceptions are `keys`, `sign` and `scheme`
inside `GXMSS.Interval.PRFDerived`, which declares its own.
