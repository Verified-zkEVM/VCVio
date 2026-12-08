# GXMSS interval epochs and chain starts

Change the prefix from `GXMSS.Interval.PRFDerived.` to `GXMSS.Interval.` for
`activeEpoch`, `activeEpoch_isActive`, `activeEpoch_injective`, `extendStarts`,
`extendStarts_activeEpoch`, `restrictStarts`, `extendStarts_restrictStarts_active`,
`endpoints_eq_of_active_starts_eq`, `publicKey_eq_of_active_starts_eq`, and
`signatureOfWord_eq_of_active_starts_eq`.

Import `HashSig.GXMSS.Interval.Scheme` for the full set, or
`HashSig.GXMSS.Interval.Merkle.Basic` for the three epoch declarations.
