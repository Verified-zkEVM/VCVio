# SHAKE-128s serial reference bound

The verifier contribution in `CanonicalOverlay.Serial.referenceTerm q s` is
`2 * Bridge.verifierCap / 2^128`. At SHAKE-128s parameters its numerator is
7,648. The separate signing-alias and key-naming contribution is `(s + 1) / 2^128`.
