# SHAKE-128s serial reference bound

The linear verifier contribution in `CanonicalOverlay.Serial.referenceTerm q s` is
`2 * Bridge.verifierCap / 2^128`. At SHAKE-128s parameters its numerator is
7,648. The separate signing-alias and key-naming contribution is `(s + 1) / 2^128`.
The original target-read estimate bounded the cross term by `2 √Ψ`
for the final potential `Ψ = potentialTerm q`.

For the subsequent refinement, see the
[serial verifier cross term](serial-reference-cross-term.md).
