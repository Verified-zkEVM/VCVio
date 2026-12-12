# SHAKE-128s verifier query budget

`Bridge.verifierCap` now computes the checksum-sensitive bound on the FIPS 205
verifier. `Bridge.verifierCap_eq` evaluates it to 3824. The classical gate-cost
proof and the quantum structural and hidden-read bounds use this allowance.
In literal applications of `slhDsa_qrom_sufCma_le` and its closed forms, use 3824
for the final-verifier terms. The older classical wire corollaries with a 3929-call
allowance still follow by monotonicity.
