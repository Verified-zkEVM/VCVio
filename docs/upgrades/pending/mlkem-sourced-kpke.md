# ML-KEM K-PKE with a sourced public matrix

The Module-LWE hops of the ML-KEM K-PKE are now parametrized by the source of the public matrix.
`MLKEM.sourcedKPKE params ring encoding matrix` is the K-PKE whose public matrix is
`matrix : Pub → TqMatrix params.k params.k`, for a sampleable public value `Pub`. The previous
`MLKEM.idealKPKE` is the instance with `Pub = TqMatrix params.k params.k` and `matrix = id`, so it
keeps the uniform matrix of the ideal K-PKE.

The reduction definitions take the matrix source as an explicit argument before the adversary:

- `MLKEM.sourcedKPKE.keysReduction`, `MLKEM.sourcedKPKE.encReduction`
- `MLKEM.sourcedKPKE.keysReductionBody`, `MLKEM.sourcedKPKE.encReductionBody`
- `MLKEM.sourcedKPKE.keysReductionChallenge`

The one-time and summed IND-CPA bounds are stated for every matrix source:

- `MLKEM.sourcedKPKE.IND_CPA_OneTime_Advantage_le`
- `MLKEM.sourcedKPKE.IND_CPA_Advantage_le_sum`

Code that used the ideal K-PKE reductions passes the identity matrix source explicitly:

```lean
-- before
MLKEM.idealKPKE.keysReduction params ring encoding adv
-- after
MLKEM.sourcedKPKE.keysReduction params ring encoding id adv
```
