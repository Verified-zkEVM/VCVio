# ML-KEM K-PKE with a sourced public matrix

The Module-LWE hops of the ML-KEM K-PKE are now parametrized by the source of the public matrix.
`MLKEM.sourcedKPKE params ring encoding matrix` is the K-PKE whose public matrix is
`matrix : Pub → TqMatrix params.k params.k`, for a sampleable public value `Pub`. The previous
`MLKEM.idealKPKE` is the instance with `Pub = TqMatrix params.k params.k` and `matrix = id`, so it
keeps the uniform matrix of the ideal K-PKE.

The reduction bodies and the game lemmas of the ideal K-PKE move to the `MLKEM.sourcedKPKE`
namespace, where they hold for every matrix source:

- `MLKEM.idealKPKE.keysReductionChallenge` and `MLKEM.idealKPKE.keysReductionBody` are
  `MLKEM.sourcedKPKE.keysReductionChallenge` and `MLKEM.sourcedKPKE.keysReductionBody`. They take
  `params ring encoding` explicitly and the matrix source `matrix` before `chooseMessages`, whose
  public key is `Pub × encoding.EncodedTHat`.
- `MLKEM.idealKPKE.encReductionBody` is `MLKEM.sourcedKPKE.encReductionBody`, with the public
  value type `Pub` in place of the matrix. It takes `params encoding` explicitly.
- `MLKEM.idealKPKE.evalDist_IND_CPA_OneTime_Game_eq_realExperiment_keysReduction`,
  `MLKEM.idealKPKE.evalDist_randomExperiment_keysReduction_eq_realExperiment_encReduction` and
  `MLKEM.idealKPKE.evalDist_randomExperiment_encReduction_apply_true` are the lemmas of the same
  names in `MLKEM.sourcedKPKE`. They take `params ring encoding` and the matrix source `matrix`
  explicitly, before the adversary.

`MLKEM.idealKPKE.keysReduction`, `MLKEM.idealKPKE.encReduction`,
`MLKEM.idealKPKE.IND_CPA_OneTime_Advantage_le` and `MLKEM.idealKPKE.IND_CPA_Advantage_le_sum` keep
their names and statements; they are the `sourcedKPKE` results at the identity matrix source.

A call of a moved definition passes the identity matrix source:

```lean
-- before
MLKEM.idealKPKE.keysReductionBody ring chooseMessages coin noise distinguish
-- after
MLKEM.sourcedKPKE.keysReductionBody params ring encoding id chooseMessages coin noise distinguish
```
