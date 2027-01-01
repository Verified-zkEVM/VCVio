# GXMSS PRF-derived schemes with an independent public parameter

`GXMSS.PRFDerived.scheme` and `GXMSS.Interval.PRFDerived.scheme` sample the public parameter from
the hash's `seedGen`, independently of the PRF key, and their secret key is `Key × PP`. No PRF
input carries the parameter, and the reductions draw it from `seedGen` themselves.

Removed: `GXMSS.PRFDerived.Query.publicSeed`, `GXMSS.Interval.PRFDerived.Query.publicSeed`,
`GXMSS.PRFDerived.Interpretation.publicParameter`, `GXMSS.PRFDerived.publicSeed`,
`GXMSS.Interval.PRFDerived.publicSeed`, `GXMSS.PRFDerived.Unforgeability.PublicSeedSamplingLaw`,
and in `GXMSS.Interval.PRFDerived.Unforgeability`, `PublicSeedSamplingLaw`, `publicSeedQuery` and
`publicSeedQuery_bound`.

Changed statements:

- `GXMSS.PRFDerived.Query`, `Evaluator` and `Interpretation`, and their interval counterparts, lose
  the type parameter `PP`: `Query M h v`, `Evaluator Key M Response h v`,
  `Interpretation H R Response`. The inputs are `.start epoch chain`,
  `.retry epoch message attempt` and, on the interval, `.filler level index`.
- `starts`, `fillers`, `retryCoordinates`, `retryRandomizers` (with `_length`, `_eq_map`, `_get`),
  `starts_full`, and in `GXMSS.Interval.PRFDerived.Unforgeability`, `startQuery`, `startQueries`,
  `fillerQuery`, `fillerQueries`, `retryQueries` and their `_bound`, `_real` and `_full` lemmas
  lose their parameter argument.
- `keys`, `transientCore` and `run` take the parameter after the key, as do `keys_snd`,
  `keys_fst_transientCore`, `run_zero`, `run_of_not_isActive`, `verify_of_run_output`,
  `keys_full` and `run_full`; `keys hash … key pp` has secret key `(key, pp)`. `sign` and
  `sign_of_not_isActive` take the secret key `sk : Key × PP`, and `oracleSign_real` concludes at
  `sign … (key, pp)`.
- `keyMaterialQueries I p` returns the chain starts and the fillers (`keyMaterialQueries_real`
  follows), and `oracleScheme` draws the parameter from `seedGen` before it. `keyMaterialQueryCount
  I v` is `activeEpochCount I * v + Fintype.card (Subtree.FrontierNode I)`,
  `functionQueryCount_full` states `2 ^ h * v + min qs (2 ^ h) * K`, and
  `GXMSS.PRFDerived.Unforgeability.functionQueryCount h v qs budget` is
  `2 ^ h * v + min qs (2 ^ h) * budget`: the parameter query is not counted.
- The idealization and security theorems of both schemes (`ideal_interaction_correspondence*`,
  `ideal_adaptive_strong_correspondence*`, `adaptive_strong_additive_bound*`,
  `strong_unforgeability_*_bound*`, `fullRangeStrongReductionBound*`) lose the hypothesis
  `PublicSeedSamplingLaw`. The freshness hypothesis of `ideal_fixed_interaction_correspondence`
  is stated at `.retry ep msg attempt`.
- `GXMSS.PRFDerived.Unforgeability.projectQuery` sends a filler input to `.retry 0 default 0`, an
  input the full-range program never queries (`fullRange_interaction_complete`). It takes
  `[Inhabited M]`, and so do the declarations that depend on it. In
  `GXMSS.PRFDerived.Unforgeability` these are `fullRange_interaction_complete`,
  `adaptiveInteraction`, `adaptiveInteraction_fullRange`, `randgenPRFReduction`,
  `randgenPRFReduction_fullRange`, `randgenPRFReduction_project`,
  `randgenPRFReduction_ideal_fullRange`, `scheme_fullRange`, `randgenPRFReduction_real_strong`,
  `randgenPRFReduction_advantage_fullRange`, `randgenPRFReduction_functionQuery_bound`,
  `randgenPRFReduction_fullRange_projection`, `randgenPRFReduction_advantage_fullRange_projection`,
  `IdealInteractionCorrespondence`, `ideal_interaction_correspondence`,
  `ideal_adaptive_strong_correspondence`, `adaptive_strong_additive_bound`,
  `strongUnforgeabilityBound`, `powerOfTwoStrongUnforgeabilityBound`,
  `strong_unforgeability_reduction_bound`, `strong_unforgeability_power_of_two_reduction_bound`,
  their `_of_two_codewords` forms and `strong_unforgeability_combined_chain_bound`; in
  `GXMSS.Interval.PRFDerived.Unforgeability`, `fullRangeRealCorrespondence`,
  `fullRangeIdealCorrespondence` and `fullRangeDisplayedBound`.

Drop the `PublicSeedSamplingLaw` argument, the `publicParameter` field of an interpretation and the
`.publicSeed` case of an evaluator, and remove the parameter from the inputs. For example, replace

```lean
GXMSS.PRFDerived.Unforgeability.strong_unforgeability_reduction_bound
  hash enc prf p K qs hv hw hnonmax adv hqueries hseed hstart hretry
```

with

```lean
GXMSS.PRFDerived.Unforgeability.strong_unforgeability_reduction_bound
  hash enc prf p K qs hv hw hnonmax adv hqueries hstart hretry
```

and `GXMSS.PRFDerived.run hash enc evaluate p K key epoch message` with
`GXMSS.PRFDerived.run hash enc evaluate p K key pp epoch message`. A caller generic in the message
type `M` adds `[Inhabited M]` where it uses one of the declarations listed above.
