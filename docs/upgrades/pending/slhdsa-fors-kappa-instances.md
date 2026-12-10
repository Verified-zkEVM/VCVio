# SHAKE-128s FORS coverage: use the `κ` lemmas at `κ = 1`

The SHAKE-128s quantum FORS proof scores coverage with the `κ`-concave score
`AdaptiveFors.kappaScore κ u = (1 + κ) u - κ u²`, whose instance `κ = 1` is `coverageScore`.
The separate `κ = 1` lemmas below are removed. Apply the listed lemma at `κ = 1` and rewrite with
the bridge lemmas `kappaScore_one_left`, `kappaReserve_one`, `scaledKappaScore_one_left`,
`kappaDatabaseScore_one`, `kappaDatabaseScoreFactor_one`, `kappaLiveBudget_one`,
`kappaLiveRate_one` and `kappaLiveEnvelope_one` as needed. The listed lemmas take their
concavity hypothesis in one of four forms:

- `κ ∈ Set.Ioc 0 1`, discharged by `⟨one_pos, le_rfl⟩`: `scaledKappaScore_read_le`,
  `meanCandidatePotential_scaledKappa_read_le`, `unionKappaScore_sign_read_le`, and every
  `CanonicalOverlay` lemma below except `kappaLiveValue_local_le`, `kappaLiveValue_relabel_le`,
  `rpow_inv_two_kappaTerminalCoverageCall_le` and
  `rpow_inv_two_kappaDatabaseScorePotential_coveragePort_direct_le`;
- `κ ∈ Set.Icc 0 1`, discharged by `⟨zero_le_one, le_rfl⟩`: the other `unionKappaScore_*` lemmas
  and every `rpow_inv_two_kappa*` lemma, in both namespaces;
- `0 ≤ κ`, discharged by `zero_le_one`: `kappaScore_le_mul`;
- no hypothesis, with `(κ := 1)`: `kappaLiveValue_local_le` and `kappaLiveValue_relabel_le`.

The removed `unionScore_query_mean_le`, `unionScore_phaseOracle_mean_le`,
`unionScore_compressedOracle_mean_le` and the four `rpow_inv_two_databaseScorePotential_*`
lemmas state the rate `12`; the `κ` lemmas state `6 * (1 + κ)`, so also rewrite with
`show (6 : ℝ) * (1 + 1) = 12 by norm_num`. `unionProbability_of_covered` is not a `κ` lemma: it
states `unionProbability … = 1`, and the removed `unionScore_of_covered` follows from it by
`norm_num [coverageScore]`.

In `SLHDSA.SHAKE128s.AdaptiveFors`:

| Removed | Use |
|---|---|
| `coverageScore_le_two_mul` | `kappaScore_le_mul zero_le_one` |
| `scaledCoverageScore_read_le` | `scaledKappaScore_read_le` |
| `meanCandidatePotential_scaled_read_le` | `meanCandidatePotential_scaledKappa_read_le` |
| `unionScore_of_covered` | `unionProbability_of_covered` |
| `unionScore_insert` | `unionKappaScore_insert` |
| `unionScore_sign_read_le` | `unionKappaScore_sign_read_le` |
| `unionScore_query_mean_le` | `unionKappaScore_query_mean_le` |
| `unionScore_phaseOracle_mean_le` | `unionKappaScore_phaseOracle_mean_le` |
| `unionScore_compressedOracle_mean_le` | `unionKappaScore_compressedOracle_mean_le` |
| `unionScore_terminal_read_mean_le` | `unionKappaScore_terminal_read_mean_le` |
| `rpow_inv_two_databaseScorePotential_compressedQuery_le` | `rpow_inv_two_kappaDatabaseScorePotential_compressedQuery_le` |
| `rpow_inv_two_databaseScorePotential_queryStep_le` | `rpow_inv_two_kappaDatabaseScorePotential_queryStep_le` |
| `rpow_inv_two_databaseScorePotential_overlayCall_le` | `rpow_inv_two_kappaDatabaseScorePotential_overlayCall_le` |
| `rpow_inv_two_terminalWeight_le` | `rpow_inv_two_kappaTerminalWeight_le` |

In `SLHDSA.SHAKE128s.CanonicalOverlay`:

| Removed | Use |
|---|---|
| `liveBudget_init_le` | `kappaLiveBudget_init_le` |
| `liveScore_le_primary` | `kappaLiveScore_le_primary` |
| `liveMean_trace_le_auxiliary` | `kappaLiveMean_trace_le_auxiliary` |
| `liveValue_local_le` | `kappaLiveValue_local_le` |
| `liveValue_direct_le` | `kappaLiveValue_direct_le` |
| `liveValue_relabel_le` | `kappaLiveValue_relabel_le` |
| `liveValue_fresh_le` | `kappaLiveValue_fresh_le` |
| `terminalCoverageCall_le_liveBudget` | `terminalCoverageCall_le_kappaLiveBudget` |
| `rpow_inv_two_terminalCoverageCall_le` | `rpow_inv_two_kappaTerminalCoverageCall_le` |
| `rpow_inv_two_databaseScorePotential_coveragePort_direct_le` | `rpow_inv_two_kappaDatabaseScorePotential_coveragePort_direct_le` |

For example, replace `liveBudget_init_le scope q s hs ρ` with

```lean
by simpa only [kappaLiveBudget_one, kappaLiveRate_one, kappaLiveEnvelope_one] using
  kappaLiveBudget_init_le ⟨one_pos, le_rfl⟩ scope q s hs ρ
```

and `coverageScore_le_two_mul u` with

```lean
by simpa [kappaScore_one_left, one_add_one_eq_two] using kappaScore_le_mul zero_le_one u
```
