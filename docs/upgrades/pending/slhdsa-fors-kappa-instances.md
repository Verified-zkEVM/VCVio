# SHAKE-128s FORS coverage: use the `κ` lemmas at `κ = 1`

Three `κ = 1` lemmas of the SHAKE-128s quantum FORS proof are removed. Each is the instance
`κ = 1` of a lemma about the `κ`-concave score `AdaptiveFors.kappaScore`:

- `SLHDSA.SHAKE128s.AdaptiveFors.coverageScore_le_two_mul u`: use
  `kappaScore_le_mul zero_le_one u` and rewrite with `kappaScore_one_left` and `one_add_one_eq_two`.
- `SLHDSA.SHAKE128s.CanonicalOverlay.liveBudget_init_le scope r n cap ρ`: use
  `kappaLiveBudget_init_le ⟨one_pos, le_rfl⟩ scope r n cap ρ` and rewrite with
  `kappaLiveBudget_one`, `kappaLiveRate_one` and `kappaLiveEnvelope_one`.
- `SLHDSA.SHAKE128s.CanonicalOverlay.terminalCoverageCall_le_liveBudget setup scope r n c served
  forge log ρ total cap live track inside`: use
  `terminalCoverageCall_le_kappaLiveBudget ⟨one_pos, le_rfl⟩` with the same arguments and rewrite
  with `kappaLiveBudget_one` and `kappaLiveRate_one`.

For example, replace `liveBudget_init_le scope q s hs ρ` with

```lean
by simpa only [kappaLiveBudget_one, kappaLiveRate_one, kappaLiveEnvelope_one] using
  kappaLiveBudget_init_le ⟨one_pos, le_rfl⟩ scope q s hs ρ
```
