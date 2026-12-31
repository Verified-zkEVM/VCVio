# Rewriting quantitative weakest preconditions

The equations below now take a final explicit `epost : EStack⟨⟩`. They rewrite
`Std.WP.wp oa post epost` even after `simp` changes `Lean.Order.bot` to `PUnit.unit`.
The `OracleComp.ProgramLogic.wp` and `Triple` abbreviations still use `Lean.Order.bot`.

- On an abbreviated goal, replace `rw [wp_bind]` with `simp only [wp_bind]`. For a single
  rewrite, use `unfold wp` before `rw [wp_bind]`. The same applies to `grw`.
- After `simp only [wp_bind]`, the result already uses `Std.WP.wp`. Drop any later
  `unfold wp` that only targeted that occurrence.
- In a proof term, replace `wp_bind oa ob post` with `wp_bind oa ob post _` when the goal
  determines the exception postcondition. Pass `Lean.Order.bot` explicitly to specialize it.

The affected names in `OracleComp.ProgramLogic` keep their namespaces and attributes.

| Equations | Names |
|---|---|
| Program structure | `wp_pure`, `wp_bind`, `wp_map`, `wp_ite`, `wp_dite` |
| Iteration | `wp_replicate_zero`, `wp_replicate_succ`, `wp_list_mapM_nil`, `wp_list_mapM_cons`, `wp_list_foldlM_nil`, `wp_list_foldlM_cons` |
| Payoffs | `wp_const`, `wp_add`, `wp_const_mul`, `wp_mul_const`, `wp_finsetSum`, `wp_ite_zero` |
| Evaluation | `wp_eq_wpFold`, `wp_eq_lintegral`, `wp_eq_lintegral_map`, `wp_eq_sum_finSupport`, `wp_eq_tsum` |
| Queries | `wp_query`, `wp_liftM_query`, `wp_HasQuery_query`, `wp_query_uniform` |
| Sampling | `wp_uniformSample`, `wp_uniformSample_comp_of_bijective`, `wp_uniformSample_equiv` |
| Simulation | `wp_simulateQ`, `wp_simulateQ_run`, `wp_simulateQ_of_evalDistEq`, `wp_simulateQ_eq`, `wp_simulateQ_run'_eq` |
| Lifting | `wp_liftComp_of_evalDistEq`, `wp_liftComp` |

`OracleComp.Lower.wp_uniformSample_eq_tsum` already took `epost`. It now requires that
argument in proof terms. Use `wp_uniformSample_eq_tsum β post Lean.Order.bot` for the old
default. In `simp only [wp_uniformSample_eq_tsum β post]`, the rule now matches any `epost`.
