# Total and per-index query budgets

`IsTotalQueryBound` and `IsPerIndexQueryBound` now unfold to `IsChargeBound`. The total
charge is `fun _ => (1 : ℕ)`. The per-index charge is `QueryCount.single`. Predicate bounds
already use indicator charges. All three count issued requests, including unanswered ones.

| Proof step | Total budget | Per-index budget |
|---|---|---|
| Close a pure goal formerly solved by `trivial` | `isTotalQueryBound_pure _ _` | `isPerIndexQueryBound_pure _ _` |
| Split a query and its continuation | `isTotalQueryBound_query_bind_iff` | `isPerIndexQueryBound_query_bind_iff` |
| Ignore a map on the output | `isTotalQueryBound_map_iff` | `isPerIndexQueryBound_map_iff` |
| Use an equality `f <$> p = q` | `isTotalQueryBound_iff_of_map_eq` | `isPerIndexQueryBound_iff_of_map_eq` |
| Use remaining-budget rules for `IsQueryBound` | `isTotalQueryBound_def` | `isPerIndexQueryBound_def` |

For example, replace `unfold IsTotalQueryBound at h` with
`rw [isTotalQueryBound_def] at h` when the next step uses a remaining budget.
For a PolyFun lemma about `IsRollBound`, use `isTotalQueryBound_iff_isRollBound` or
`isPerIndexQueryBound_iff_isRollBound`.

`countingOracle.mem_simulate_zero_iff_path` identifies the output and vector of counts of
a completed path. A program with an unanswered request can have no completed paths, so
inferring a prefix bound from completed counts still requires inhabited response types.
