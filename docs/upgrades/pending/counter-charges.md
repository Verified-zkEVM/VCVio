# Total and per-index query budgets

`IsTotalQueryBound` and `IsPerIndexQueryBound` now unfold to `IsChargeBound`. The total
charge is `fun _ => (1 : ℕ)`. The per-index charge is `QueryCount.single`. Predicate bounds
already use indicator charges. All three count issued requests, including unanswered ones.
`IsPerIndexQueryBound` is a definition, no longer an abbreviation, so lemmas about
`IsQueryBound` do not apply to it directly.

A bare `simp` or `grind` uses the lemmas for a return, a query, a query with its continuation
and a map. In the names below, replace `Total` by `PerIndex` for a per-index budget.

| Existing client code | Update |
|---|---|
| `trivial` on the budget of a return | `simp`, or `isTotalQueryBound_pure _ _` |
| `⟨h, fun _ => trivial⟩` on the budget of a single query | `simp`, or `(isTotalQueryBound_query_iff _ _).2 h` |
| `h.1`, `h.2` or `⟨_, _⟩` on the budget of a query and its continuation | Rewrite with `isTotalQueryBound_query_bind_iff` first |
| `isQueryBound_map_iff _ _ _ _ _` | `isTotalQueryBound_map_iff _ _ _` |
| `isQueryBound_iff_of_map_eq h _ _` | `isTotalQueryBound_iff_of_map_eq h`, with no further arguments |
| `isQueryBound_query_iff t n _ _` | `isTotalQueryBound_query_iff t n` |
| `simp [IsTotalQueryBound]` | `simp` |
| `unfold IsTotalQueryBound at h`, or a proof used as an `IsQueryBound` proof | `rw [isTotalQueryBound_def] at h`, or `(isTotalQueryBound_def _ _).1 h` |
| A proof passed to a PolyFun lemma about `IsRollBound` | Convert it with `isTotalQueryBound_iff_isRollBound` |

Without the rewrite, `h.1` on a query and its continuation is `0 + 1 ≤ n`, and `h.2` bounds the
continuation by `n` with one unit already spent. After it, they are `0 < n` and a bound of
`n - 1`.

These theorems no longer take `[Finite ι]`. Only a call that passes instances by position, with
`@`, needs an edit:

* `isTotalQueryBound_replicate_iff`, `isQueryBoundP_replicate_iff` and their `replicateTR`
  versions;
* `IsTotalQueryBound.residual_of_mem_support_run_simulateQ_le_cost`, whose handler may now
  target another oracle interface than the program's.

`isTotalQueryBound_ofFnM` bounds `Vector.ofFnM` by the sum of the budgets of its components.
A downstream copy with this name in the namespace `OracleComp` has to go.

`countingOracle.mem_support_simulate_zero_iff_path` identifies the output and vector of counts
of a completed path. A program with an unanswered request can have no completed paths, so
inferring a prefix bound from completed counts still requires inhabited response types.
