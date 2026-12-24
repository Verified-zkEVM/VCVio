# Query charges

Use one charge function `c : spec.Domain → ω` for a structural bound, a simulation and a
writer run. For example, the signing game in
[`SignatureAlg/RomWork.lean`](../../../VCVio/CryptoFoundations/SignatureAlg/RomWork.lean)
prices a hash request at one and a signing request at the maximum number of hashes used
by the signer. The total is `qh + qs * sign`, including repeated requests.

| Existing client code | Update |
|---|---|
| `cm : CostModel spec ω` and `cm.queryCost` | Take `c : spec.Domain → ω` and apply `c` directly |
| `CostModel.mk c` or `⟨c⟩`, as in `costDist p ⟨c⟩` or `WorstCaseCostBound p ⟨c⟩ B` | Pass the charge `c` directly |
| `CostModel.zero` | `fun _ => (0 : ω)` |
| `CostModel.unit` | `fun _ => (1 : ℕ)` |
| `trivial` for a pure `IsQueryBoundP` goal | `exact isQueryBoundP_pure _ _ _` |
| Destructuring an `IsQueryBoundP` proof as a pair | Use `rw [isQueryBoundP_query_bind_iff] at h` before destructuring |
| An `IsQueryBoundP` proof used as an `IsQueryBound` or `IsRollBound` proof, or a proof over the remaining budget | Convert it with `(isQueryBoundP_def _ _ _).1 h` |
| `rw [isQueryBoundP_def]` finds no occurrence because a definition hides the specification | Name it: `(isQueryBoundP_def (spec := …) _ _ _).1 h` for a proof, `.2` for a goal |
| `(AllQueriesSatisfy · _)` as an argument no longer elaborates | Give the specification and the predicate: `(AllQueriesSatisfy (spec := …) · P)` |
| `IsQueryBoundP.simulateQ_run_writerT_of_step` | Import `VCVio.OracleComp.QueryTracking.QueryBound.Weighted` |
| Explicit universe arguments on query bounds and their transfers, lens transport, logging or transcript lemmas | Infer the index and response universes, or give both |

`QueryImpl.withAddCost` is available from `CountingOracle.Core` and remains available from
`WriterCost`. Use `allQueriesSatisfy_query_iff` to test one request, and
`allQueriesSatisfy_iff_isChargeBound` to read `AllQueriesSatisfy` as a budget of zero.

`IsQueryBoundP` now unfolds to a prefix bound with indicator charges. A zero budget permits
any number of uncharged requests. `WorstCaseCostBound` still quantifies only over completed
paths. To recover a prefix bound from it, use `WorstCaseCostBound.toIsChargeBound` with a
progress proof and a canonically ordered cost type. See the
[query tracking guide](../../agents/query-tracking.md) for the rules for shared oracles and
failing calls.
