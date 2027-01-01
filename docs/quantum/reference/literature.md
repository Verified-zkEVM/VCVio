# Definitions and theorems against the literature

Watrous refers to J. Watrous, *The Theory of Quantum Information*, Cambridge University Press,
2018, by printed page; chapters [1](https://cs.uwaterloo.ca/~watrous/TQI/TQI.1.pdf) and
[2](https://cs.uwaterloo.ca/~watrous/TQI/TQI.2.pdf) are on the author's site. Other references give
the PDF page of the version linked.

| Lean | Source | Relation |
|---|---|---|
| `MatrixMap.IsCP`, `MatrixMap.IsTP` | Watrous, (1.124)–(1.125), p. 23 | same definitions |
| `SubState` | Watrous, Definition 2.5, p. 62 | allows trace below one |
| `IsCP` with `IsTP` | Watrous, Definition 2.13, p. 73 | channels |
| `MatrixMap.traceRight` | Watrous, (2.30)–(2.34), p. 68 | two factors |
| `MatrixMap.choi` | Watrous, (2.64)–(2.65), p. 78 | same convention, $J(\Phi)$ |
| `isCP_iff_posSemidef_choi`, `isCP_iff_exists_kraus` | Watrous, Theorem 2.22, p. 82 | same statements |
| `isTP_sum_conj_iff` | Watrous, Theorem 2.26, p. 87 | for Kraus form |
| `IsCP.exists_stinespring_of_isTP` | Watrous, Corollary 2.27, p. 89 | non-minimal environment |
| `SubInstrument`, `outcomeMeasure`, `post` | Watrous, (2.258)–(2.261), p. 112 | allows failure and countably many outcomes |
| `SubInstrument.ofProjective` | Watrous, Proposition 2.40, p. 107 | complete projections are orthogonal |
| `norm_queryState_sub_queryState_le` | Bennett, Bernstein, Brassard, Vazirani, [arXiv quant-ph/9701001](https://arxiv.org/abs/quant-ph/9701001), Theorem 3.3, pp. 7–8 | the hybrid step, for contractions |
| `oracleUnitary`, `qromEvalDist` | Boneh et al., *Random Oracles in a Quantum World*, [arXiv:1008.0931v2](https://arxiv.org/abs/1008.0931v2), §2.1, p. 7 | additive groups in place of XOR |
| `PointerChainPuzzle.LeanSeal.real_le_programmed_add_collision` | leanSeal, §4.4 and §8.3 item 4, and its classical ranked-path programming argument | derived here for the full finite-window raw oracle and arbitrary bounded joint observers; a coupling step toward the quantum theorem left open by the paper, retaining raw mask tails and unconditioned path words |
| `PointerChainPuzzle.LeanSeal.qromDelayAdvantage_quantumWindowScheme_le_of_preprocessing` | leanSeal, §4.4 and §8.3 item 4; Afshar et al., [ePrint 2023/932](https://eprint.iacr.org/2023/932), §5, Lemmas 5.4–5.5; Bennett–Bernstein–Brassard–Vazirani hybrid above | derived here for the exact finite-window raw encoding and structured public puzzles; rank-cutoff quantum recovery with query-bounded preprocessing, unrestricted retained memory and one external collision allowance; the paper leaves its quantum extension open |
| `parallelOracleUnitary`, `batch_oracleQuery`, `qromBatchEvalDist` | Chung, Fehr, Huang, Liao, [arXiv:2010.11658v4](https://arxiv.org/abs/2010.11658v4), §4.4, pp. 12–13 | simultaneous additive queries; variable classical widths and one shared random function |
| (auxiliary-input model, not formalized) | Chung, Guo, Liu, Qian, *Tight Quantum Time-Space Tradeoffs for Function Inversion*, [arXiv:2006.05650v2](https://arxiv.org/abs/2006.05650v2), §3.1, Definition 3.1; Guo, Li, Liu, Zhang, *Unifying Presampling via Concentration Bounds*, [ePrint 2020/1589](https://eprint.iacr.org/2020/1589), Definition 1 | unbounded preprocessing with bounded quantum or classical advice; `QROMDelaySecure` instead bounds preprocessing queries and leaves retained memory unrestricted |
| `Quantum.MaskedChain.recoveryAdvantage_le_root` | Afshar, Chung, Hsieh, Lin, Mahmoody, [ePrint 2023/932](https://eprint.iacr.org/2023/932), §5, Definition 5.1 and Theorem 5.3, p. 24; Lemmas 5.4–5.5, pp. 27–28; root Minkowski and the Bennett–Bernstein–Brassard–Vazirani hybrid above | endpoint recovery in finite abelian groups, retaining the full hidden tuple jointly; the paper's Lemma 5.5 already bounds the endpoint event, and its Theorem 5.3 states full-tuple recovery of order `sqrt(kq³/N)`; accumulating root probabilities before squaring gives order `kq³/N` for `k,q ≥ 1`, with explicit guessing and collision terms and no best-known-bound claim |
| `Quantum.MaskedChain.preprocessedRecoveryAdvantage_le_root`, `preprocessedRecoveryAdvantage_le_root_min` | Afshar et al., §5, with the Bennett–Bernstein–Brassard–Vazirani hybrid above | query-bounded preprocessing extension derived here: round/point common-finisher hybrid and trace-homogeneous conditional online bound, combining online and preprocessing root errors before squaring, with one external collision allowance and the effective preprocessing round budget `min rpre Qpre`; not an auxiliary-input theorem |
| `preimageSearchAdvantage_le_of_isPointBound` | Chung, Fehr, Huang, Liao, [arXiv:2010.11658v4](https://arxiv.org/abs/2010.11658v4), Example 5.18; Zalka, [arXiv:quant-ph/9711070v2](https://arxiv.org/abs/quant-ph/9711070v2), §4 | fixed-target preimage game; direct hybrid and joint-table coupling, with total-point budgets, rather than compressed-oracle transition capacities |
| `plantedPreimageAdvantage_le_of_isPointBound` | Search-calibrated normalization and planted coupling below; Zalka, §4 | secret-input image target; exact joint table/target/secret coupling and sampled-set finding at density `1/M + (1 - 1/M)/N`, with target-dependent adversary families and adaptive round/point budgets |
| `ParallelQROMBits`, `parallelQROMBits_preimageSearch`, `parallelQROMBits_plantedPreimage` | Search-calibrated normalization below | search-calibrated security predicate and corollaries for named games with actual syntactic round and width restrictions |
| `QueryCache.flip`, `instability`, `condFlip` | Chiesa, Manohar, Spooner, [ePrint 2019/834](https://eprint.iacr.org/2019/834), Definitions 5.4, 5.6, 5.11, pp. 23–26 | any answer measure |
| `partitionInstability` | Chiesa, Di, Hu, Zheng, [ePrint 2025/2166](https://eprint.iacr.org/2025/2166), Definition 5.3, p. 31 | any indexed family |
| `instability_cacheHasCollision_le` | CMS19 Lemma 6.11, p. 35; CDHZ Lemma 8.7, p. 56 | the sharper $(t-1)/n$ |
| (motivation only) | CMS19 Lemma 5.10, p. 24; CDHZ Theorem 5.4, p. 31 | not formalized here |

## Search-calibrated security bits

For a named game and its syntactic resource predicate, `ParallelQROMBits advantage IsBound λ`
means that every adversary using at most `D` adaptive rounds of width at most `P` satisfies

$$
\operatorname{advantage}(\mathcal A) \leq \frac{(1+2D\sqrt P)^2}{2^\lambda}.
$$

This is an ideal-query-model normalization, calibrated to parallel search by the hybrid
argument in [Zalka, §4](https://arxiv.org/abs/quant-ph/9711070v2). It supplies no gate-cost
estimate. The resource predicate must be the named game's actual admissibility condition;
an empty adversary class would make any security-bit claim vacuous.

For independent-target inversion into a range of size `N`, the target label at each input
has probability `1/N`. `preimageSearchAdvantage_le_of_isPointBound` therefore gives the
normalization with at most `DP` total points. For secret-input inversion, sample a uniform
function `H` and an independent uniform input `x`, and publish `y = H(x)`. The adversary may
depend on `y` and succeeds by returning any preimage of `y`.

Conditioned on `y`, an equivalent sampling first chooses uniform `x`, fixes `H(x) = y`,
and independently chooses every other table entry uniformly. Thus, for domain size `M`,
the marginal probability that a fixed input is a preimage is exactly

$$
\rho = \frac1M + \frac{1-1/M}{N}.
$$

When `N ≥ 2`, `average_image_eq_plantedTargetPatch` proves the joint sampling equality using
a reference table that avoids `y`. Independent labels select each non-secret cell with
probability `1/N`. The selected cells and the secret cell receive `y`. The sampled-set
finding bound then gives `plantedPreimageAdvantage_le_of_isPointBound`, with the same table
used for queries and verification. When `N = 1`, the density is one and the probability cap
suffices. In both cases the certificate gives `log₂(1/ρ)` bits.
Since `ρ ≤ 1/M + 1/N`, `parallelQROMBits_plantedPreimage_of_le_card` gives `b` whole bits
whenever both cardinalities are at least `2^(b+1)`.

CFHL v4's parallel compressed-oracle analysis gives a separate collision-finding bound
of order `P²D³/N`. VCVio also proves a collision-event bound for coherent oracle ports
under per-port operator inequalities and zero initial potential in
`EmulatedOracle.eventWeight_le_collision_of_port_bounds`. The inversion proofs above
use neither collision result.
