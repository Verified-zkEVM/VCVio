# Gate G1: FORS live score through a width-k batch and an honest signing read

No toy instance violates the uniform batch law G(k)² ≤ 6(1+κ)·μ·k, which is the serial
per-call constant times k. The largest sharp ratio found is 0.977, at width 1, and 0.932 and 0.890 at
widths 2 and 3. A pen-and-paper argument, checked step by step below on toy instances, gives that law with
C_b = 1 for a bare compressed batch. For a bare compressed batch, the argument gives
c_F(batch) = c_F(serial) = 0.113, against the gate's 0.871 (7.7× headroom). The transfer to the
projected signing game is open ([review.md](review.md), §4–5). Nothing here is checked in Lean.

The computations ran on 2026-12-09 with `uv run --no-project --with numpy --with scipy python -I
<script>`, under `nice -n 10` with BLAS capped at 1–2 threads. [README.md](README.md) lists the
stored scripts and outputs, the commands, and the files named below that are not stored.

Lean names below refer to the declarations in PR #1499 (head 80a02451f), which builds on #1469.
Names defined only in those PRs are not on main.

## 1. Summary

- **Mechanism.** The κ-score of the live union probability is *exactly* a nonnegative mixture of
  1-local projectors: κScore(u) = (1−κ)·E_ω P_ω + κ·E_{ω,ω'}(P_ω ∨ P_ω'), where ω is the
  remaining honest disclosures. For 1-local projectors, a product of phase cells adds per-slot
  capacities in quadrature (CFHL disjointification), and each slot's capacity is at most 6β. This
  gives √Λ' ≤ √Λ + √(6(1+κ)·μ·k·t), with no k² cross terms and no loss to occupancy, provided the
  harmonic budget counts points, not rounds ([review.md](review.md), gap B2). §4 has the steps;
  every step is checked numerically on toy instances.
- **Worst case over arbitrary incoming states.** The search covers entangled slots, repeated
  addresses, superposed or entangled controls and a workspace. Controls and repeated addresses
  never help: the full control-register optimum equals the worst fixed-control block to 10^-16
  in 70 cases (§3). For a single marked view at a phase −1 character the worst case is a *product*
  state, and the fitted law G(m)² = 1 − (1 − G1²)^m agrees with the computed values to 4–5
  digits at M = 8, 16, 32 and 64 for every computed m. It is linear in m when unsaturated and capped at 1 when saturated.
  So the saturation-corrected exponent is 1 to that precision, and the raw exponent rises toward 1 as
  saturation falls: 0.31 (M=8), 0.63 (M=16), 0.84 (M=32), 0.92 (M=64).
- **No family grows faster than linearly** in G² against the uniform constant. FORS-structured
  ledgers, spike-plus-background and flat weights all have saturation-corrected exponents between
  0.58 and 1.00 (§5).
- **One trap for the Lean proof** (§5.3). With a fixed high-score context (incoming Λ ≈ 0.25–0.75),
  the batch gain *is* super-additive relative to the same block's own sharp single-call gain: G²
  grows like m^1.6–1.8, and rS reaches 2.35 at m = 3. The cause is that √ is locally linear,
  √(Λ+Δ) − √Λ ≈ Δ/(2√Λ). This is not a counterexample to the uniform law: those squared gains are ≤ 2.1%
  of 6(1+κ)μm and ≤ 12.5% of m times the context-free single-call constant. But a proof that sums
  *state-dependent* per-slot root gains would fail. The batch lemma must charge the uniform μ
  rate, as §4 does.
- **Signing read and occupancy** (§6). In the tested cases the honest read after a batch
  behaves as serially: the sharp read reserve is ≤ the Lean reserve 1 + (1+κ)²/κ (about 1024.7
  vs 1027 at κ = 2^-10, ≤ 1.23 vs 5 at κ = 1). Occupancy rises by at most m, and by m in the
  tested worst cases. The composite (batch + read) root gain never exceeds the batch-only gain in
  any row.

## 2. Model

This is a scaled-down compressed-oracle FORS model, built to mirror the Lean objects of PR #1499
(modules `Quantum/Fors/Scores/{Potential,Union,UnionQuery}.lean` and `Run/LiveBudget.lean`).
Code: `g1lib.py`.

| Toy object | Definition | Lean counterpart |
|---|---|---|
| Cell | value y ∈ Z_M or empty (⊥) | `Database X Y`, `Option Y` |
| Phase cell for character c | U_c = S O_c S, where O_c = diag(ω^{cy}) fixes ⊥, and S = 1 − 2aaᵀ swaps ⊥ with the uniform vector 0̂ | `phaseCell Y χ` |
| Width-k batch, fixed phase controls | ⊗ over distinct addresses x of U_{χ_x}, where χ_x = Σ_{slots i with x_i = x} c_i. A zero sum is the identity. | `compressedRuntime.batch` / `Compressed/Parallel.lean`; scope doc "Occupancy through a batch" |
| FORS view | v = (instance i, one leaf per tree for T trees). V = I·L^T and parse(y) = y mod V. | `View`, `MessageDigest.parse` |
| Ledger d, horizon n | set of disclosed (instance, tree, leaf); n future honest digests, each independent and uniform | `Disclosures`, `disclose`, `servedDisclosures` |
| π(v) | P(d together with the n future draws discloses every leaf of v) | `completionPotential parse v n d` |
| μ | E_y π(parse y) | `meanCandidatePotential` (`liveMean`) |
| u(D) | P(some eligible filled cell's view is covered at the horizon) | `unionProbability parse τ (eligibleViews parse E D) n d` (τ = 2 never fires; see §4) |
| Live score W(D) | κScore(u) = (1+κ)u − κu² | `kappaDatabaseScore` (primary budget of `kappaLiveBudget`) |
| Λ(ρ) | Σ_D W(D)·⟨D\|ρ\|D⟩ | `QuantumRuntime.potential (kappaLiveFactor …)` |
| Honest signing read at address a | decompress a, read y (empty reads fallback 0), recompress; d ← d ∪ leaves(parse y), n ← n−1, E ← E∖{a} | `readBranch`, `unionKappaScore_sign_read_le` |
| Occupancy O | expected number of filled cells in the unsigned mask | `occupancyFactor`, `occupancy_batch` (probe) |

Serial per-call law, already proved (`unionKappaScore_compressedOracle_mean_le`):
√Λ' ≤ √Λ + √(6(1+κ)·μ·t). Gate G1 asks for the batch law √Λ' ≤ √Λ + K_F√(k·t) with
K_F² = C_b·6(1+κ)μ, which gives c_F(batch) = C_b·c_F(serial), with
c_F(serial) = 6(1+κ)γ·2^128 = 0.1135 at κ = 2^-10. The gate needs c_F(batch) ≤ 0.871, that is, C_b ≤ 7.7.

The worst case is computed as follows. For a fixed character tuple, G = max over unit ψ of
√⟨Uψ,WUψ⟩ − √⟨ψ,Wψ⟩. The pair (⟨Uψ,WUψ⟩, ⟨ψ,Wψ⟩) ranges over a convex set (the joint numerical
range of two Hermitian forms, by Toeplitz–Hausdorff). The objective increases in the first
coordinate and decreases in the second, so the maximum lies on the boundary traced by the top
eigenvectors of U†WU − tW, t ∈ [0, ∞]. t = ∞ is the exact restriction to ker W. The code searches t
on a log grid and then refines it by golden section. This optimizes globally over *all* incoming
states for that tuple, entangled ones included. As an independent check (`exp5_states.py`),
100-start Riemannian gradient ascent never exceeds the sweep. Worst cases over characters are
searched exhaustively for small M; for larger M the search uses structured tuples (phase −1 at the
mark, all equal, alternating ±, the best (m−1)-tuple extended) plus random ones.

## 3. Reduction to fixed controls (entangled slots, repeated addresses, workspace)

This reduction is exact and was checked numerically on toy instances.

1. Conjugating the response registers by the Fourier transform preserves Λ, since the score reads
   only the database (`fourier_cellScore`). In the phase picture the batch is block diagonal in the
   control basis s = ((x_i, c_i))_i and acts on the database as U_s. Repeated slots on one address
   add their characters (S² = 1), and an address whose characters sum to zero is left untouched.
2. Λ is diagonal in the database and U preserves each control block, so
   Λ(Bρ) = Σ_s Λ(U_s ρ_s). Suppose each block satisfies √Λ(U_sρ_s) ≤ √Λ(ρ_s) + K_s√tr ρ_s.
   Then by Minkowski in ℓ², √Λ(Bρ) ≤ √Λ(ρ) + √(Σ_s K_s² tr ρ_s). The same argument handles
   mixtures over workspace and over the contents of untouched cells, so pure states on the m
   touched cells suffice. Superposed or entangled controls can therefore never beat the worst
   single block.
3. `exp3_controls.py` builds the full space control ⊗ database (⊗ an optional workspace qubit) for
   k = 2, 3 slots over X = 1, 2, 3 addresses, with every repeated-address pattern included. It
   optimizes without using the block structure and finds G_full = max_s G(U_s) to within 3×10^-16
   in every case (output `exp3_controls.out`).

So K_F(k) is the worst case over m ≤ k distinct addresses with nontrivial characters, a fixed
classical context, and pure states on those m cells.

## 4. Analytic batch law (pen-and-paper; every step checked numerically on toy instances)

**Claim.** For any ledger d, horizon n, eligible set E, κ ∈ [0,1], threshold τ, incoming state ρ
and width-k batch,

  √Λ(Bρ) ≤ √Λ(ρ) + √(6(1+κ)·μ·w_E(ρ)),   w_E(ρ) ≤ k·tr ρ,

where w_E is the expected number of eligible distinct addresses with nontrivial grouped
character. So C_b = 1, and the per-slot constant equals the serial per-call constant.

Steps, after the reduction of §3:

1. **Future-mixture representation.** Let ω be the n future honest digests, C_ω the views covered
   by d extended along ω, and A_ω the event that ω crosses the threshold at some prefix (this
   depends on ω only). Unfolding the recursion of `unionProbability` gives
   u(D) = E_ω P_ω(D), where P_ω(D) = 1{A_ω ∨ ∃x∈E: D x ≠ ⊥ ∧ parse(D x) ∈ C_ω}. Each P_ω is a
   *1-local* projector on the database, or identically 1.
2. **κ-score as a mixture of 1-local projectors.** Because E[P_ω P_ω'] = u² for independent ω, ω',
   κScore(u) = (1−κ)u + κ(2u − u²) = (1−κ)·E_ω P_ω + κ·E_{ω,ω'}(P_ω ∨ P_ω').
   P_ω ∨ P_ω' is 1-local with marked set C_ω ∪ C_ω'. So W = Σ_a p_a P_a with p_a ≥ 0.
   (`exp0_validate.py` check 4: exact equality, to machine precision, on random toys for
   κ ∈ {0, 2^-10, 0.3, 1}.)
3. **Projector root step.** ‖P_a Uψ‖ ≤ ‖P_aψ‖ + ‖P_a U(1−P_a)‖·‖ψ‖. Minkowski over a then gives
   √⟨Uψ,WUψ⟩ ≤ √⟨ψ,Wψ⟩ + ‖ψ‖·√(Σ_a p_a‖P_aU(1−P_a)‖²).
4. **Disjointification** (operator form of CFHL Thm 5.17). For U = ⊗_j U_j on distinct cells and
   P = 1 − ⊗_j(1 − L_j), ‖PU(1−P)‖² ≤ Σ_j ‖L_jU_j(1−L_j)‖². The pieces L_j·Π_{i<j}(1−L_i) have
   orthogonal ranges. (`exp1_capacity.py`: max ratio 1.0000 over 400 random instances with
   distinct per-cell marked sets.)
5. **Single-cell capacity.** ‖L_B U_χ(1−L_B)‖² ≤ 6|B|/M for χ ≠ 0, and it is 0 for χ = 0. This is
   `phaseCell_weighted_le` with w = 1_B, restricted to ψ ∈ ker L_B. (`exp1_capacity.py`:
   exhaustive over all B for M ≤ 12 and sampled up to M = 64. The max ratio is attained at
   |B| = 1 and is about 1 − 3/(2M): 0.8125, 0.906, 0.953 and 0.977 at M = 8, 16, 32, 64. **The constant 6 is
   asymptotically sharp.**)
6. **Sum.** E_ω|parse⁻¹C_ω|/M = μ and E|parse⁻¹(C_ω ∪ C_ω')|/M ≤ 2μ. Hence
   Σ_a p_a‖P_aU(1−P_a)‖² ≤ 6m[(1−κ)μ + 2κμ] = 6(1+κ)μ·m.

Note the per-slot weights. Every eligible cell shares the same marked set
C_ω, which depends only on the digest. But each slot's character sets its own capacity. Step 5
bounds each slot by its own worst case 6β, and the sum in step 4 is per slot. No global
normalization is used.

## 5. Numerical results

The full tables came from `analysis.out`, and the per-run lines with the worst characters and
incoming/outgoing scores from `exp2_*.out`. Of these, only the projector family's
`exp2_proj.out.txt` and `exp2_proj.jsonl` are stored. Notation: G1 is the sharp single-call gain;
rL = G²/(6(1+κ)μm) is measured against the Lean per-slot charge, and the analytic bound is
rL ≤ 1; rS = G²/(m·G1²) is measured against the sharp single call; "sat" = 6(1+κ)μm_max, where
values ≥ 1 mean saturated.

### 5.1 Parameters and how they map to the real constants

| Family | Toy | Role | Real counterpart |
|---|---|---|---|
| proj | T=1, L=M, horizon 0, ledger covers view 1 (M = 8…64) | single marked view with phase −1 available: the extreme spike, single-cell ratio → 1 | a fully covered digest pattern; cap² ≤ 6β is sharp here |
| flat | T=1, L=M, n=1, empty ledger | uniform weights; worst state is the empty database | typical views, π ≈ γ ≈ 2^-133.7 |
| spiky | flat plus one covered view | spike on a background | ledger with a few near-covered views |
| fors | I·L^T views, T = 2–3 trees, n = 1–2, partial ledgers | leaf-sharing views, correlated coverage events | FORS-k trees and leaves (real T = 14, 2^63 instances) |
| ctx | flat/spiky with s views already recorded elsewhere (u = 0.25–0.75) | high incoming score | late-run databases |
| sat | M = 2–4, m up to 11 | saturation illustration | none: real 6μk ≈ 2^-111 |

Per-slot effect: the real per-slot charge is 6(1+κ)μ ≈ 6·2^-133.7. For k ≤ 2^20 (Song/2^64:
Q/R ≈ 2^20.1) the batch charge is ≈ 2^-111, deep in the linear regime. The toy reaches
6(1+κ)μm = 0.19–0.56 in its least-saturated series (proj M = 32/64, flat M = 32), where
G² ≤ 0.45.

### 5.2 Width scaling (context-free)

| Series | m | G²(m) | rL(m) | p_raw ± se | p_sat ± se |
|---|---|---|---|---|---|
| proj M=64 | 1..3 | 0.0916, 0.1747, 0.2503 | 0.977, 0.932, 0.890 | 0.917 ± 0.012 | 1.000 ± 0.000 |
| proj M=32 | 1..3 | 0.1787, 0.3255, 0.4460 | 0.953, 0.868, 0.793 | 0.836 ± 0.023 | 1.000 ± 0.000 |
| proj M=16 | 1..4 | 0.3398, 0.5642, 0.7123, 0.8101 | 0.906 … 0.540 | 0.634 ± 0.043 | 1.000 ± 0.000 |
| proj M=8 | 1..5 | 0.609 … 0.991 | 0.812 … 0.264 | 0.305 ± 0.051 | 1.000 ± 0.000 |
| flat M=32, κ=2^-10 / 1 | 1..3 | 0.031, 0.062, 0.091 / 0.062, 0.119, 0.173 | ≈ 0.16 | 0.972 / 0.944 | 1.000 / 1.000 |
| flat M=16, κ=2^-10 / 1 | 1..4 | — | ≈ 0.15–0.17 | 0.934 / 0.869 | 1.000 / 0.997 |
| spiky M=32, κ=2^-10 / 1 | 1..3 | 0.129, 0.205, 0.257 / 0.115, 0.182, 0.248 | 0.35 … 0.11 | 0.635 / 0.698 | 0.704 / 0.768 |
| fors I1T2L3…L6, I1T3L2, I2T2L2 (κ = 0, 2^-10, 1) | 1..2–4 | see analysis.out | ≤ 0.26 | 0.37 – 0.72 | 0.77 – 0.95 |
| sat-proj M=2/3/4 | 1..11/8/6 | → 1 | → 0 | 0.09 / 0.05 / 0.03 | 1.000 |

p_raw is the slope of log G² in log m. p_sat is the slope after removing the norm cap:
log(−log(1−G²)) in log m. That slope is exactly 1 when m independent cells each succeed with
probability G1². The ± is the regression standard error; with two points it is undefined. Over
the 11 least-saturated context-free series, mean p_sat = 0.895 (sd 0.12) and mean p_raw = 0.79.
**No context-free series has p_sat > 1.** The projector family agrees with the fitted law
G(m)² = 1 − (1 − G1²)^m to 4–5 digits. The raw exponent falls below 1 only through saturation and
rises toward 1 as M grows (0.31 → 0.63 → 0.84 → 0.92), which quantifies the saturation effect.

### 5.3 Worst-case states found (`exp5_states.out`, `exp2_*.out`)

- **proj** (the dangerous one, rL → 1): a *product* state ⊗φ_j. Each φ_j is the single-cell
  optimum: it sits in ker L (zero incoming score), has about 0.2 of its population on ⊥ and the
  rest on unmarked values, and every slot's character puts phase −1 on the marked value
  (c·y* = M/2). Repeated or equal characters are optimal, as in (32,32,32) at M=64. The exact
  overlap with the product of single-cell optima is |⟨prod|opt⟩|² = 1.0000.
- **flat**: the empty database |⊥⟩^⊗m. Each query fills its cell with χ̂; G² = E[#distinct views]/M.
- **spiky, κ = 2^-10**: an *entangled* incoming state (Schmidt² 0.993/0.006) with nonzero
  incoming score y = 0.02. It beats the best product state, 0.653 vs 0.578 in G, but remains
  sub-additive (rS = 0.68).
- **Fixed high-score context (the √k "counterexample" relative to a state-dependent
  constant)**: flat, M=16, 8 of 16 views already recorded (u = 0.5), κ = 2^-10, characters
  (4,6,8). The incoming state is ≈ empty batch cells with Λ ≈ 0.51; G² = 0.0117 at m=3 against
  3·G1²(same context) = 0.0050, so rS = 2.35. Within that context G² ∝ m^1.6–1.9 (p_sat 1.58–1.91),
  because the root is locally linear at Λ > 0. Against the uniform constant this is
  rL ≤ 0.021, and at most 0.125 × m × (context-free G1²). **No state violates the uniform law.**
  But the Lean batch lemma must not bound a batch by the sum of per-slot *sharp, state-dependent*
  root gains; it has to use the uniform μ-rate charge (as the serial lemma already does).
- Controls: the full control-register optimum always equals the worst single fixed-control
  block (§3). Superposing controls, entangling them with the database or a workspace, and
  repeating addresses all give nothing extra. k slots on one address collapse to a single
  cell's gain.

## 6. Honest signing read and occupancy

`exp4_read.py` (m ≤ 3 on flat/spiky, M = 4, 8) and `exp4_read_fors.out` (FORS I1T2L2, I1T2L3,
I2T2L2, m ≤ 2). The signing address is uniform over the m batch cells plus E = 0 or 4m untouched
empty cells.

- **Read lemma holds after a batch, with no batch dependence.** The sharp reserve r* is the least r
  with R_j ≤ W_{n+1} + r·Filled_j. It is 0 for m = 1 (nothing stays eligible), between 1023.4 and
  1024.75 for m ≥ 2 at κ = 2^-10 (Lean: 1 + (1+κ)²/κ = 1027.0), and between 0.44 and 1.65 at κ = 1
  (Lean: 5). So the Lean read reserve is nearly sharp at small κ. That is a serial fact which
  batching does not change. (The original run printed one row with r* = 1921; that was a
  tolerance artifact, resolved by the per-block check `exp4b_read_block_check.out`, which gives a
  true max of 1024.745.)
- **Reading an untouched cell costs nothing.** R_e ≤ W_{n+1} pointwise, by concavity of the
  κ-score, in every case.
- **Occupancy.** max eig(U†OU − O) = m in every tested case, which attains the `occupancy_batch`
  bound O + k·t. The bound is an upper limit: repeated addresses or cancelling characters, for
  example an identity batch, increase occupancy by less. Over a run this is the same total
  occupancy as k serial points, so the linear read charge κReserve·O/N per signing is identical to
  the serial accounting. **Provided the harmonic budget counts points, not rounds
  ([review.md](review.md), gap B2), occupancy cannot hide a loss ∝ k beyond what the serial proof
  already pays per point.**
- **Composite.** The root gain across batch plus read, Gc = max √⟨Uψ,R_tot Uψ⟩ − √⟨ψ,W_{n+1}ψ⟩,
  is ≤ the batch-only gain in every row (for example 0.638 vs 0.712 for FORS I1T2L3 at m = 2).
  At the composite maximizer the read's excess over the post-batch score is ≤ 0.08% of the Lean
  read charge. The asserted composite inequality
  Λ_final ≤ (√Λ_0 + √(6(1+κ)μ m))² + κReserve·O_post/N_addr held at every maximizer.
- The "two-path" interference of the scope doc, with labels recombined on the read cell, is
  included: the batch cell can be the signing address, with any characters. It shows up only
  inside the read lemma's occupied-mass charge.

## 7. Comparison with the serial composition

For k calls, the serial lemma charges k·√(6(1+κ)μt) to the root, so Λ ≲ 6(1+κ)μ·k² per
segment. The batch law charges √(6(1+κ)μ·k·t), so Λ ≲ 6(1+κ)μ·k. Over a run of R rounds totalling
Q points, the serial accounting gives c_F·Q²/N and the batch accounting c_F·RQ/N, through
Σ_r √k_r ≤ √(RQ).

The two do not differ in the sharp toy value of a single round. k non-adaptive sequential calls
on distinct cells *are* the batch, because the phase cells commute. Sequential calls on one cell
compose by character addition and collapse to one cell gain (`exp3_controls.out`, rows X=1,
k=3). The serial k² comes only from *adaptivity*: workspace unitaries between calls let the root
accumulate coherently, as in Grover. A round excludes adaptivity, which is why √k is the right law
per round. Per round, batch charge / serial charge = √k/k = 1/√k. The sharp toy gain of a width-m round is
√(rL·6(1+κ)μm), with rL ≤ 0.93 at M = 64 for m ≥ 2, so the batch charge is tight up to that factor.

## 8. Implied c_F

- Serial: c_F = 6(1+κ)·γ·2^128 with γ = `forsMoment` = 20732504062/2^168. At κ = 2^-10 this is
  **0.1132**; the scope document rounds it to 0.113.
- Bare compressed batch, from the law of §4: K_F(k)² = C_b·6(1+κ)μ·k with **C_b = 1**. So Σ_rounds √(C_b·6(1+κ)γ·k_r)
  ≤ √(C_b·6(1+κ)γ·RQ), and c_F(batch) = C_b·c_F(serial) = **0.1132 ≤ 0.871**. That is 7.7×
  headroom; the gate allowed C_b ≤ 7.7. The "+1" of the serial (q+1)q, which comes from the
  initial auxiliary root, carries over unchanged.
- Lower bound from the toy: any per-slot lemma normalized by the ledger mean μ needs
  C_b ≥ max rL = 0.977 (width 1), 0.932 (width 2), 0.890 (width 3), all at M = 64. These approach
  1 as M grows, because cap²/(6β) → 1 for a single marked value. **Batching does not improve
  the constant 6 in such a lemma**, and a bare batch costs nothing extra in this law.
- Consequence for the shallow-depth margin (scope document, section "Shallow depth"; Table 4 of
  `category1-shallow-depth.txt`): with J = 6 assumed to lift (G3), J + c_F stays at **6.113**
  against the Song/2^64/AES_half ceiling of 6.871 on J + c_F, which already divides out the
  factor 1+ν. Equivalently, (J + c_F)(1+ν) = 6.129 against 6.889. The margin is 0.1685 bits in the
  coefficient and 0.1674 bits of work. At Song/2^64 the FORS c_F·RQ term leaves the margin to J.
  The auxiliary occupancy term is not covered.

## 9. What remains unproved

G1 does not prove anything in Lean. The precise unresolved items are:

1. **`unionProbability` as a mixture of 1-local indicators.** For every τ, n, d and S:
   unionProbability parse τ S n d = E_ω 1{A_ω ∨ ∃v∈S, v ∈ C_ω}, with ω the n-tuple of future
   digests. This needs elementary induction on n over the definition in `Scores/Union.lean`.
2. **κ-score mixture identity.** kappaScore κ (E f) = (1−κ)E f + κE_{ω,ω'} max(f_ω, f_ω') for
   {0,1}-valued f. Pure algebra.
3. **Batch disjointification for phase cells.** ‖P(⊗_j U_j)(1−P)‖² ≤ Σ_j ‖L_jU_j(1−L_j)‖² for
   P = 1 − ⊗(1−L_j), on `Database` with the batch block structure of `Compressed/Parallel.lean`.
   The closest existing VCVio lemmas are the #1190 parallel finding/hybrid bounds
   (`ParallelFinding.sum_mul_evalDistMap_mem_parallel_le_of_isPointBound`). Whether they state the
   operator form was not checked.
4. **Projector capacity from `phaseCell_weighted_le`** with w = 1_B: ‖L_BU_χ(1−L_B)‖² ≤ 6|B|/|Y|.
   This is a corollary.
5. **Assembly as `liveScore_batch_le`.** The batch analogue of
   `unionKappaScore_compressedOracle_eligible_le` on `compressedRuntime.batch`. It needs per-slot
   response Fourier invariance, the Minkowski step over control blocks, workspace and untouched
   cells, and the charge on eligible rows only (w_E ≤ k·t). Then the `kappaLiveValue_direct_le`
   analogue for a batch, spending k reserve units (occupancy, via the probe's `occupancy_batch`).

Outside G1 and open: the batch J lift (G3); the parallel game, accounting and
sequentialization (G2); the run-level transport through the deferred FORS run (G4); and the
per-instance FORS moment needed at D = 2^40 (G5).

## 10. Threats to validity

1. **Not a Lean proof.** §4 is a pen-and-paper argument. Every step is checked numerically on
   toy instances, but the toy does not exclude a modeling gap between `g1lib.py` and the Lean
   definitions. The main known gap is that the toy batch semantics (product of phase cells per
   Fourier block, characters adding on repeats) is taken from the scope document and the
   `Compressed/Parallel.lean` docs. It was not re-derived here from the VCVio batch runtime;
   [review.md](review.md) §4 checks it against `QuantumRuntime.batch`.
2. **Toy sizes.** The unsaturated regime is covered only to m = 3 (M = 64; 6μm ≤ 0.28) and m = 4
   (M = 16). Saturated families reach m = 11. The extrapolation to M ≈ 2^256 and k ≈ 2^20 rests
   on the analytic bound, which is independent of size, together with the fitted product law
   G² = 1 − Π(1−G1²) seen in the projector family. In the real regime m·6(1+κ)μ ≈ 2^-111, so
   G² = m·G1² to first order.
3. **Character search.** It is exhaustive only for (M−1)^m ≤ 64 or m = 2 with (M−1)² ≤ 300.
   Otherwise it uses structured and random tuples. A missed tuple cannot exceed the analytic
   bound, but the reported sharp ratios are lower bounds on the true toy maxima.
4. **Optimizer.** Global for a fixed tuple: Toeplitz–Hausdorff convexity plus the exact t = ∞
   face. 100-start gradient ascent never beat it, though degenerate flat faces could in principle
   hide an interior optimum. Agreement was within 10^-11 where both apply.
5. **Threshold τ.** The toy omits it, as in the live factor, where τ = 2 never fires. The argument
   covers any τ, because a crossing path makes P_ω ≡ 1.
6. **Read model.** The signing address is uniform over the m batch cells plus E untouched empty
   cells. The real address space is ≈ 2^128, which makes the read charge negligible. The sharp
   read reserve ≈ 1/κ is a serial fact that batching leaves unchanged.
7. **Shared machine.** The load average was 25–29 from other jobs. Some low-priority
   configurations (flat/spiky at M = 32, FORS I2T2L2/I1T3L2, spiky-context at M = 32) were
   stopped at a time limit. Partial results from the first fors/ctx runs were kept as
   `*_partial.*`, which are not stored.

## 11. Files

[README.md](README.md) lists the stored scripts and outputs with their commands, and the files
named in this report that are not stored. The scripts are:

- `g1lib.py`: model (cells, batch, FORS toy, κ-score, projector mixture) and the global
  root-gain optimizer.
- `exp0_validate.py`: unitarity, projector capacities, gain = capacity for projectors,
  κ-score = projector mixture, single-call sharp vs Lean.
- `exp1_capacity.py`: per-cell capacity ≤ 6β (exhaustive M ≤ 12, sampled to M = 64);
  disjointification.
- `exp2_batch.py`: worst-case batch gains by width (families proj, flat, spiky, fors, ctx, sat).
- `exp3_controls.py`: full control-register check.
- `exp4_read.py`: batch + honest signing read, sharp read reserve, occupancy, composite.
  `exp4_read.out` is the original run, stopped at a time limit (see the note at its end);
  `exp4_read_fors.out` reruns the FORS cases with the tolerance fix (`exp4_read.py fors 2`).
- `exp4b_read_block_check.py`: per-block read-lemma check.
- `exp5_states.py` and `analyze.py` (not stored): optimizer cross-check and worst-case state
  structure; exponent fits, rL/rS tables and implied c_F.
