# Adversarial review of Gate G1 (batch FORS live score)

Reviewed: [`result.md`](result.md) (2026-12-09), its scripts, and the Lean sources of PR #1499
(head 80a02451f), which builds on #1469. Lean names and file paths below refer to that
head; names defined only in #1469 or #1499 are not on main. `QuantumRuntime.batch` is on main.
The reviewer's own scripts (`rv_*.py`) and their outputs are not stored; [README.md](README.md)
lists the stored files and the commands.

## Verdict: confirmed, with caveats about the transfer to the game

The per-batch analytic law of RESULT ([result.md](result.md)) §4,

  √Λ(Bρ) ≤ √Λ(ρ) + √(6(1+κ)·μ·w_E(ρ)),  w_E ≤ k·tr ρ,  so C_b = 1,

is correct. I re-derived every step against the Lean definitions and found no gap. It holds for the
Lean objects `kappaDatabaseScore` and `compressedRuntime.batch` as defined. Numerically, an
independent re-implementation (it does not import `g1lib`) with firing thresholds, non-regular
parses, binary-group characters, ineligible touched cells and high-score contexts found no
violation (§6 below).

The caveats concern the transfer to the game, not the per-batch inequality.

1. **The game's direct step is not a bare compressed query** (§4, gap A). Both Lean routes add
   per-slot local operations, and Route J (the serial proof of #1499) adds a good projector
   before every call. I give a short reduction showing the law still holds, but neither the toy
   nor any Lean lemma covers it.
2. **Neither Lean run-level budget accepts a √k step as is** (§5, gap B). The integer
   `ContinuationBudget` needs a real-valued remaining charge. In the Route J harmonic budget, the
   denominator `t` must count **points, not rounds**. If `t` counts rounds, the occupancy reserve
   becomes ≈ `kappaGuardRate·R·Q` ≈ 1027·RQ/2^128 at κ = 2^-10, about 9000× c_F, which is fatal.
   RESULT §6's "occupancy cannot hide a loss ∝ k" holds only under the points convention.
3. The c_F = 0.113 headroom statement in RESULT §8 is about the c_F·RQ term only. The auxiliary
   occupancy term (30(1+κ)RQ²/2^219 in the scope document's section "Shallow depth", fatal at
   D = 2^40) is untouched by G1. RESULT does not claim otherwise, and its margin statement holds
   only at Song/2^64.

## 1. Step 1: future-mixture representation (holds)

- `unionProbability` (`Quantum/Fors/Scores/Union.lean`): at n = 0 the value is
  1{τ ≤ mean(0,d) ∨ ∃v∈S, Covered d v}. At n+1 it is 1 if τ ≤ mean(n+1,d), else
  𝔼_y u(S, n, disclose d (parse y)). Induction on n gives u(S,n,d) = E_ω 1{A_ω ∨ ∃v∈S,
  Covered(d_ω, v)}, with ω = (y_1..y_n) i.i.d. uniform on Y and d_ω the ledger after disclosing
  parse(y_1), …, parse(y_n) in order. A_ω is "τ ≤ meanCandidatePotential(n−j, d_{ω,j}) for some
  prefix j". Stopping the recursion at a crossing does not matter, because the event is 1 on
  every continuation.
- **A_ω and C_ω = {v : Covered(d_ω, v)} depend only on (d, n, τ, ω), never on D.** C_ω is the same
  for every cell. `Covered` (`Proof/ForsCoverage.lean`) and `disclose`
  (`Quantum/Fors/Scores/Adaptive.lean`) are classical ledger operations.
- S = `eligibleViews parse E D` (`Union.lean`) = ⋃_{x∈E} image parse (D x). Equal views
  coalesce, and nothing counts multiplicities. `kappaDatabaseScore` (`UnionQuery.lean`) reads D
  only through S. So P_ω(D) = 1{A_ω ∨ ∃x∈E, D x = some y ∧ parse y ∈ C_ω} is a 1-local OR of
  per-cell indicators with a common marked set parse⁻¹C_ω ⊆ Y, or identically 1. There are no
  cross-cell interactions.
- E (`cacheEligible` / `messageEligible`) is a classical Finset that depends only on the nonce
  cache, which changes only at signing. It is therefore fixed within a batch.
- τ: the live factor uses τ = 2. `kappaDatabaseScore_liveParse_empty` (`LiveBudget.lean`) shows
  mean ≤ 1 < 2, so it never fires. For general τ a crossing makes P_ω ≡ 1, which has capacity 0.
  The claim "for any τ" is correct.
- Numerically: my independent implementation builds W from the Lean recursion, including τ chosen
  to fire on some prefixes and parses with |Y| not a multiple of |View|. It reproduces
  W = (1−κ)E P_ω + κE(P_ω ∨ P_ω') to ≤ 3×10^-15 in every case.

## 2. Step 2: κ-score identity (holds)

`kappaScore κ u = (1+κ)u − κu²` (`Potential.lean`). With u = E P_ω and u² = E P_ω P_ω'
(independent copies), (1+κ)u − κu² = (1−κ)u + κ(2u − u²) = (1−κ)E P_ω + κE(P_ω ∨ P_ω'). This is
pointwise in D. The weights are nonnegative exactly for κ ∈ [0,1], and Lean uses κ ∈ (0,1].
P_ω ∨ P_ω' is 1-local with marked set parse⁻¹(C_ω ∪ C_ω') and crossing event A_ω ∨ A_ω'.

## 3. Steps 3–6 (all hold)

- **Step 3.** For a diagonal projector P: ‖PUψ‖ ≤ ‖PUPψ‖ + ‖PU(1−P)ψ‖ ≤ ‖Pψ‖ + ‖PU(1−P)‖‖ψ‖.
  Minkowski in ℓ² over the mixture index a gives the stated root step. Mixed states and a
  workspace follow from Minkowski over an eigen-decomposition, with W ⊗ 1.
- **Step 4 (disjointification).** Write Q_j = 1 − L_j. Then 1 − ∏Q_j = Σ_j (∏_{i<j}Q_i) L_j,
  whose summands have pairwise orthogonal ranges. For φ = (∏Q_i)φ, which may be entangled across
  cells, workspace and untouched cells, piece j acting on Uφ equals
  [(⊗_{i<j} Q_iU_i) ⊗ L_jU_jQ_j ⊗ (⊗_{i>j} U_i)]φ, with norm ≤ ‖L_jU_jQ_j‖·‖φ‖. Summing squares
  gives ‖PU(1−P)‖² ≤ Σ_j‖L_jU_j(1−L_j)‖². Eligible cells outside the batch contribute factors Q_x
  that commute with U, which is harmless. Touched ineligible cells do not enter P.
- **Step 5.** `phaseCell_weighted_le` (`VCVio/Quantum/Oracle/Compressed/CellRead.lean`) has no
  side conditions beyond w ≥ 0 and any χ. With w = 1_B and ψ ∈ ker L_B it gives
  ‖L_B U_χ (1−L_B)‖² ≤ 6|B|/|Y| for every χ, including the trivial one, where
  `phaseCell_zero` (`Phase.lean`) makes it 0. Sharpness: for |B| = 1 the ratio to 6/M is
  0.906, 0.977, 0.994, 0.9985 at M = 16, 64, 256, 1024 (`rv_single_cell.py`), about 1 − 3/(2M).
  The constant 6 is asymptotically sharp, as RESULT says.
- **Step 6.** E_ω|parse⁻¹C_ω|/|Y| = E_y E_ω 1{Covered(d_ω, parse y)} = E_y
  `completionPotential (parse y) n d` = `meanCandidatePotential parse n d` (`Potential.lean`).
  This is exact: both use the same nested 𝔼_y/`disclose` recursion, and it needs no regularity
  of parse. Crossed tapes only lower the left-hand side. The union bound gives 2μ for the OR terms.
  Total: 6m_E[(1−κ)μ + 2κμ] = 6(1+κ)μ·m_E.

The analytic constant C_b = 1 follows. It is also sharp in the unsaturated limit, because
G² = 1 − (1 − G1²)^m ≈ m·G1² and G1² → 6μ.

## 4. Batch semantics (§3 of RESULT) and modelling gaps

**The toy is faithful for `compressedRuntime.batch`:**

- `QuantumRuntime.batch` (`VCVio/Quantum/Comp/Parallel.lean`) applies
  `SubInstrument.batch` (`Foundations/Parallel.lean`): the base step on each slot register in
  increasing order, with one shared private register. For `compressedRuntime`
  (`Equivalence.lean`) that register is the Database alone, so the oracle has no hidden
  workspace. The step is `compressedQuery = ofIsometry compressedOracle` (`Oracle.lean`).
- `compressedOracle = (1⊗compressAll)·StO·(1⊗compressAll)` (`Oracle.lean`) decompresses the
  whole database. In the response Fourier basis, however, `phaseOracle_eq_cellBlocks`
  (`CollisionBlocks.lean`) shows it is block-diagonal over (x, χ, rest of D) and acts by
  `phaseCell χ` on cell x only. The global decompress/recompress cancels off the queried cell.
- `phaseCell χ = S·diag(χ(getD · 0))·S` (`Phase.lean`), with S² = 1. So consecutive slots on
  one cell compose to phaseCell(χ+χ'), and distinct cells commute. This is exactly the toy's
  U_s = ⊗_x U_{Σχ}. I inferred the S² = 1 composition from the definition (`phaseCell_zero` uses
  `cellCompress_mul_self`); I did not find a named composition lemma.
- `fourier_score` / `fourier_cellScore` (`UnionQuery.lean`) give the score and eligible-row-mass
  invariance under the per-slot response Fourier transform.
- The control-block reduction is sound. `exp3_controls` reproduces it (below).

**Gap A: the game's direct step has extra non-unitary, per-slot pieces.**

- LiveBudget route: `coveragePort .inl` (`Fors/Deferred/Transport.lean`) is a relabel, then
  `overlayCall` (`VCVio/Quantum/Oracle/Overlay.lean`, with `run₂_overlayCall_eq`),
  then a relabel. `overlayCall` is an isometric slot-local preparation, one base compressed query,
  then a slot-local trace-non-increasing decoding.
- Route J (the route that produces c_F(q+1)q in `Serial/Constants.lean`): the direct Kraus is
  `projectedDirectKraus = overlayCompressedKraus · (1 ⊗ goodProjector targets)`
  (`Canonical/Comparison/ProjectedReference.lean`). An ordered batch of these therefore
  interleaves a good projector G before every slot query. That is not a product of phase cells,
  and the toy omits it.
- Reduction (mine, not checked in Lean or numerically):
  - The slot-local pre- and post-operations commute with the other slots' queries, so they can be
    moved to the ends. They do not increase the diagonal score (`tsum_potential_frame_le`), and
    the trace only decreases.
  - Under `separated`, message-eligible cells carry no targets. This is the hypothesis behind
    `commute_goodProjector_kappaDatabaseScoreFactor`. So for each control block, the G's and the
    queries on non-eligible cells compose to a contraction K(s) on non-eligible cells, which
    commutes with the eligible-cell phase cells.
  - ‖(W^½U_E ⊗ K)ψ‖ ≤ ‖(W^½U_E ⊗ 1)ψ‖, and the law of §4 applies to the eligible part. The
    charge is on the message-eligible row mass per slot, matching
    `rpow_inv_two_kappaDatabaseScorePotential_projectedPost_inl_le`
    (`Fors/Deferred/ProjectedPost.lean`).
  - A Lean batch lemma needs this commutation argument and a batched `projectedSteps` /
    `coveragePort`. Neither exists in the library.
- Also (inferred from the `uBatchSpec` docstring, not checked in a game): a batch may consist of k
  copies of one signing port. G2 has to exclude this or price it. It is outside G1.

## 5. Run-level composition (RESULT §7, §8)

- Σ_r √(c k_r) ≤ √(c·R·Σk_r) = √(cRQ) is correct by Cauchy–Schwarz. Adaptive widths are fine:
  √k + √((R'−1)(Q'−k)) ≤ √(R'Q'), so the remaining charge √(R'Q') is a valid
  state-independent potential.
- **Gap B1.** `ContinuationBudget.bound = √primary + (n·rate + 1)√aux` with n : ℕ, and `Step`
  charges `spent·rate` (`VCVio/Quantum/Comp/ContinuationBudget.lean`). A √k step only fits
  as spent = k, which reproduces the serial Q² form. A real-valued remaining-charge budget is
  needed.
- **Gap B2 (a trap).** Route J's harmonic budget (`Fors/Deferred/HarmonicBudget.lean`)
  linearizes the root by dividing (S + rO) by t, the number of direct calls made (via
  `ENNReal.div_add_one_le_div_add_of_rpow_le`). It pays occupancy growth from the reserve
  r(H_q − H_t)·T.
  - **With t = points, the batch law transfers with the same constant.** Suppose
    √S' ≤ √S + √C with C ≤ 6(1+κ)μ·kT. By AM-GM, 2√(SC) ≤ (k/t)S + (t/k)C, so
    S'/(t+k) ≤ S/t + C/k. Each round adds the *average* slot charge, so the total is
    ≤ R·6(1+κ)μT and the FORS side is ≈ (Q+1)·R·6(1+κ)γ = c_F·R(Q+1)/N. Occupancy:
    (O+kT)/(t+k) − O/t ≤ kT/(t+k) ≤ T(H_{t+k} − H_t), so the reserve stays r·H_Q.
  - **With t = rounds, it fails.** The occupancy increment per round is up to kT/(t+1). An
    adversary with one wide first round forces a reserve ≈ r·Q. The prefactor (R+1) then turns it
    into ≈ kappaGuardRate·R·Q = (1 + (1+κ)²/κ)·RQ/2^128 ≈ 1027·RQ/2^128 at κ = 2^-10.
  - So RESULT §6's statement ("the linear read charge … is identical to the serial accounting")
    is right only if the batch harmonic budget keeps counting points.
- **Gap B3 (not checked; G4).** Route J's FORS side is (q+1)·6(1+κ)γ·messageRowMass
  (`Serial/Sides.lean`, `freshCoveredDeferred_le`). It is combined with J on the non-message rows
  by Cauchy–Schwarz over shared rows (`le_ofReal_sq_of_root`). In the batch version the FORS side
  becomes Σ_r (round-average message mass), not Σ_slots mass. The form (J·Q + c_F(Q+1))·R must be
  re-derived. The scope document's projection assumes (J + c_F)·RQ.
- **μ after signing.** Signing does not occur inside a batch, so each round's charge uses μ at the
  round's ledger, exactly as each serial call does. The deviation of μ from γ is the same per-rank
  ledger-deviation term, with Q² → RQ and Q³ → RQ² as the scope document's projection
  assumes. I checked that the per-call charge uses the current `meanCandidatePotential` (`UnionQuery.lean`,
  `LiveBudget.lean`). I did not re-derive the deviation mapping.
- **Signing reads and occupancy.** The read lemma `unionKappaScore_sign_read_le` (`Union.lean`)
  holds for an arbitrary incoming state, so it is batch-agnostic, and occupancy rises ≤ k·T per
  batch. Both transfer, subject to B2.
- **Nit.** On the LiveBudget route the envelope (`LiveBudget.lean`) gives 6(1+κ)²μ·r², not
  6(1+κ)μ·r². Route J's constant is 6(1+κ)γ (`Serial/Constants.lean`). The difference is 0.1%
  at κ = 2^-10, which does not matter.

## 6. Reproduction and own search

**Reruns (same command line, idle machine):**

| Script | Result |
|---|---|
| `exp0_validate.py` (1.1 s) | Output byte-identical to `exp0_validate.out.txt`. |
| `exp1_capacity.py` (8.8 s) | Output byte-identical to `exp1_capacity.out.txt`. |
| `exp3_controls.py` (187 s) | All 70 rows identical in every numeric column except the roundoff column G_full − max_s G, which is ≤ 4.4×10^-16 in both runs. One tied worst-character label differs ((1,0,2) vs (2,0,2), same value). |

**Independent implementation** (`rv_attack.py`, `rv_targeted.py`, `rv_targeted2.py`,
`rv_single_cell.py`). It is written from the Lean definitions and does not use `g1lib`. It
differs from the toy in five ways:

- It enumerates y ∈ Y (non-regular parse allowed).
- It includes τ, chosen to fire on some prefixes.
- It uses Z_M or Z_2^b characters.
- Touched cells may be ineligible.
- It optimizes globally: a t-sweep of top eigenvectors of U†WU − tW, the exact ker W face, and
  L-BFGS restarts from random and sweep starts.

For dim ≤ 600 it also computes the intermediate Σ_a p_a‖P_aU(1−P_a)‖² and checks G² ≤ C² ≤ B².

No violation was found anywhere. In every case G² ≤ B² = 6(1+κ)μ·m_E, and for dim ≤ 600 also
G² ≤ C² ≤ B². The runs, from the reviewer's summary `rv_summary.out` (not stored):

| Run | Cases | max G²/B² | Notes |
|---|---|---|---|
| Random search, 2 seeds × 20 min (`rv_attack_s{11,12}.jsonl`) | 111 | 0.7515 | 20 with m = 3; 35 with non-regular parse; 30 with Z_2^b characters; 27 with a high-score context (W_min > 0.05; max ratio 0.142); 6 with an ineligible touched cell. Mixture identity error ≤ 6×10^-13. In the 49 rows with C², max G²/C² = 1.0000 (Step 3 is tight) and max C²/B² = 0.7515. |
| Targeted m = 3, M = 32, dim 35 937 (`rv_targeted.jsonl`) | 28 | 0.7922 | Projector family (cyclic and Z_2^5); FORS T=2, L=4 with context u ≈ 0.6–0.86 (max 0.0057). |
| Targeted unsaturated FORS, I=2, T=2, L=4, M = 32, m = 3 (`rv_targeted2.jsonl`) | 54 | 0.169 | μ ≈ 0.04. Ledgers with and without a fully covered spike view; contexts of 0/4/10 views. High-context subset (36 cases) max 0.029. |
| τ firing on 12–47% of tapes (`rv_tau.jsonl`) | 40 | 0.037 | Mixture identity exact (error 0). |

The largest ratios come from the context-free projector family, as RESULT found. High-score
contexts with entangled optima stay far below the uniform law, consistent with RESULT §5.3.

Independent cross-check of RESULT §5.2: proj M = 32, m = 3, phase −1 gives G² = 0.4460, matching
RESULT's 0.4460. The same value appears for Z_2^5 characters, where every nontrivial character is
±1.

## 7. What I did not verify

- The reduction in gap A (overlay pre/post, interleaved good projectors). It is pen-and-paper only.
- The re-derivation of the Route J row split (B3) and the ledger-deviation mappings Q² → RQ and
  Q³ → RQ².
- The G2 game design (signing batches, `IsPointBound` / round bounds).
- That `phaseCell χ · phaseCell χ' = phaseCell (χ+χ')` exists as a Lean lemma. It follows from
  `cellCompress_mul_self`.
