# Quantum FORS coverage for SHAKE-128s

The stopped compressed-oracle run bounds the stock fresh covered-digest mass by the
load-guard envelope. At most $2^{48}$ direct hash calls and $2^{64}$ signing requests
give strong-forgery advantage below $2^{-27}$ in the quantum random-oracle model
for deterministic, pure-mode SHAKE-128s in every finite direct-query window.
This note records the standalone search game and local estimates that motivate
the adaptive argument.
[Whole-run bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsSecurity.lean) ·
[Benchmark](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeability.lean) ·
[Signature proof plan](slh-dsa-qrom-proof-plan.md)

## Standalone game

The challenger gives a quantum searcher a tape of $p$ independent pairs. Each pair contains
a uniform 128-bit randomizer and a uniform parsed signing digest. The searcher can choose its
program, mixed initial state and final guess as functions of the entire tape. Inside that
conditional experiment the challenger samples a fresh uniform function. The searcher has
coherent addition-oracle access to its full answers and outputs a classical address. The
challenger applies a freshness predicate to the address and checks whether its digest selects
a previously disclosed leaf in every FORS tree of the selected instance.

For a fixed tape, let $D_{i,j}$ contain the disclosed leaves in tree $j$ of instance $i$.
The parsed digest chooses a 63-bit instance and fourteen 12-bit leaves. Its other nine bits
are also present in the adversary's response register. Each parsed view has exactly 512
raw preimages. The accepted full-answer density is therefore

$$
  \lambda(D) = 2^{-231}\sum_i \prod_{j=1}^{14} |D_{i,j}|.
$$

The Lean theorem `freshSearch_le` bounds success by $(1+2q)^2\,\mathbb E[\lambda(D)]$
for programs with at most $q$ oracle rounds and $q$ queried points in total. In particular
this covers sequential queries. The proof sums the fixed-target preimage bound over the disjoint
acceptable **full answers**. Freshness can only reduce the probability. The result permits an
arbitrary finite address domain. The XOR representation is given by `bitsEquiv_xor`. This
prototype uses the search lemmas from VCVio PR #1190 at `fd1804d6a`.
[Search primitives](https://github.com/Verified-zkEVM/VCVio/pull/1190)

## Concrete calculation

Write $\Gamma(p)=\mathbb E[\lambda(D)]$. Fix one uniform target. For any chosen set of $j$
of its fourteen leaves, a single disclosure misses all $j$ with probability
$1-2^{-63}(1-(4095/4096)^j)$. The disclosure can hit any of them only in the target instance.
Independence across disclosures and inclusion–exclusion over the fourteen leaves give

$$
\Gamma(p)=\sum_{j=0}^{14}(-1)^j {14\choose j}
  \left[1-2^{-63}\left(1-(4095/4096)^j\right)\right]^p.
$$

The accompanying Python calculation bounds this expression by directed rounding. The general
closed-form identity above is derived mathematically here. The Lean proof uses the finite
expectation directly.

For comparison, Theorem F.3 (15) of the SHRINCS analysis gives the following upper bound in its
halting ITSR game with independently sampled challenge randomizers. Here $p$ counts challenge
requests, $q$ counts direct quantum hash queries and the randomizer has 128 bits.

$$
  16(q+1)^2\Gamma(p) + 32\big[pq+p(p-1)/2+1\big]/2^{128}.
$$

The table reports approximate negative base-two logarithms of the two terms and of their
sum capped at one. These exponents describe a component-game upper bound at the stated work
budgets. They cannot be read as bits of security of deterministic SLH-DSA.
[SHRINCS analysis, Appendix F](https://github.com/SHRINCS/Security-Analysis/blob/f3bc554db17b4158a977fe867428ce4534ef42a4/SHRINCS-Security-Analysis.pdf)

| Signing requests | Direct hash queries | Digest search | Reprogramming | Capped sum |
|---:|---:|---:|---:|---:|
| $2^{16}$ | $2^{32}$ | 147.000 | 75.000 | 75.000 |
| $2^{32}$ | $2^{48}$ | 99.000 | 43.000 | 43.000 |
| $2^{48}$ | $2^{48}$ | 82.678 | 26.415 | 26.415 |
| $2^{64}$ | $2^{48}$ | 33.749 | −4.000 | 0.000 |

## Transport to the signature game

The SHRINCS Lean development at `f3bc554` proves a fidelity inequality between the two
reprogramming experiments. Its `lemmaC3_both_sharp` bounds both the probability difference
and the difference of square roots in terms of the sum of prefix query counts. The stage
schedule fixes the number of oracle calls between reprogramming requests. The initial vector
has squared norm one, each stage is unitary and the call readout and final test are
projective. The standalone ITSR theorem in that development proves the classical part of F.2.
[Fourier proof](https://github.com/SHRINCS/Security-Analysis/blob/f3bc554db17b4158a977fe867428ce4534ef42a4/lean/ShrincsSecurity/Undetectability/Quantum/ReproQrom.lean)
[ITSR theorem](https://github.com/SHRINCS/Security-Analysis/blob/f3bc554db17b4158a977fe867428ce4534ef42a4/lean/ShrincsSecurity/ITSR/TheoremF2.lean)

A transport proof must preserve the two games' acceptance probabilities and prefix query
costs through intermediate signing outcomes, adaptive stopping and possibly trace-decreasing
instruments. A purification argument needs an explicit abort outcome. Padding an adaptive
schedule requires a proof of its effect on the prefix counts used by the bound. Equivalently,
the Fourier invariant could be transported to VCVio's instrument semantics directly.
[Adaptive reprogramming in the QROM](https://arxiv.org/abs/2010.15103)

For deterministic pure-mode signing, repeated valid requests use the same framed message,
randomizer and digest. The joint stock comparison samples a finite independent memo indexed
by framed messages. The hash oracle remains a single raw table. The comparison accounts for
guesses at the secret key in coherent queries, signing randomizer aliases and the forgery's
terminal alias. The compressed experiment draws each memo value at its first valid request.
[Joint stock comparison](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalJointAdvantage.lean) ·
[Deferred signing experiment](../../HashSig/SLHDSA/SHAKE128s/Quantum/DeferredWire.lean) ·
[FIPS 205](https://csrc.nist.gov/pubs/fips/205/final)

A different valid signature on an already signed message can reuse its covered digest.
After charging guesses at unreleased values, the stock proof classifies an accepted
fresh message–signature pair relative to the canonical table. Fresh covered digests
receive the FORS bound. Structural deviations receive the addressed target-search bound. The classifier uses the submitted signature
and signing log, which remain classical under coherent oracle access.
[Forgery events](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalForgeryEvents.lean) ·
[Addressed target search](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalTargetSearch.lean) ·
[Repaired SPHINCS+ reduction](https://eprint.iacr.org/2022/346)

## Reproduction

```sh
lake build +HashSig.SLHDSA.SHAKE128s.Quantum.ForsCoverage
lake build +HashSig.SLHDSA.SHAKE128s.Statement.Theorems.QuantumStrongUnforgeability
lake build +HashSigTest.SLHDSA.QuantumMemoBenchmark
uv run --no-project --python 3.12 python scripts/slh-dsa/quantum-coverage.py
```

## One adaptive signing step

The signer looks up the framed message's randomizer in its memo table. On a miss it stores a
uniform 128-bit draw. It reads the digest at the resulting address from the same compressed
table as the adversary. In a basis in which only this cell is decompressed, the read selects
the ordinary classical answer and recompresses that cell. The theorem
`compressedOracle_readBranch` identifies every matrix coefficient with VCVio's coherent
oracle on a zero answer register. The incoming vector can have arbitrary correlations between
workspace and database. Squaring and summing over the register after the read retains
interference between filled and empty components. No measurement of previous queries is
inserted. `readMass_post` identifies the total covered mass after the read on each assignment
of the other cells.

A candidate is a filled cell outside the current and all earlier signing digest addresses.
Candidates with equal parsed digests are counted once. The theorem also permits excluding
malformed candidate addresses through the exclusion set. The raw table, including such cells,
continues to participate in all oracle operations. For each candidate view $v$, write $m(v)$
for the number of its still-missing leaves. The next signer must hit its 63-bit instance and
each missing 12-bit leaf. Conditional on an empty signer cell, the exact completion density
of that candidate is $2^{-63-12m(v)}$. This uses all 30 answer bytes, including the nine
bits omitted by the parser.

For a fresh memo entry, let $R$ range uniformly over the randomizers. For each assignment
of the other cells and each ledger, let $A$ be the union of the raw answers that complete
at least one prior candidate. Let $U$ be its density weighted by the squared incoming
empty-cell amplitude, summed over these assignments and averaged over $R$. Let $W$ be
the incoming occupied-cell weight at the selected address, averaged over $R$.
`activationMass_le` proves that the newly covered mass is at most $2(U+W)$.
Specifically, each squared database amplitude contributes to $W$ in proportion to the number
of randomizers whose address is occupied in that database. The factor two bounds coherent
interference. `readMass_empty` gives the exact density on a wholly empty cell.

The frozen assignments in this calculation are coordinates of a joint vector. The ledger may
depend on the classical history and the database may be entangled with arbitrary private
memory. The same pre-call vector is used for every possible new randomizer. On a memo hit
the stored randomizer is reused. A repeated read of a known answer is idempotent, and an answer
already disclosed cannot activate a new candidate. The proof records these facts as
`readBranch_repeat`, `chooseRandomizer_hit` and `replay_not_activating`. For other SHAKE roles,
`occupied_randomizers_le` bounds how many randomizers in a fresh frame's family can address
occupied cells. Earlier honest digests belong to disjoint families by
`Hashing.messageInput_injective`. A tweakable or secret-derivation input starts with
`PK.seed`, and a deterministic randomizer input starts with `SK.prf`. All of these honest
accesses together can charge at most two randomizer values for the new frame. This argument
continues to hold when the two keys coincide. It places no independence assumption on the
prior database.

### Test at the signature cap

Suppose at most $2^{48}$ randomizers address an occupied cell per supported database,
and at most $2^{48}$ distinct fresh candidate views occur on each relevant empty-cell fibre.
If all of those views are missing at least $m$ leaves, the sum of upper bounds for the
signers' activation charges across $2^{64}$ new frames is at most

$$
2^{64}\cdot 2\left(2^{48-63-12m}+2^{48-128}\right).
$$

| Minimum missing leaves | Completion charge | Occupied-address charge | Sum |
|---:|---:|---:|---:|
| 4 | 4 | $2^{-15}$ | $4+2^{-15}$ |
| 5 | $2^{-10}$ | $2^{-15}$ | $33/32768$ |

For a single fixed key, the raw-address accounting in `fresh_frame_bound` replaces the
occupied-family assumption in the table by an explicit provenance condition. Each supported
database can have up to $q_H$ exceptional cells beyond the honest input classes. At a nonzero
compressed-oracle matrix entry an adversary query adds at most one exceptional cell, while an
honest query contributes zero if its address is in an allowed class. This gives occupancy at
most $q_H+2$, increasing the signing charges in the table by at most $2^{-62}$ at the stated cap.
Lifting these local invariants through the complete signature experiment and controlling the
fresh candidate deficit distribution are separate steps. In particular, signing can move
candidates from five missing leaves to four. For an
average-case bound it suffices to control the *weighted number* in each deficit class.
With $C_m$ the average empty-cell-weighted number of candidates still missing $m$ positions
per call, the completion contribution at this cap is at most
$4\sum_{m=1}^{14} C_m/4096^m$. For example, a weighted mean of 1,024 candidates missing exactly one leaf would use the
entire unit bound from that class alone. The weights are those of the actual adaptive run. A repeat
or unused slot can be assigned zero activation when using a fixed cap.

There is a simple obstruction to using a uniform worst-case density at every step. Consider
a ledger with one previous disclosure, and 4,095 distinct fresh candidate cells with its
instance and thirteen of its leaves. Set their last leaves to the 4,095 other values.
A new signer reading a wholly empty cell activates some candidate exactly when it picks that
instance and a last leaf different from the disclosed leaf. The density is
$2^{-63}(4095/4096)$, so multiplying this worst-case one-step density by $2^{64}$ already
exceeds one. The Lean theorem `neighbour_charge_at_cap` checks this inequality on an explicit database
fibre excluding both signing addresses. This example specifies a conditional database configuration. Its reachability
weight under a budgeted adversary is precisely the kind of quantity an adaptive proof must bound.

### A backward potential for a fixed candidate

Fix a candidate view and an initial ledger. Let $V_n(d)$ be its probability of coverage after
$n$ future independent full raw answers, using the actual digest parser. At horizon zero this
is the coverage indicator. A fresh disclosure takes the mean of $V_{n-1}$ on the updated
ledgers. In this independent process, first completion at different steps is disjoint.
`sum_firstCompletion` proves that summing these probabilities gives $V_p(d)-V_0(d)$.
For an initially empty ledger and the SHAKE-128s digest distribution, the corresponding
fixed-target probability is the benchmark $\Gamma(p)$. No additional signing-cap factor enters
this identity. [Backward potential](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsPotential.lean)

There is also a signed drift estimate for an honest read of the compressed table. On a fixed
fibre, let $a$ be the input mass on the empty cell, $b$ the total occupied mass, and
$\sigma^2$ the variance of the next candidate value under a uniform raw answer.
`completionPotential_read_le` bounds the expected outgoing value, weighted by the actual
branch masses, by

$$
V_{n+1}(d)(a+b) + 2\sqrt{\sigma^2 a b} + b.
$$

This holds for arbitrary complex cell amplitudes, including interference between the two
sectors. A wholly empty cell satisfies equality with the first term. In the independent
process, `totalSigningVariance_eq` computes the expected sum of the successive conditional
variances as $V_p(d)(1-V_p(d))$. Both horizon identities refer to one fixed candidate.
For a coherent query, fix the address, other database cells, classical ledger $d$ and a
Fourier character of the response. Write $w(y)=V_n(d,\mathrm{parse}(y))$ and
$M_n(d)=\mathbb{E}_y w(y)$ for a uniform raw answer. In that fibre,
`completionPotential_query_le` bounds the increase of the square root of the occupied
candidate mass by $\sqrt{6M_n(d)}\,\|\psi\|$. The proof uses VCVio's bound on the
squared error in a filled row of the compressed query matrix. The identity
`meanCandidatePotential_succ` gives the averaging law for $M_n$ under an independent
disclosure. An honest signer reading an occupied cell can change the law of the ledger.
The adaptive proof lifts the fibre estimate to a score on all eligible addresses and
carries an auxiliary budget for $M_n$ at each query.
[Coherent query estimate](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsQuery.lean) ·
[Live continuation budget](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsLiveBudget.lean)

At $p=2^{64}$ and $q_H=2^{48}$, $2^{-15}+2^{-62}$ evaluates an occupied-family
contribution of the earlier activation bound under its provenance hypothesis. The
adaptive bound amortizes that charge by retiring the entire family at its first
signing read.
[Fresh signing budget](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsFreshBudget.lean)

### A concave score and a ledger threshold

For a probability $u\in[0,1]$, use the score $F(u)=u(2-u)$. It lies between
$u$ and $2u$ and agrees with the terminal indicator at zero and one. If
$w(y)$ is the next backward value and $\mu$ its uniform mean, then
$\mathbb E F(w)=F(\mu)-\operatorname{Var}(w)$. The variance of $F(w)$ is at most
$4\operatorname{Var}(w)$, since $F$ is $2$-Lipschitz on the unit interval.
With empty and occupied masses $a,b$, the drop in the mean score pays for
interference by the inequality

$$
-\operatorname{Var}(w)(a+b)+4\sqrt{\operatorname{Var}(w)ab}+b\le 5b.
$$

`coverageScore_read_le` proves a linear $5b$ charge for any backward value
with a uniform averaging equation. The candidate query charge in
`completionPotential_score_query_le` is $\sqrt{12M_n(d)}$ times the
incoming norm, since the mean of the scored candidate values is at most
$2M_n(d)$. A charge of $5b$ once per fresh frame would sum to
$5p(q_H+2)/2^{128}$ if the local provenance condition holds throughout the run.
The earlier $2^{-15}+2^{-62}$ figure uses the coefficient $2$ from the
local activation estimate.
[Signing score](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsPotential.lean) ·
[Query score](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsQuery.lean)

To control the mean at adaptive query times, stop a coverage comparison
when $M_n(d)$ first reaches a positive threshold $\tau$, where $n$ counts
remaining fresh disclosures. In the independent disclosure tree,
`mul_ledgerCrossingProbability_le` bounds crossing at any prefix by
$M_p(d_0)/\tau$. Until the threshold is reached, the backward probability of
crossing satisfies the same averaging equation. The theorem
`ledgerCrossingProbability_score_read_le` bounds its change at an honest
read by the same linear occupied-mass charge. On live branches below the
threshold the local coherent-query charge is at most $\sqrt{12\tau}$
times the norm.

A hybrid that adds $\sqrt{q_H\delta_i}$ across signing steps can lose a factor
$p$ after squaring by Cauchy–Schwarz, even when $\sum_i\delta_i=\Gamma(p)$.
The score permits a composition in which signing contributes linear charges.
For the fixed-projector certificate in `Potential.lean`, a port with rate and
additive leak both zero must satisfy its zero-commutator condition.

### Threshold-based diagnostic

The threshold estimate illustrates the loss from substituting a global cutoff for the
ledger-dependent $M_n$. The adaptive theorem stops at the load guard and uses $M_n$ itself
in the live continuation budget.

For each database, let $S$ contain the parsed views of every filled eligible address,
including already covered views. On one common independent disclosure tape, let $U_n(d,S)$
be the probability of crossing the threshold at any prefix or covering some view in $S$ by
the horizon. The observable assigns that database the single score $F(U_n(d,S))$.
An empty candidate set gives precisely the threshold event and has score at most
$2M_n(d)/\tau$ for $\tau>0$. A threshold crossing or an already covered eligible view gives
score one even if the adversary stops with unused signing budget.
[Joint event and boundary values](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsUnion.lean)

* **Fresh signing request.** The chosen address can contribute to the incoming score.
  The outgoing eligible set erases it for every answer and every recompressed cell content.
  Averaging over the actual answer, the whole joint workspace/database state, and a fresh
  uniform randomizer yields an additive score charge of $5(q_H+2)/2^{128}$. This SHAKE-128s
  specialization assumes a new framed message, its full raw address family, total incoming
  mass at most one, and the supported-database provenance invariant. Charging this term
  $2^{64}$ times at $q_H=2^{48}$ gives exactly $5/2^{16}+5/2^{63}$, about $2^{-13.68}$.
  [Signing theorem and arithmetic](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsUnionSigning.lean)
* **Coherent query.** Inserting a view increases the joint probability by at most its own
  backward coverage. The proof splits off the score of the other cells and applies the
  character-block bound to the increment. Summing the blocks and undoing the response
  Fourier transform gives an increase of at most $\sqrt{12\tau}$ times the incoming norm
  in the **square root** of the scored mass. This holds for the full compressed addition
  oracle with a spectator workspace and branch-dependent live ledgers.
  [Workspace query theorem](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsUnionQuery.lean)
* **Terminal digest read.** At a classically selected eligible address, the square root of
  the mass of covered answers is at most the square root of the incoming joint scored mass
  on the fibre plus $\sqrt{\tau}$ times its empty-cell amplitude magnitude. The hypothesis
  is zero amplitude on the empty symbol after decompression, as required for a total raw
  table. The empty compressed cell satisfies it, and an honest read and a phase query
  preserve it locally. This theorem applies with unused signing budget.
  [Terminal read and cell validity](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsUnionRead.lean)

### Composition in the stock game

The finite analysis domain contains the digest addresses of every valid terminal frame,
including addresses outside the direct-query window. The nonce cache agrees with the
signature bytes in the stock signing log. The stopped-run induction carries the ledger,
recorded answers and unsigned-frame occupancy on actual unnormalized branches.
At the first load crossing, the guard budget pays the full trace. On branches inside the
guard, the two continuation budgets pay direct queries and the terminal digest read.
[Terminal provenance](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsNonceLog.lean) ·
[Actual crossing bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsGuardBudget.lean) ·
[Whole-run bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsSecurity.lean)

The example of an honest read completing a previously queried candidate also explains
why the fixed-projector estimate cannot hold the database label constant across signing.
The adaptive proof uses a ledger-dependent union score and an auxiliary mean bound.
Section 7 of the pinned SHRINCS analysis describes a compressed-oracle route with
an additional hypothesis whose statement is unavailable there.
[SHRINCS analysis, §7](https://github.com/SHRINCS/Security-Analysis/blob/f3bc554db17b4158a977fe867428ce4534ef42a4/SHRINCS-Security-Analysis.pdf)

For a different valid wire signature on a previously signed request with the same randomizer,
`SameRandomizer.fault_of_fips205_wire` applies the stock FIPS verifier and signer and derives a FORS collision or a hypertree fault for one fixed
raw function. It compares the forged wire bytes with exactly the deterministic signing response.
Both branches are properties of the submitted signature relative to the honest key and tree.
Producing the honest comparison data has a cost for a reduction. A component game must also
offer the challenge access required by that reduction. For example, the EasyCrypt WOTS-TW
experiment supplies a collection oracle and a separate challenge interface, and the FORS game
specifies a particular signing oracle. The fixed-table inclusion assigns no success probability
or query budget to those component games.
[Hülsing–Kudinov, §§5–8](https://eprint.iacr.org/2022/346)

```sh
lake build HashSig.SLHDSA.SHAKE128s.Quantum.ForsUnionSigning
lake build HashSig.SLHDSA.SHAKE128s.Quantum.ForsUnionQuery
lake build HashSig.SLHDSA.SHAKE128s.Quantum.ForsUnionRead
lake build HashSig.SLHDSA.SHAKE128s.Quantum.SigningAddresses
lake build HashSig.SLHDSA.SHAKE128s.Quantum.ForsProfileExample
lake build HashSig.SLHDSA.SHAKE128s.Quantum.SameRandomizer
```
