# A work and depth comparison for SHAKE-128s

FIPS 205 assigns SHAKE-128s to Category 1. The question here is what
attack-cost evidence can be derived for the formal model. The quantum theorem
covers one key, deterministic pure-mode signing, classical signing attempts,
and a shared ideal 30-byte SHAKE256 prefix oracle. The theorem is uniform in
the finite byte window `B` for direct hash inputs. The comparison below
uses a success probability of one half and at most $2^{64}$ signing attempts.
[FIPS 205, Table 2 and §11](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53) ·
[Quantum bound](https://github.com/Verified-zkEVM/VCVio/blob/28871c55b/HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeability.lean)

## Summary

- **FORS live score through one batch.** A paper argument, backed by toy
  checks, preserves the serial FORS live-score constant through one bare
  compressed batch. In the tested model the batch constant is $C_b=1$, with
  a uniform charge per eligible slot. The transfer to the full projected
  signing game is open, and nothing in this argument is checked in Lean.
  See "FORS live score through a batch" below.
- **Shallow depth at the Song price.** It is open whether a parallel proof
  clears the modeled half-success AES cost at $D=2^{64}$ and the Song price.
  If the serial constants carry over to batches unchanged, the projected
  bound has 0.169 bits of coefficient headroom and 0.167 bits of work
  headroom there. Other prices and the depth $2^{40}$ need smaller
  coefficients or further terms. See "Shallow depth" below.
- **Calculator and depth map.** The
  [cost calculator](../../scripts/slh-dsa/category1-cost.py) compares the
  classical and quantum bounds with AES-128 work and depth references. The
  [depth map](../../scripts/slh-dsa/category1-shallow-depth.py) gives the
  coefficient ceilings, additive terms and headroom of a bound linear in
  rounds times points.
- **Checked corollaries.** The classical gate-cost corollary is #1454, the
  quantum gate-cost corollary is #1508, and the serial result at
  $D=2^{96}$ is the serial PR stack #1489–#1499 (overview #1499). See
  "Checked cost corollaries" below.

## Reference costs and initial results

NIST's 2022 signature call compares Category 1 with AES-128 key search.
It gives $2^{143}$ classical gates and about $2^{157}/D$ quantum gates in
the depth-limited regime, where $D$ is the maximum logical circuit depth.
Jaques et al.'s Table 13(a) gives the published high-success quantum figures.
At $D=2^{96}$ the full search fits and its quoted cost is $1.34\cdot 2^{83}$
gates. Extending $2^{157}/D$ to that depth would give $2^{61}$ gates.
The $2^{170}/D$ estimate is from the earlier call.
[NIST 2022 call, §4.B.3](https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/call-for-proposals-dig-sig-sept-2022.pdf#page=17) ·
[Jaques et al., Tables 8 and 13(a)](https://arxiv.org/abs/1910.01700)

The [calculator](../../scripts/slh-dsa/category1-cost.py) uses the classical
`jointWorkBound` and the quantum `slhDsa_qrom_sufCma_le_closed` formula.
Its half-success AES estimate uses Jaques et al.'s two-pair phase oracles
in a unique-key Grover model. It counts elementary logical gates with equal
weight, uses full logical depth and power-of-two partitions, and omits
diffusion, communications and final candidate checking. The classical row
uses NIST's quoted $2^{143}$ reference directly.
[Calculator output](parallel-qrom-evidence/category1-comparison.txt)

The classical theorem gives a first corollary independent of the parallel
proof stack. At half success the adversary needs a joint cap above $2^{126}$.
Reserve $s+3929$ for signing attempts and final verification before pricing
direct hash calls. With $s=2^{64}$, a charge of at least 131,073 gates per direct
call suffices to reach the quoted classical cost. A literal Boolean circuit
for a Keccak permutation uses 192,086 gates in a unit XOR, AND, NOT model
with free wiring. That is about 0.55 bits above the threshold. A gate basis
and a lower charge still need justification for an attack-cost claim.
[Classical theorem](https://github.com/Verified-zkEVM/VCVio/blob/28871c55b/HashSig/SLHDSA/SHAKE128s/Statement/Theorems/StrongUnforgeability.lean) ·
[FIPS 202, §3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf)

### Quantum price thresholds

Charges $g$ and $d$ are per call to the game's XOR oracle. A Grover phase
step on a concrete circuit computes the hash, marks, and reverses the
computation. In the oracle model the same step makes two calls, one to
write the hash and one to erase it. A per-call charge above half the cost
of a phase step would therefore exceed the cost of the generic search step
it calibrates.
The sensitivity rows assume half that implementation price per call, rounded down
in gates and depth. This calibration supplies neither a gate lower bound for
arbitrary adversaries nor a bound on overlapping circuit layers.

Write $W(D)$ for the larger of the literal NIST estimate and the modeled
half-success AES cost. The point-only theorem implies probability below
one half at gate budget $W(D)$ when $\lfloor W(D)/g\rfloor$ is below
3,173,596,598,144,243,101. The calculator gives the minimum integer charge
using the full reference budget. The sufficient Lean cap
`qromHalfSuccessQueryCap` of #1508 rounds that number down to
3,173,500,000,000,000,000, which gives a slightly larger sufficient charge.

| Depth cap | Literal NIST | Modeled half-success AES | Minimum per-call charge, numerical cap | Sufficient per-call charge, Lean cap |
| --- | ---: | ---: | ---: | ---: |
| $2^{40}$ | $2^{117}$ gates | $2^{116.423}$ gates | $2^{55.539}$ gates | $2^{55.539}$ gates |
| $2^{64}$ | $2^{93}$ gates | $2^{92.423}$ gates | 3,120,598,353 gates | 3,120,693,340 gates |
| $2^{96}$ | $2^{61}$ gates | $2^{82.417}$ gates | 2,034,952 gates, about $2^{20.96}$ | 2,035,014 gates |

In the depth-limited region, with per-call charges $g$ and $d$, an upper bound $a+cRQ/2^{128}$ would be
below one half at the literal NIST budget if
$gd>c\cdot 2^{30}/(1-2a)$. The modeled half-success AES cost at $2^{40}$
and $2^{64}$ alone gives $gd>c\cdot 2^{29.423}/(1-2a)$. For arbitrary
depth caps the calculator uses the exact point and round caps
$Q=\lfloor W(D)/g\rfloor$ and $R=\min\{Q,\lfloor D/d\rfloor\}$. These thresholds
presume that all other contributions fit within $a$.

### Circuit estimates

The calculator has no single default quantum price. The examples count
elementary Clifford and T gates and full logical depth. A phase step loads
one fixed-length padded block, computes Keccak, XORs the 240 output bits
into the answer register, and reverses the computation. This estimates
particular implementations for a fixed input length. Each oracle call is
charged half of it. A lower gate or depth charge across arbitrary attacks
remains a separate hypothesis.

| Circuit estimate | Phase-step gates | Phase-step depth | Per-call charge $(g, d)$ | Ceiling on $c$ at $2^{40}$ and $2^{64}$ before other terms |
| --- | ---: | ---: | ---: | ---: |
| Out of place, relative-phase Toffoli | 1,109,532 | 2,067 | 554,766, 1,033 | 0.53 |
| Out of place, exact Toffoli | 1,570,332 | 2,931 | 785,166, 1,465 | 1.07 |
| Song et al., expanded and cleaned | 2,491,932 | 8,019 | 1,245,966, 4,009 | 4.65 |
| Amy et al., compute and uncompute | 68,063,770 | 20,259 | 34,031,885, 10,129 | 321 |

The two out-of-place estimates retain intermediate states. They use fresh
targets for the Boolean operations of FIPS 202 and three disjoint groups
of Toffolis per $\chi$ layer. A relative-phase Toffoli suffices because the
adjoint after copying the result cancels the input-dependent phases.
The Song estimate expands the published Toffoli count and budgets the full
logical depth by composing the stages in Algorithm 2. The reported
Table 3 depths do not directly give the expanded depth. The Amy row is a
historical reference. Its inverse-$\theta$ work comes from an
in-place implementation with a small qubit budget.
[FIPS 202, §3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf) ·
[Maslov, Fig. 3](https://doi.org/10.1103/PhysRevA.93.022311) ·
[Song et al., Algorithm 2 and Table 3](https://doi.org/10.3390/app13063558) ·
[Amy et al., §6 and Table 2](https://arxiv.org/pdf/1603.09383#page=13)

At $2^{96}$, the point-only bound is 1.88, 1.37 and 0.71 bits below the
modeled AES work at the relative-phase, exact-Toffoli and Song prices. The
historical Amy sensitivity row clears the same benchmark by
4.064 bits if its higher price is assumed.

At the relative-phase price, the shallow ceiling is below the unique-mark
search coefficient $8/\pi^2\approx0.81$ in call units against the literal
NIST figure (0.53) and the power-of-two AES estimate (0.80). Against
`AES_any`, an AES estimate that allows any whole number of partitions and
matches the continuous calibration $8/\pi^2$, the shallow ceilings are 0.99,
1.99 and 8.63. For the generic search problem, a zero-intercept bound $cx$
needs $c\ge1$ (see "Shallow depth" below). Applying this to the forgery game
needs a game-specific argument. The exact-Toffoli and Song ceilings are
above 1, and the relative-phase ceiling of 0.99 is below it.

The coefficients of the existing proofs, 4 for the generic parallel hybrids
and about 6.13 for the serial proof, are above all three relative-phase
ceilings. At $2^{96}$ the ceilings without a FORS term are 1.26, 2.52 and
6.33. Subtracting the current FORS envelope, even when FORS is bounded
outside the comparison, lowers the relative-phase ceiling to 0.80. That
limit comes from the current envelope, not from query-count proofs in
general. Applying a search limitation to the signature game would require
a forgery reduction with its success probability and resource costs
established at these budgets.

### Matched-success search comparison

The calculator reports work gaps in bits against the modeled half-success
AES search. It also reports the coefficient gap $\log_2(c/c_{\max})$ for a
projected round-point bound. A positive coefficient gap means the proposed
coefficient exceeds the ceiling. The literal NIST budget remains visible
as a separate reference without success normalization. It is 0.58 bits
larger than the half-success AES estimate in the two shallow rows, and 0.89
bits larger than the any-partition estimate `AES_any`.

For a unique marked point, partition the search space into $P$ equal pieces
and run $r$ Grover iterations in each piece. The calculator uses powers of
two for $P$ and whole iteration counts. The power-of-two restriction raises
the shallow AES estimate by 0.32 bits, so the calculator also reports
`AES_any` with any whole $P$ and the coefficient ceiling `c_any` against it. With $N=2^{128}$, the small-angle
half-success comparison gives $r^2 P\approx\pi^2N/64$. The coefficient
$32/\pi^2\approx3.24$ calibrates half success in **phase iterations**. A
phase predicate for a 128-bit hash equality takes two calls through the
game's XOR oracle. In those query units the corresponding coefficient is
$8/\pi^2\approx0.81$. A direct concrete circuit can instead compute the
hash, mark the phase and reverse the computation. Its cost is comparable to
one clean hash evaluation plus the equality test.
[Jaques et al., §2.3 and §3.4](https://arxiv.org/abs/1910.01700)

One signing reply gives a scheme-specific strong-forgery search in the
ideal model. Choose a WOTS+ chain entry with at least one verification step
remaining. The first checksum digit is at most one: the checksum is at most
480 and is shifted left by four bits before it is split into three base-16
digits, so its chain always has verification steps remaining. At that step's fixed
address, look for a different input that produces the same next chain
value. Substituting it preserves the verifier's chain endpoint and changes
the signature on the signed message.

The search excludes the honest input. Its remaining marks follow a
binomial law in the ideal hash slice, which the calculator approximates
with a Poisson law for each partition. The phase columns price the two
equality tests of each iteration. The full column adds setup hashes,
checks for measured candidates and diffusion. Classical collection of
candidates is left outside the estimate. This search assumes one classical signing reply and the
random-slice success model. Its concrete SHAKE success remains unverified.
[FIPS 205, Algorithms 5 and 8](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf)

A single slice has no alternative input with probability about $e^{-1}$,
which raises the cost of reaching half success. One signature exposes 35
chains in each of seven layers at distinct addresses. Searching $T$ chain
values together puts the target index in superposition. The joint space is
$T$ times larger and has about $T$ marks, so the density is unchanged while
the chance of no mark falls to $e^{-T}$. Each step then loads and unloads
the indexed address and chain value. The calculator prices that lookup with
a decoder of depth $\log_2 T$ and tries $T$ from 1 to 128.

The phase columns compare predicate-evaluation estimates. The AES
denominator omits diffusion, setup and final candidate checks. The WOTS
full column includes those costs on the signature side, using the same AES
denominator. Its gap is an asymmetric sensitivity estimate. Powers-of-two partitions
on both sides can move an individual row by up to about half a bit.

At the cheaper relative-phase prices, the unique-mark estimate lies 0.31
bits above modeled AES at depths $2^{40}$ and $2^{64}$ and 0.32 bits above
it at $2^{96}$. A WOTS search over 16 chain values of one signature lies
0.42 bits above at the shallow depths and 0.34 bits above at $2^{96}$.
Searching one chain value costs 1.14 and 0.62 bits above. Against the
literal NIST budget, which is 0.58 bits larger at the shallow depths, the
unique-mark and 16-value estimates lie 0.27 and 0.16 bits below.

With any whole number of partitions on both sides, the unique-mark row lies 0.29
bits above at shallow depths. These margins agree with the coefficient
ceilings: at $2^{96}$, $0.81\cdot2^{2\cdot0.316}\approx1.26$, the
relative-phase ceiling without a FORS term. For each partition count, the
WOTS search uses the first iteration count that reaches half success. A grid
scan finds it, because the success curve need not be monotone. At large
depth, the point-only lower bound at the same prices lies 1.88 bits below
modeled AES. In the shallow rows it is more than eleven bits below.

## Query semantics and prices for a parallel model

A priced parallel-oracle model has $Q$ direct points in $R$ nonempty rounds
and charges $gQ\le G$ and $dR\le D$, where $g$ and $d$ are per-call charges
of at most half a phase step. Local operations are free and charged rounds
are sequential. The model must also state how it treats classical direct
calls at adaptive boundaries, and count them in `Q`. Empty batches either
cost nothing, with a lemma relating the nonempty count to execution, or are
excluded by a positive-width requirement. Counting an empty batch as a
charged round needs a separate assumption. A width limit on coherent
registers still leaves the classical hash-input window to check.

PolyFun provides pathwise rolling budgets in `IFreeM.IsRollBound`.
QuantumFoundations supplies register framing and subinstrument semantics.
VCVio's `IsPointBound`, `IsTotalQueryBound`, and `run_sequentialize` provide
the budget and semantic interfaces. The checked fixed-target preimage probe
converts a rolling budget into point and round limits under its explicit
charges. The preimage theorem comes from #1190 and the sequentialization
theorem from #1188. The model does not schedule gates. A gate schedule
would need a specific circuit and a check of its resources.
[PolyFun budgets](https://github.com/Verified-zkEVM/PolyFun/blob/0e115dce9/PolyFun/IPFunctor/Free/Bound.lean) ·
[QuantumFoundations framing](https://github.com/lean-crypto-foundations/QuantumFoundations/blob/5ecbeec20/QuantumFoundations/SubInstrument/Subsystem.lean) ·
[Round and point bounds](https://github.com/Verified-zkEVM/VCVio/blob/28871c55b/VCVio/Quantum/Comp/RoundBound.lean) ·
[Lean probe](parallel-qrom-evidence/runtime-budget-probe.lean.txt)

## Audit of the depth-sensitive proof

Write $N=2^{128}$, $v=3929$, and $\Gamma=20732504062/2^{168}$. A
depth-sensitive proof has to serialize batch slots against the shared table
to recover the present theorem at the same point cap. It has to preserve the
winning observation, the classical signing log, and the hash-input window.
At the batch boundaries it needs transition estimates that allow entangled
and repeated addresses. A root loss bounded by $K\sqrt k$ in a batch of
width $k$ sums to at most $K\sqrt{RQ}$ by Cauchy–Schwarz.
[Parallel compressed-oracle bounds](https://arxiv.org/abs/2010.11658) ·
[Closed theorem](https://github.com/Verified-zkEVM/VCVio/blob/28871c55b/HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeability.lean#L112)

| Term in the current bound | Batched counterpart and the proof it needs |
| --- | --- |
| Final memo comparison, amplitude $2Q/\sqrt N$ | $2\sqrt{RQ/N}$, from one disagreement-weight bound per batch on the shared table. The observations must be preserved across signing boundaries. |
| Structural comparison, $(2Q/\sqrt N+\sqrt{v/N})^2$ | The batch estimate applied to the adversary contribution, with the terminal verifier read count and freshness premises kept. |
| Setup $1/N+2^{-165}$, unopened verifier charge $v/N$, signing alias charge $(s+1)/N$ | The same charges through the batched game, with the same key, separation event, and signing log. |
| FORS load-guard floor $2^{-59}$ and point reserve $5Q/N$ | Both charges retained, with their invariants verified at batch boundaries. |
| FORS live growth, $(\sqrt{12}Q+1)\sqrt{2\Gamma+5Q/2^{219}}$ | $\sqrt{12RQ}+1$ in the first factor, from a live-score estimate for a batch followed by one honest signing read. The auxiliary occupancy term is tracked separately. |

At the out-of-place prices the current FORS bound alone exceeds one at
$D=2^{40}$ and $D=2^{64}$. Replacing only the live-growth factor leaves a term
$60RQ^2/2^{219}$. At the literal NIST budget that term is about
$2^{12.73}$ at $D=2^{40}$ for the relative-phase example and $2^{8.44}$ at
the Song price. A batch lemma
therefore has to bound live score and occupancy jointly through repeated
addresses and the next honest signing read.
[FORS live budget](https://github.com/Verified-zkEVM/VCVio/blob/28871c55b/HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/LiveBudget.lean)

### Occupancy through a batch and signing read

For fixed phase controls, group the response characters by their address.
The corresponding database block is a tensor product of one cell operator
per address. Repeated slots compose by character addition. An address
whose sum is trivial acts as the identity. From an empty database, every
supported output has one occupied cell per nontrivial grouped character.
In particular, a single width-$k$ batch of distinct addresses can fill
$k$ cells. Counting rounds in place of occupied cells would lose these
states.

The same occupancy formula applies when the tuple of phase controls is
in superposition with the workspace and the database starts empty. The
honest read preserves the occupation count outside the retired family.
The checked identity gives the retained count as the expectation of the
number of active addresses outside that family. A general live-score
bound from an arbitrary incoming database still needs a batch transition
estimate.
[Lean occupancy probe](parallel-qrom-evidence/fors-batch-occupancy.lean.txt) ·
[Probe validation](parallel-qrom-evidence/validation.md)

For an arbitrary incoming mixed state of trace $t$, let $O$ be its
unnormalized expected number of occupied cells in the unsigned-frame mask.
A width-$k$ call to the compressed runtime leaves at most $O+kt$ in that
mask. This includes repeated addresses. For a subsequent honest read with
a fixed fresh frame and a uniform nonce from a set of size $N$, the scaled
backward-mean estimate pays at most $5b(O+kt)/N$ in addition to the incoming
scaled mean times $t$. Here $b>0$ bounds every possible successor mean.
The corresponding candidate estimate pays $5(O+kt)/N$ in addition to the
candidate score immediately after the batch. Bounding that last score in
terms of the state *before* the batch is the open query estimate.
[Mixed-state batch and signing lemmas](parallel-qrom-evidence/fors-batch-signing.lean.txt)

The occupancy payment can exceed the actual bias in the digest read. On a
single response Fourier block, any list of queries to the selected cell
multiplies the post-state for answer $y$ by a phase of modulus one. Its
answer probabilities are unchanged. One nontrivial label applied to an
empty cell gives occupancy one and a uniform digest. Coherently recombining
two labels can give a different result. In the checked bit example the
retained branch has joint mass $1/2$ for digest zero and zero for digest
one. Any refinement that conditions on the adversary's choice of signing
frame must account for such interference.
[Honest-read identities and two-path example](parallel-qrom-evidence/fors-phase-read.lean.txt)

A smaller signing charge can come from scoring the backward mean by
instance. Let $u_i(y)$ be the contribution from targets at instance $i$
after disclosure $y$. It includes the probability $2^{-63}$ that a random
target has instance $i$. The per-instance version of the guarded
41-leaf moment would bound $u_i(y)$ by $B=2^{-154}$. Its numerator is the
same as for the full mean, and its denominator is $2^{231}$ before the
sum over instances. The existing proof takes the sum over all instances
before applying its concave score.

Apply the concave score $f(u)=2u-u^2/B$ to each $u_i$ and sum. Relative
to the same ledger with no new disclosure, a response increases only
the score of its own instance. After subtracting the baseline, the sum
of scores therefore lies in $[0,B]$. The nonnegative increments have
disjoint support, so their pairwise covariances are nonpositive. The
variance of the sum of scores is bounded by the sum of the variances.
Since $f$ is 2-Lipschitz on $[0,B]$, that variance is at most
$4\sum_i\operatorname{Var}(u_i)$. The Jensen gap is exactly
$\sum_i\operatorname{Var}(u_i)/B$. Normalizing the score by $B$ fits the
honest-read drift estimate with an occupied-mass charge $5B$.

The checked probes cover the decomposition of the mean, the restriction of
each disclosure to one instance, disjoint variance, and the honest-read
interference inequality. The per-instance moment and its transport
through the run remain proof obligations. If this reduces the auxiliary
charge by $2^{63}$, the projected occupancy contribution at the cheaper
price, depth $2^{40}$ and the literal NIST budget moves from about
$2^{12.73}$ to $2^{-50.27}$.
This uses the same point reserve and the proposed round-point live-score
growth estimate.
[Lean variance and signing-read probe](parallel-qrom-evidence/fors-signing-variance.lean.txt) ·
[Guarded load moment](https://github.com/Verified-zkEVM/VCVio/blob/28871c55b/HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Scores/Load.lean#L247)

The outer hybrids also need a sharper comparison at these prices. At
$D=2^{96}$ the projected coefficient ceilings in call units are 1.26 and
2.52 at the out-of-place prices and 6.33 at the Song price. Tight Grover
search has $c\approx0.81$ in the same units. Write $x=RQ/2^{128}$. With a
charge of $2\sqrt{x}$ for each comparison, the composition of the theorem
in the library gives $(\sqrt{(2\sqrt{x})^2}+2\sqrt{x})^2=16x$ with FORS and
residual charges set to zero. This coefficient exceeds all three price
ceilings. The occupancy improvement addresses only the FORS contribution
within that composition. The serial sections below record which
observations each comparison protects and whether one comparison can
protect both.

### Serial comparison at depth $2^{96}$

The first comparison starts from the full canonical overlay with the patched
PRF_msg slice. It couples signing responses by stopping at a matching
signing nonce and compares to the open overlay with an independent memo.
Its terminal event tests full verification and charges the forgery nonce
alias. Its direct-query budget already combines two supports. A query with
the public-seed prefix can guess an unopened graph value. A query off that
prefix can guess the memo key. The same open arrival state pays for either
case.
[Stock-to-open comparison](https://github.com/Verified-zkEVM/VCVio/blob/28871c55b/HashSig/SLHDSA/SHAKE128s/Quantum/Memo/JointAdvantage.lean#L306) ·
[Joint query charge](https://github.com/Verified-zkEVM/VCVio/blob/28871c55b/HashSig/SLHDSA/SHAKE128s/Quantum/Memo/JointDisagreement.lean#L491)

The second comparison runs the same open program with a uniform base table
sampled as a target-avoiding table plus independently drawn marked labels.
Its terminal event checks whether the full verifier reads a marked address.
The two verifier traces agree up to their first marked read. On separated
setups, the signing digest addresses have no structural target, so both
runs give the same signing response. The terminal marked-read incidence is
paid separately from the direct-query charge.
[Structural target search](https://github.com/Verified-zkEVM/VCVio/blob/28871c55b/HashSig/SLHDSA/SHAKE128s/Quantum/Structural/TargetSearch.lean#L184)

All structural targets have the public-seed prefix. The memo slice is
disjoint from both structural supports when its key differs from the public
seed. A structural input can be canonical under one hidden cell assignment
and deviate under another. At a fixed input, the unopened-cell guess and the
matching response on a deviating input can together have incidence above
$1/N$. Also, an avoiding answer can give information about the forbidden
graph label even when that label is unopened. The Boolean examples in the
probe check both failures. Replacing the current open base with the existing
target-avoiding base would lose the redraw invariance used to charge
unopened guesses.
[Lean serial hybrid probe](parallel-qrom-evidence/slh-dsa-serial-hybrid.lean.txt) ·
[Open arrival redraw](https://github.com/Verified-zkEVM/VCVio/blob/28871c55b/HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Comparison/RankPrefix.lean#L149)

One reference construction preserves that invariance locally. Parse the
parent from the input and select its output as a forbidden value only once
the parent is available. The selector can ignore whether the input carries
honest child values. Lean checks that both the selector and the resulting
open oracle are invariant under a redraw of any unavailable cell.

A full comparison still needs a weighted incidence bound across the
release of a parent whose addresses may have been queried earlier. An exact
avoiding row needs additional sampling randomness if the only initial
randomness is one uniform 30-byte answer. The number of allowed
answers, $(2^{128}-1)2^{112}$, does not divide $2^{240}$. Alternatively,
conditioning a uniform row to avoid the prefix has total variation distance
$2^{-128}$ on that row. Applying either construction across adaptive coherent
queries requires a bound for the joint run. The probe shows how
choosing which prior reply to revisit can defeat a fresh-incidence estimate.

The current target event also allows an arbitrary deviating collision from
the full verifier trace. To strengthen it, start at the public root and
look for a deviating query at an available parent. The probe proves that
when the verifier reads a canonical input on a trace without an unopened
match, all children of that input are available in the terminal ledger.
[Verifier classification](https://github.com/Verified-zkEVM/VCVio/blob/28871c55b/HashSig/SLHDSA/SHAKE128s/Quantum/Classification/VerifierClassification.lean#L339)

At the modeled half-success AES budget of 6,458,115,787,070,335,784,871,420
gates, charge each call half a phase step, set $Q=\lfloor G/g\rfloor$, $x=Q^2/2^{128}$, and let $F$ be the
current closed serial FORS envelope. The models below retain the existing
verifier, alias, and setup allowances. Write $v=3929/2^{128}$,
$A=(2^{64}+1)/2^{128}$, $e=2^{-128}+2^{-165}$, and $V=2v+A$.
The nested columns use $(\sqrt{F+V}+\lambda\sqrt{x})^2+e$.
The last column evaluates $F+(\sqrt V+2\sqrt{x})^2+e$.

| Charge calibration | Current upper bound | Nested, $\lambda=\sqrt8$ | Nested, $\lambda=2$ | FORS outside the comparison, $\lambda=2$ |
| --- | ---: | ---: | ---: | ---: |
| Out of place, relative phase | 6.728 | 4.882 | 2.845 | 1.773 |
| Out of place, exact Toffoli | 3.359 | 2.437 | 1.420 | 0.885 |
| Song, expanded and cleaned | 1.334 | 0.968 | 0.564 | 0.352 |

These are algebraic projections. The $\sqrt8$ column corresponds to
one comparison with per-rank incidence $2/N$ and the existing factor-four
bound on squared Kraus differences. At the two out-of-place prices,
$4x$ alone exceeds one half, so even a single charge of $2\sqrt{x}$ with
FORS bounded separately fails there. Within this composition, those rows
need a comparison close to tight Grover search. At the Song price, $\lambda=2$ fails with FORS under
the same square root and succeeds with FORS bounded outside it. Under the
root, its nested coefficient on $\sqrt{x}$ must be below approximately
1.844 at the current FORS value. With coefficient 2 the FORS allowance is
about 0.0211, compared with the current 0.0357. Disjoint terminal
classifications alone give no separate FORS bound. With this envelope, a
proof at these prices has to control the FORS contribution after the memo
coupling or prove a tighter joint transition inequality.
[Probe validation](parallel-qrom-evidence/validation.md) ·
[Current per-call figures](parallel-qrom-evidence/serial-joint-envelope.py)

### Two tests for a common reference table

For a stock unary graph node, fix the parent value and a candidate input. When
its candidate digest equals the true child, the canonical target is absent.
For every other child digest, the target equals the same fixed parent value.
With an unopened child and an independently uniform truncated base answer,
exactly $2N-1$ of the $N^2$ pairs give a child guess or a structural match,
where $N=2^{128}$. This is a row incidence under a specified product law.
A comparison of quantum states still has to account for query weights.

Deferring avoidance until the parent is released gives a second test. Suppose
$k$ distinct rows with independent uniform truncated answers were read before
release, independently of the parent value. Of the $N^k$ possible answer
tuples, exactly $N^k-(N-1)^k$ contain the parent value. On each such tuple,
enforcing avoidance on all those rows must change at least one earlier answer.
The count gives a consistency test for classical reads across release. A
proof for adaptive coherent queries needs to control the change in their joint
state without recording each query. The Lean probe proves the stock unary
target identity and both finite counts.
[Reproducible Lean probe](parallel-qrom-evidence/serial-joint-row.lean.txt)

For the nested envelope, the limiting coefficients $c=\lambda^2$ are
0.20050, 0.83380 and 3.39971 at the relative-phase, exact-Toffoli and Song
prices. With FORS outside the square root they are 0.80296, 2.06235 and
5.88046. Tight Grover search has $c=8/\pi^2\approx0.81$ in call units. At
the relative-phase price the separate-FORS ceiling with the current $F$ is
slightly below this calibration, and a smaller $F$ changes the ceiling. At
the exact-Toffoli price the displayed ceiling is about 2.5 times the
unique-mark coefficient.

At the Song price $c=4$ suffices only with FORS bounded outside the
comparison. The diagnostics use the actual closed FORS envelope, which is
the score at $\kappa=1$, and the integer query cap at the modeled AES
budget. The serial projection of about 0.486 at the Song price is a
different calculation. It uses the $\kappa$-parameterized FORS score of
#1469 with a weighted domain split, and its total coefficient threshold is
the FORS-free ceiling of 6.33. In the nested form the charge term is
0.4839 and the additive term about $2^{-19}$, and their cross term brings
the total to about 0.486. The serial PR stack #1489–#1499 (overview
#1499) proves the serial bound in Lean as `slhDsa_qrom_sufCma_serial_lt_half`.
Its certificate `closedForm_queryCap_lt_half` bounds the closed form by
$(14/10^4+69565/10^5)^2<0.4859$.
[Reproduce the coefficient limits](parallel-qrom-evidence/serial-joint-envelope.py)

## Shallow depth: bounds linear in rounds times points

The depth caps $2^{40}$ and $2^{64}$ were tested against an upper bound
$a+cx$ with $x=RQ/2^{128}$, $Q$ direct calls in $R$ nonempty rounds,
$Q=\lfloor W/g\rfloor$ and $R=\min\{Q,\lfloor D/d\rfloor\}$. Each call is
charged half a phase step at one of the four circuit prices above. Each
cell below lists the literal NIST, `AES_half` and `AES_any` budgets in that
order. All these rows have $R<Q$, so $x$ depends only on $D\cdot W$ and the
ceiling $(1/2)/x$ with $a=0$ is the same at both depths.

The other columns
take a parallel version of the serial bound in its nested form
$(\sqrt A+\sqrt{(J+c_F)(1+\nu)x})^2+2^{-128}+2^{-165}$, where $A$ is the
additive part. These two columns give the ceiling on $J+c_F$, that is,
the ceiling on the coefficient of $x$ divided by $1+\nu$. The first column
is on the scale of the whole coefficient, $(J+c_F)(1+\nu)$. At the Song price
and $2^{64}$, $A$ is about $2^{-18}$ to $2^{-16}$. Since $Q$ is $2^{24}$
larger at $2^{40}$, there $A$ exceeds one half at the first three prices
unless the auxiliary occupancy uses the per-instance moment and the live
terminal is charged per round. The last column assumes both.
[Depth map](../../scripts/slh-dsa/category1-shallow-depth.py) ·
[Depth map output](parallel-qrom-evidence/category1-shallow-depth.txt)

| Per-call price | $a=0$, both depths | $A$, $D=2^{64}$ | $A$, $D=2^{40}$, per-instance |
| --- | ---: | ---: | ---: |
| Out of place, relative phase | 0.534 / 0.796 / 0.990 | 0.510 / 0.771 / 0.964 | 0.516 / 0.772 / 0.962 |
| Out of place, exact Toffoli | 1.071 / 1.598 / 1.988 | 1.041 / 1.565 / 1.954 | 1.039 / 1.554 / 1.936 |
| Song, expanded and cleaned | 4.652 / 6.938 / 8.631 | 4.593 / 6.871 / 8.558 | 4.530 / 6.772 / 8.435 |
| Amy et al., compute and uncompute | 321 / 479 / 596 | 320 / 477 / 594 | 317 / 473 / 589 |

The coefficient $8/\pi^2\approx0.81$ calibrates partition Grover at exactly
half success. It is not a lower limit for linear bounds. Counting its final
check round, the same attack succeeds with probability about $x$ at small
$x$. For the generic search problem, a zero-intercept bound $cx$
therefore needs $c\ge1$, and so does a bound $a+cx$ whose allowance $a$ is
$o(x)$ in the limit taken. Applying this to the forgery game needs a
game-specific argument. A fixed positive allowance can absorb the
difference in slope, so this comparison does not constrain $c$ in that
case.

The tested proof coefficients are those of the generic parallel hybrid
lemmas in the library, $c=4$, and of the serial proof in the serial PR stack
#1489–#1499. The serial proof has $J+c_F\approx6.11325$ and
$(J+c_F)(1+\nu)\approx6.1292$, with
$J=4+(\sqrt2+2\sqrt\varepsilon)^2/(1-\varepsilon)\approx6$, $c_F\approx0.113$
at $\kappa=2^{-10}$ and $\nu=4/(2^8J)$. In the serial PR stack $J$ is
`averagedChargeCoefficient` (#1495). The serial proof is called Route J
in the evidence files.

- **Relative-phase price.** All three ceilings are below 1, and both tested
  coefficients miss them by a factor of at least 4. For the generic search
  problem, a zero-intercept bound $cx$ needs $c\ge1$, which is also above
  all three ceilings. Applying this to the forgery game needs a
  game-specific argument. At phase pricing the unique-mark and
  WOTS estimates lie 0.27 and 0.16 bits below the literal budget.
- **Exact-Toffoli price.** The ceilings are above 1 but below the generic
  constant 4 and the serial value 6.13. Neither proof reaches them, and
  neither reaches the $2^{96}$ ceiling of 2.52. One possible route charges
  the two calls of a phase step together, without the factor-four Kraus
  comparison. Neither existing proof takes it.
- **Song price, literal NIST.** The ceiling 4.593 requires $J\le4.48$ at the
  same $c_F$. The serial proof does not achieve this.
- **Song price, `AES_half`, $D=2^{64}$.** The ceiling on $J+c_F$ is 6.871,
  against 6.11325 if $J$ and $c_F$ carry over to batches unchanged. The
  coefficient headroom is $\log_2(6.87077/6.11325)\approx0.1685$ bits. The
  slack in $J$ is $J_{\max}-6=0.758$ at $c_F=0.113$. Recomputing $Q$, $R$,
  $x$ and $A$ as the gate budget grows, with live terms charged per round,
  the projected half-success threshold is approximately $2^{92.591}$ gates
  (the bound is 0.49973 at $2^{92.59}$ and 0.50007 at $2^{92.591}$). That
  is 0.1674 bits of work above `AES_half` and 0.41 bits below the literal
  $2^{93}$. Under `AES_any` the same cell has ceiling 8.558, a coefficient
  headroom of 0.485 bits and a work headroom of 0.483 bits.
- **Amy price.** Even the constants of the closed theorem in the library, lifted
  without change (about 16.89), fit. The price is a historical in-place estimate.

### FORS live score through a batch

An argument on paper, backed by toy checks, preserves the serial FORS
live-score constant through one bare compressed batch. The check, labelled G1 in its
reports, takes the Song target at $2^{64}$. It follows the FORS live score
through a width-$k$ batch of the bare compressed oracle and an honest
signing read. The argument gives
$\sqrt{\Lambda'}\le\sqrt{\Lambda}+\sqrt{6(1+\kappa)\mu\,w_E}$ with
$w_E\le k\operatorname{tr}\rho$. Here $\mu$ is the mean candidate potential
of the ledger at that round and $w_E$ the expected number of eligible
distinct addresses with a nontrivial grouped character. The $\kappa$-score is a
nonnegative mixture of 1-local projectors over the future honest digests.
Each slot leaks at most $6|B|/|Y|$ by `phaseCell_weighted_le`, and the
slots add in quadrature by the operator form of CFHL Theorem 5.17.

In the tested model this gives $C_b=1$ for the bare batch, with a uniform
charge per eligible slot: the per-slot constant equals the serial per-call
constant. Since $\sum_r\sqrt{k_r}\le\sqrt{RQ}$, the batch FORS coefficient
would be the serial $c_F=0.113$, against 0.871 allowed at $J=6$. The
transfer to the full projected signing game is open, and none of this is
checked in Lean. The value of $\mu$ changes with the ledger from round to
round. Its deviation from the initial moment enters through the
ledger-variance term, and the batch form of that term is unchecked.

The toy checks cover small sizes only:

- The largest ratios to the charge found at the tested widths are 0.977,
  0.932 and 0.890 at widths 1, 2 and 3, in a family with one marked value
  and $M=64$. Larger character spaces were sampled, not exhausted, so these
  ratios are lower bounds on the toy maxima.
- Unsaturated widths reach only 3, at $M=64$.
- Superposed controls, repeated addresses and workspace gave nothing beyond
  the worst fixed-control block.
- After a batch, the honest read obeys the serial read lemma. Occupancy
  increases by at most $k\operatorname{tr}\rho$. Repeated addresses or
  cancelling characters give less, for example none for an identity batch.
- In a fixed high-score context the gain is super-additive relative to that
  block's own single-call gain, while the squared gain stays at most 2.1%
  of the uniform charge. A batch lemma therefore has to charge the uniform rate
  $6(1+\kappa)\mu$ per eligible slot, not a sum of state-dependent root
  gains.

An independent adversarial review re-derived each step against the Lean
definitions of `kappaDatabaseScore` (#1469) and `compressedRuntime.batch` and found
no violation in a separate implementation. Its caveats concern the game:

- The direct step is not a bare compressed query. The overlay adds per-slot
  preparation and decoding, and the serial proof applies a good projector
  before each call. The reduction that moves these pieces out of the way is
  on paper only.
- `ContinuationBudget` charges an integer count, so a $\sqrt k$ step needs a
  real-valued remaining charge. The harmonic budget of the serial proof (#1499) must
  count points, not rounds. Counting rounds makes the occupancy reserve
  about $1027\,RQ/2^{128}$ at $\kappa=2^{-10}$, which exceeds the whole
  budget.
- The review did not check the batch form of the serial proof's message
  and non-message split, or the ledger-deviation mapping $Q^2\to RQ$ and
  $Q^3\to RQ^2$. The auxiliary occupancy term in $RQ^2$ is also unchecked.
  Without the per-instance moment, the projected term
  $30(1+\kappa)RQ^2/2^{219}$ is about $2^{6.3}$ at the Song price,
  $2^{40}$ and `AES_half`.
- A signing port can appear as a batch slot. The parallel game must exclude
  or price it.

[G1 result](parallel-qrom-evidence/gate-g1/result.md) ·
[Independent review](parallel-qrom-evidence/gate-g1/review.md) ·
[Reproduction](parallel-qrom-evidence/gate-g1/README.md)

### Open conditions

A Lean proof of the batch law needs five items:

- `unionProbability` as an expectation of a 1-local indicator over future
  digests;
- the $\kappa$-score mixture identity;
- batch disjointification for phase cells on the block structure of
  `Compressed/Parallel.lean`;
- the projector capacity $\|L_BU_\chi(1-L_B)\|^2\le6|B|/|Y|$ from
  `phaseCell_weighted_le`;
- a new assembly lemma, here called `liveScore_batch_le`, on
  `compressedRuntime.batch`, charging
  eligible rows only, with a batch analogue of `kappaLiveValue_direct_le`
  (#1469).

The remaining parts of a parallel proof are listed below. The labels match
the G1 reports. The conditions are those for the Song price at $D=2^{64}$
and the `AES_half` budget.

| Label | Content | Condition |
| --- | --- | --- |
| G2 | Parallel game with classical signing blocks, point and round budgets, measured classical direct calls, uncharged empty batches and signing ports in batches | The serial theorem transfers at $R=Q$ |
| G3 | Batch $J$ lift: averaged Kraus charge, event hybrid with Cauchy–Schwarz over rounds, stock bridge | $J\le6.758$ at $c_F=0.113$ |
| G4 | The batch law through the deferred FORS run, terminal charges and a gate-budget corollary | $(\sqrt A+\sqrt{(J+c_F)(1+\nu)x})^2+2^{-128}+2^{-165}<1/2$ at $x=2^{-3.795}$ |
| G5 | Per-instance FORS moment with its run transport, and per-round live terminals | Needed only for $D=2^{40}$ |

## Checked cost corollaries

The three gate-budget corollaries share one hypothesis shape:
`hg : g₀ ≤ g`, `charged : g * q ≤ G` and `gates : G ≤ W₀`. Here `q`
bounds the direct hash calls, `g` is the modeled price per call
with a fixed lower limit `g₀`, `G` is the gate budget, and `W₀` is a fixed
reference budget. Each quantum corollary reduces to a named direct-query
cap, with `W₀ < g₀ * (cap + 1)`, so the budget never pays for one call more
than the cap. The classical corollary reduces to the joint work bound. In the
quantum game a hash-equality phase step uses two XOR calls, so the circuit
sensitivity rows charge half a step per call. The charge `g` is a
hypothesis of the cost model, not a gate lower bound for arbitrary
adversaries.

The quantum corollaries inherit the scope of the quantum game. Each
classical block of the adversary proves `QuantumGame.Fits B`: every direct
hash input has at most `B` bytes at every possible oracle and signing reply,
including replies the honest signer never returns. A program that hashes a
signing reply, or data derived from one, without first bounding its length
is outside the theorems. Checking the reply length before hashing restores a
finite window. In #1447, `QuantumGame.boundedEmbedding` does this for every
classical adversary. It runs the adversary as one classical block at the
byte window `QuantumGame.classicalWindow`, computed from the adversary, and
keeps its query caps and its strong-forgery probability.

- **Classical.** `slhDsa_sufCma_lt_half_of_gate_budget` derives the joint
  work bound from separate pathwise caps for the adversary and the stock
  verifier. With at most $2^{64}$ signing attempts, $g\ge131{,}073$ and
  $G\le2^{143}$, the literal NIST classical figure, it gives probability
  strictly below one half.
  [PR #1454](https://github.com/Verified-zkEVM/VCVio/pull/1454)
- **Quantum.** `slhDsa_qrom_sufCma_lt_half` (in #1508) certifies
  probability below one half for at most `qromHalfSuccessQueryCap`
  direct calls, 3,173,500,000,000,000,000, and at most $2^{64}$ signing
  attempts. `slhDsa_qrom_sufCma_lt_half_of_gate_budget` (in #1508) states
  the same result as a gate budget: $g\ge2{,}035{,}014$, $gq\le G$ and
  $G\le W=6{,}458{,}115{,}787{,}070{,}335{,}784{,}871{,}420$, the modeled
  half-success AES cost at $D=2^{96}$. The charge 2,035,014 is the least
  for which $W$ does not pay for `qromHalfSuccessQueryCap + 1` calls,
  about 4.07 million gates per phase step. Both are in the module
  `HashSig.SLHDSA.SHAKE128s.Statement.Theorems.QuantumGateCost` of #1508.
  The two out-of-place estimates and the Song estimate fall below the
  threshold charge, so the theorem does not reach $W$ at those prices. The
  historical Amy estimate exceeds it under its own price assumption.
  At the published high-success budget of $1.34\cdot2^{83}$, the same cap
  needs 4,083,720 gates per call. An `import HashSig` regression checks
  both sides of the threshold charge at $W$ and at $1.34\cdot2^{83}$, and
  applies the cap theorem at the published budget with charge 4,083,720.
  [PR #1508](https://github.com/Verified-zkEVM/VCVio/pull/1508)
- **Quantum, serial.** `slhDsa_qrom_sufCma_serial_lt_half` proves advantage
  below one half for every adversary of the quantum game with `Within q s`,
  $q\le$ `serialHalfSuccessQueryCap` $=5{,}183{,}219{,}916{,}972{,}321{,}704$
  direct calls and $s\le2^{64}$ signing attempts. Its scope is the same
  finite-window scope as the point-only theorems. The cap is
  $\lfloor W/1{,}245{,}966\rfloor$ for the modeled half-success AES cost
  $W\approx2^{82.417}$ at $D=2^{96}$. 1,245,966 gates is the Song per-call
  price, so the cap has no slack at that price.
  `slhDsa_qrom_sufCma_serial_lt_half_of_gate_budget` states the same result
  as a gate budget: $g\ge1{,}245{,}966$, $gq\le G$ and $G\le W$. The
  proof's coefficient on $q^2/2^{128}$, $(J+c_F)(1+\nu)$, is about 6.13 at
  $\kappa=2^{-10}$. Against the Song ceiling of 6.33 with zero allowance
  this is about 3%, or 0.02 bits of work, since $x$ grows with the square
  of the work at this depth. The proof is in the serial PR stack
  #1489–#1499 (overview #1499), which builds on #1469.
  - *Depths covered.* The modeled AES cost is the same $W$ at every
    power-of-two depth cap of at least $2^{75}$, so the result covers
    those caps. At $2^{74}$ the AES cost is $2^{82.423}$ and the
    query cap would have to grow. The result does not cover the $2^{40}$
    and $2^{64}$ rows.
  - *Prices covered.* Only the Song price, the most expensive of the three
    Keccak estimates. At the relative-phase and exact-Toffoli prices the
    coefficient ceilings are about 1.26 and 2.52, far below 6.13, so those
    prices remain open.
  - *Relation to NIST.* Extending NIST's $2^{157}/D$ to $D=2^{96}$ gives
    $2^{61}$ gates, a figure NIST qualifies at very large depths. The
    point-only theorem already meets it. The serial result
    clears the stricter modeled-AES target, at the Song price only.

The quantum theorem (`slhDsa_qrom_sufCma_le_closed`) and the classical
gate-cost corollary (`slhDsa_sufCma_lt_half_of_gate_budget`) are in the
library. CI builds the library and runs the repository's axiom sweep, which
rejects `sorryAx` and non-standard axioms. The quantum gate-cost corollaries
and their threshold regression are #1508. The $\kappa$-parameterized FORS
score is #1469, and #1447 embeds classical adversaries in the quantum game.
[Calculator and probe validation](parallel-qrom-evidence/validation.md)

A transfer to concrete SHAKE would require a separate argument. The 2025 quantum
sponge theorem treats a public random permutation, including inverse
access. Its query- and length-dependent loss needs a separate numerical
check for these budgets, and fixed Keccak requires a further justification.
[Alagic, Carolan, Majenz, and Tokat, Theorem 7.22](https://arxiv.org/abs/2504.16887)
