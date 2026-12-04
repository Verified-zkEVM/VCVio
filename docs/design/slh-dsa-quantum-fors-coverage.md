# Quantum FORS coverage for SHAKE-128s

The quantum random-oracle proof bounds the probability that a forgery uses a fresh digest address
and selects only disclosed leaves in its FORS instance. The load-guard envelope
accounts for the adaptive signer, direct hash calls and the terminal digest read.
At the signature theorem's benchmark caps the envelope is strictly below $2^{-33}$.
The strong-unforgeability theorem adds the other forgery charges.
[Proof and model](slh-dsa-qrom-suf-cma.md) ·
[Whole-run coverage bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/Security.lean)

## Coverage under independent disclosures

FORS is the forest signature component of SLH-DSA. A parsed digest contains
a 63-bit index for its FORS instance and fourteen 12-bit leaf indices. Nine
bits of the 30-byte oracle answer lie outside that view. For
each instance $i$, let $D_{i,j}$ be the disclosed leaf set in tree $j$.
The density of full answers with every leaf in its disclosed set is

$$
  \lambda(D)=2^{-231}\sum_i\prod_{j=1}^{14}|D_{i,j}|.
$$

For $s$ independent uniform disclosures, write $\Gamma(s)=\mathbb E[\lambda(D)]$.
Consider a uniform candidate digest and fix a set of $j$ of its leaf positions.
A disclosure can hit those positions only when it hits the candidate's instance.
It misses the entire set with probability $1-2^{-63}\big(1-(4095/4096)^j\big)$.
Inclusion–exclusion over the fourteen positions gives

$$
  \Gamma(s)=\sum_{j=0}^{14}(-1)^j{14\choose j}
  \left[1-2^{-63}\left(1-(4095/4096)^j\right)\right]^s.
$$

The numerical evaluator encloses this sum with directed rounding. It gives
$\Gamma(2^{64})\approx 2^{-133.75}$. The Lean proof bounds the finite
expectation directly. Let $T$ count the disclosures at the candidate instance.
Conditional on the instances, the probability that each candidate leaf was hit is
at most $(T/4096)^{14}$. The falling factorial moments satisfy
$\mathbb E[(T)_j]=(s)_j\,2^{-63j}\le 2^j$ for $s\le 2^{64}$. Thus the
degree-14 moment gives the uniform estimate

$$
  \Gamma(s)\le
  2^{-168}\mathbb E[T^{14}]
  \le
  2^{-168}\sum_{j=0}^{14}{14\brace j}2^j
  = \frac{20\,732\,504\,062}{2^{168}}.
$$

[Moment estimate](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Scores/Load.lean) ·
[Numerical evaluator](../../scripts/slh-dsa/quantum-coverage.py)

The separate search theorem `freshSearch_le` gives the bound
$(1+2q)^2\Gamma(s)$ when the searcher sees the disclosure tape before querying
an independently sampled oracle. The theorem allows $q$ rounds and $q$
queried points in total. The adaptive signature proof needs to account
for signing reads from the same oracle as the adversary's calls.
[Independent-tape search](../../HashSig/SLHDSA/SHAKE128s/Quantum/Digests/ForsCoverage.lean)

For comparison, SHRINCS Theorem F.3 (15) bounds its halting interleaved
target subset resilience experiment with independent challenge randomizers by

$$
  16(q+1)^2\Gamma(s)
  +32\big[sq+s(s-1)/2+1\big]/2^{128}.
$$

At the signature benchmark the digest term is about $2^{-33.75}$ and
the reprogramming term is about $16$. These are terms for the SHRINCS
experiment. The SHAKE-128s bound below follows the deferred signer in
the signature proof.
[SHRINCS analysis, Appendix F](https://github.com/SHRINCS/Security-Analysis/blob/f3bc554db17b4158a977fe867428ce4534ef42a4/SHRINCS-Security-Analysis.pdf)

## Adaptive signing and occupancy

The compressed oracle represents the shared random table as a quantum
database. A database basis label records a partial table of populated cells. The honest
signer draws a frame's randomizer when it first needs it. The draw is
uniform independently of the state before that request. The signer reads
the digest in the computational basis and records the answer with the frame.
A repeat reuses the nonce and digest. The transport preserves the probability
of the coverage event. The terminal check uses the submitted forgery and its
signing log.
[Compressed transport](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Deferred/Transport.lean) ·
[Deferred signing law](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Deferred/Wire.lean)

The coverage score has a backward horizon for future independent disclosures.
For any eligible occupied address its candidate digest may become covered
by that horizon. The proof scores the probability $u$ of covering at
least one of the candidates by $u(2-u)$. The score agrees with the coverage
test at the endpoints of $[0,1]$. The local inequalities account for
interference when the signer reads a cell with an occupied component.
Let $M$ be the backward mean for a uniform candidate and $t$ the trace of
the incoming substate. A direct query increases the square root of the
scored mass by at most $\sqrt{12Mt}$.
[Backward potential](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Scores/Potential.lean) ·
[Direct-query score](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/QueryState.lean)

The proof tracks the expected number $U$ of occupied cells in the
digest-address families of unsigned frames. A fresh signing request
selects one address uniformly from its frame's family. If the selected cell
has mean occupied weight $W$, removing the family from $U$ pays for
$5W$ of score increase at rate $\alpha=5/2^{128}$. The coverage test
excludes only the exact signed digest address. A different randomizer
on the same frame can still give a fresh address. Each direct query
increases $U$ by at most the incoming trace.
[Occupied cells and signing](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Scores/Occupancy.lean) ·
[Signing transition](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/SigningPort.lean)

## Load-guard envelope

The stopped execution records the first disclosure that gives any tree
41 distinct leaves in one instance. A starting ledger within the guard
has at most 40 leaves per tree, so any successor has at most 41. The
shifted moment $\mathbb E[(41+T)^{14}]/2^{168}$ bounds each successor's
backward mean by $C=2^{-91}$. The sum over instances of the probability
of 41 hits gives the independent overflow estimate
$2^{104}/41!<2^{-60}$. The guard budget adds the actual first-crossing
trace and uses the occupancy reserve to account for reads at occupied
cells. The resulting crossing bound is $2/2^{60}+\alpha q$.
[Load and moment estimates](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Scores/Load.lean) ·
[Crossing charge](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/GuardBudget.lean)

The live calculation uses the scaled mean score $G_C(M)=2M-M^2/C$.
For $r$ remaining direct queries, trace $t$ and coverage score $\Phi$,
the two budgets are

$$
  P=\Phi+\alpha(U+rt),\qquad
  A=G_C(M)t+\alpha C(U+rt).
$$

A first signing request consumes one disclosure and contracts both budgets
after summing its outcomes. Repeated and rejected requests preserve the
disclosure horizon. Each direct query spends one unit of $r$, contracts
$A$ and increases $\sqrt P$ by at most $\sqrt{12A}$. The stopped-run
induction gives the live envelope
$(\sqrt P+(r\sqrt{12}+1)\sqrt A)^2$. The terminal estimate accounts for
reading the forgery's digest using the nonce and signing log of that branch.
[Run induction](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/RunBudget.lean) ·
[Live budgets](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/LiveBudget.lean) ·
[Terminal read](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/TerminalBudget.lean)

The database starts empty. Substituting the initial budgets and adding the
crossing charge gives the envelope used in the final theorem

$$
  F(q,s)=\frac{2}{2^{60}}+\alpha q+
    \left(\sqrt{\alpha q}+
          (q\sqrt{12}+1)\sqrt{2\Gamma(s)+\alpha C q}\right)^2 .
$$

The proof of the closed form substitutes the uniform estimate of $\Gamma(s)$.
Lean verifies the strict $2^{-33}$ upper bound for $q\le 2^{48}$ and
$s\le 2^{64}$.
Run `python3 scripts/slh-dsa/quantum-coverage.py` to evaluate the closed form at those caps.
The `--frontier` option varies the direct-query budget. The `--shrincs` option reports
the separate comparison above.
[Envelope and arithmetic](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/Security.lean)

## Checks

The exact-type regression checks the public imports, hypotheses and inequality.

~~~sh
lake build +HashSig.SLHDSA.SHAKE128s.Statement.Theorems.QuantumStrongUnforgeability
lake build +HashSigTest.ModuleAPI.QuantumStrongUnforgeability
lake build +HashSigTest.SLHDSA.SHAKE128s.Quantum.MemoBenchmark
~~~
