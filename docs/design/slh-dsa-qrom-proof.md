# Proof of quantum strong unforgeability for SLH-DSA-SHAKE-128s

The theorem bounds the probability of one strong forgery against a single key.
The scheme is deterministic pure-mode FIPS 205 at SHAKE-128s. Key generation,
signing, verification and the adversary share one ideal SHAKE256 table. Each
cell provides 30 bytes. The 16-byte functions read its prefix. A classical
signing attempt counts even when the signer rejects the request. The adversary
may make classical and coherent direct hash queries, with a common cap $q$.
The signing cap is $s \le 2^{64}$. These caps apply to every public key and
syntactic continuation. All direct hash inputs fit a finite byte window, whose
size is arbitrary. The proof permits any finite private quantum register. A
win requires a valid request and signature pair absent from the signing log.
The request includes its context. This permits a different valid signature on
an earlier request.

Write $N=2^{128}$ for the size of a short output and $v=3824$ for the
verifier's hash cap. Let $F(q,s)$ be the load-guard envelope for a fresh
covered FORS digest, defined in Section 6 below. The proof gives

$$
\Pr[\mathrm{win}]\le
\left(\sqrt{F(q,s)+\frac{(2q+\sqrt v)^2}{N}
                   +\frac vN+\frac{s+1}{N}}+\frac{2q}{\sqrt N}\right)^2
+\frac1N+2^{-165}.
$$

At $q=2^{48}$ and $s=2^{64}$ the right-hand side is strictly below $2^{-27}$.
The two parameterized theorems state the estimate and its numerical form.
The latter uses a uniform upper bound for the mean in $F(q,s)$.
[Game and public bounds](slh-dsa-qrom-suf-cma.md)

## 1. From lazy reads to one fixed table

**Lemma.** There is a finite address set on which sampling a uniform table once
gives the same weighted observations as the lazy oracle. The identity holds
for any finite superset of that set.

Fix the adversary and the scheme. The program tree includes a finite coherent
address register. A classical block can store strings of unrestricted length,
but a fixed block has finite branching. Uniform draws have finite result types. A random-oracle answer has 30 bytes.
The signing algorithm has finite support on each request. A
local instrument has finitely many outcomes. Thus the reachable phase trees
have finite query sets. Include the raw addresses of key generation, direct
classical queries, signing and verification. Also include the coherent
window. The resulting set is independent of the oracle sample. The byte
window restricts direct queries only. The honest phases use the same table
at their own addresses.

Expose the lazy table alongside the run. A repeated read retrieves the same
cell. A first read samples a uniform cell, independently of all previously
exposed cells. These are exactly the conditional distributions of the uniform
fixed table. For a coherent query, expose every cell in the window to the evaluator.
Apply the permutation that XORs the selected answer into the response register. This preserves the off-diagonal entries by the
same permutation on row and column indices. The coherent operation consumes
one query. The privately exposed entries in its implementation consume no
additional adversary queries.

The evaluator retains a subnormalized state. To express a sum of local
instrument branches as an expectation, sample an outcome uniformly and
multiply its unnormalized state by the inverse sampling probability. The
expectation recovers the original sum, including a zero contribution from
a branch that loses all trace. The observation includes the final forgery,
ordered signing log, verification bit and all five counters. This also
justifies using the byte-level program with the later runtime's oracle ports.

Lean proves domain restriction in `experimentRestricted_eq_experiment`,
the fixed-table identity in `experiment_eq_lintegral_fixed_table`, and
the runtime identity in `experiment_eq_runtime`.
[Finite domain](../../HashSig/SLHDSA/SHAKE128s/Quantum/FiniteDomain.lean) ·
[Weighted evaluation](../../HashSig/SLHDSA/SHAKE128s/Quantum/WeightedRun.lean) ·
[Runtime observation](../../HashSig/SLHDSA/SHAKE128s/Quantum/Runtime/Observer.lean)

## 2. Sample the honest graph with the table

**Lemma.** The original winning probability is the mean of the full-table
winning probability in the canonical representation.

The honest graph contains the secret-derived leaves, chains and parent
values needed by the signing and verification arguments. For each graph
node, form its canonical input from the public seed, its type and address,
and the honest child values. Each node occupies its own address type and
position. In dependency order the choice of input depends on values already
sampled. Its response consists of the 128-bit value and a tail to complete
30 bytes.

Instead of evaluating the graph on the original table, start with independent
graph responses and an independent uniform base table. Write each graph
response to its canonical input. This produces the full table. To see the
law, perform the exchange in dependency order. At each node, exchange the
response in the selected cell with the independent response assigned to the
node. The selected address is known before the exchange. The exchanged value
is part of the retained sample, so the step is invertible and preserves the
uniform joint distribution. Reverse the exchanges to recover the original
table and the unused sample components. Equality of laws includes the
sampled secret seed. The full table evaluates each honest node to its
assigned value, so its key-generation root also agrees.

The canonical representation retains the byte-level request and signature
law. The fixed-table evaluator and the compiled program therefore give
the same winning mass, including exact log entries for rejected signing
attempts.

To see the inverse explicitly, let $x_i$ be the next node's address,
$T$ the current table, and $Y_i$ the proposed response. Exchange
$(T,Y_i)$ for $(T[x_i\gets Y_i],T(x_i))$. Holding the already sampled
children fixed makes this a transposition of two coordinates. The
reverse sweep recovers those children after undoing all later exchanges.
The distinct node types and positions keep the installed responses in
distinct cells. Induction over the same order shows that evaluating the
honest graph on the resulting table gives the assigned children at each
step. This includes the children used to compute the public root.

Lean uses `uniformSample_full_with_seed` and
`advantage_eq_mean_fullWireWinMass_of_subset`.
[Table sampling](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Tables/Sampling.lean) ·
[Winning mass equality](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Comparison/WireObservation.lean)

## 3. Change the information available to direct queries

**Lemma.** Let $P_0$ be the average mass of fresh forgeries from the open run
that the full verifier accepts. Count only runs where the verifier never
matches an unopened value. Then

$$
\Pr[\mathrm{win}] \le
 \left(\sqrt{P_0+v/N+(s+1)/N}+2q/\sqrt{N}\right)^2
 +1/N+2^{-165}.
$$

Condition the comparison on public-prefix separation and distinct public
and secret randomizer seeds. Under the first condition, the public seed and root in a message-digest
input cannot form an eligible structural prefix. The charge for its failure is $2^{-165}$. The independent seeds
coincide with probability $1/N$. Each exceptional setup has winning mass
at most one.

In the open run, use a canonical response only when the required values
are available from the public information and signing history. Use the
base response at other inputs. Signing exposes the graph values necessary
for its answer and retains the new digest in the history. Honest signing
has the same response and availability update when the relevant cells
are compared. A redraw of an unavailable cell agrees along branches
where the cell remains unavailable. This conditional invariance is
what permits averaging a guess of an unopened value even after adaptive
signing. An unconditional independence assertion about the adversary's
state would be insufficient.

Also replace the randomizer value for each distinct framed request by a
uniform independent nonce, reused on repeats. In the original run the
value is obtained by truncating the base table at the secret randomizer
seed's prefix and the frame. Couple the tables by supplying the selected
seed's slice from the nonce table. The coupling accounts separately for
a signing or forgery digest address that would enter that slice. In the
reference run, the secret slice key is an independent uniform guess.
Each request and the terminal forgery cost at most $1/N$ from this
alias condition. Summing over at most $s$ requests and one forgery gives
$(s+1)/N$.

For the direct-query comparison, order the calls by their direct-query
rank. A difference between full and open oracle answers requires a
guess of an unavailable canonical value. A difference from the patched
randomizer slice requires a guess of the secret slice key. The two kinds
of query lie in disjoint prefix blocks because the seeds differ. The reference state has trace at most one.
Average the weight in the first block against its hidden value.
Average the weight in the second block against the slice key. Each target has density at most $1/N$ within its block.
The total average query weight affected at a rank is at most $1/N$.
The difference of the two oracle permutations has norm at most two
on that subspace and vanishes on its complement. Thus the root-mean-square
change at that rank is at most $2/\sqrt N$. Telescoping the $q$ ranks
and taking the triangle inequality yields $2q/\sqrt N$ in the square
root of the yes-event mass. Branch weights enter before the square
root, so this argument also applies to subnormalized executions.

Finally, evaluate the original verifier on the open execution's output.
In a first-hit comparison, the open and full verifiers follow the same
ordered query list until one asks an input containing an unopened
canonical value. Condition on the past and use the same redraw
invariance for that first match. Each test costs at most $1/N$.
The verifier makes at most $v$ hash calls, including repeated reads.
The charge is $v/N$. Outside that event its decision agrees under
the two tables.

The direct-rank estimate is `joint_rankKrausWeight_average_le`.

For the root comparison, keep the oracle samples and branch labels in
orthogonal registers with their square-root weights. Let $\psi$ and $\phi$
denote the executions with the full and reference tables, and let $\Pi$
select the winning outcomes. Write $w_i$ for the average query weight in
the disagreement subspace at direct-query rank $i$. Adjacent hybrids
have a common suffix after the changed call. That suffix is a
contraction. Applying the triangle inequality and the two-block
estimate gives

$$
 \|\Pi\psi\|
 \le \|\Pi\phi\|+2\sum_{i=1}^q\sqrt{w_i}
 \le \|\Pi\phi\|+2q/\sqrt N .
$$

The reference arrival weights in the two disjoint prefix blocks sum to
at most one. Each block contributes its weight times $1/N$, so this
estimate spends one $1/N$ per rank. The good-event mass is measured in
the original sampling law. Exceptional setups contribute their
probability after squaring.

The full combination is `advantage_le_jointFullVerifierNoHitWinMass`.
The trace comparison uses `wire_verify_log_eq_map` and
`wire_verify_log_length_le`.
[Setup charges](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Tables/SetupCharge.lean) ·
[Joint disagreement](../../HashSig/SLHDSA/SHAKE128s/Quantum/Memo/JointDisagreement.lean) ·
[Alias estimate](../../HashSig/SLHDSA/SHAKE128s/Quantum/Memo/RandomizerAlias.lean) ·
[Joint comparison](../../HashSig/SLHDSA/SHAKE128s/Quantum/Memo/JointAdvantage.lean) ·
[Verifier trace](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Replay/HiddenVerifier.lean)

## 4. Classify an accepted fresh signature

**Lemma.** On the separated, no-unopened-match branches counted by $P_0$,
a fresh accepted signature gives a structural target hit or a fresh covered
FORS digest.

Decode the accepted signature and frame the request. The verifier reconstructs
the FORS public key from the signature, then reconstructs the hypertree root.
Compare its reconstruction with the honest graph. The equality of the
accepted root with the honest root lets the argument trace discrepancies
back through the reconstruction. In a Merkle path or root compression,
different children for the same parent value give a deviating input whose
short output matches the canonical target. For WOTS+, compare the chain
positions and use the checksum relation. A discrepancy gives a chain
collision or a residue that requires a verifier query to contain an
unopened honest value. The FORS comparison also treats leaf reconstruction,
path steps and root compression. In the collision cases, the verifier
itself makes the query at the deviating input. The ordered replay theorem
places that query in the log of the original verifier.

With no structural match or unopened-value hit, the comparison gives the
canonical signature at the submitted nonce and digest. Each selected FORS
leaf must have been disclosed. The verifier uses its secret value in
a leaf query, which would contain an unopened value if the leaf had yet
to be disclosed.

It remains to show that this digest address is fresh. The signing-log
invariant records the actual optional reply, the frame and the disclosure
on every live terminal branch. A rejected request adds no disclosure.
If a successful signing reply used the submitted digest address, encoding
injectivity identifies the same nonce and framed request. Canonical
signature encoding gives the exact submitted bytes in that reply. This
contradicts strong freshness. A different nonce on the same request
can still yield a fresh digest address.

The log invariant asserts that each entry is the result of executing the
signer on its exact request, with the nonce assigned to that frame.
An equal digest address gives equal nonces and frames by injectivity of
the digest input. Injectivity of successful framing then gives the
same request, including its context. The canonical signature at that
address is determined by the same key, nonce and digest. Its encoding
is therefore the same byte string as the successful reply in the log.
Lean proves this contradiction in `not_loggedDigestAddress_of_canonical`.

Take the two event indicators and add them, which permits overlap.
This gives $P_0$ at most the sum of the structural-hit mass and the
fresh covered-digest mass. Lean proves the split in
`targetHit_or_freshCoveredDigest_of_fullAccept`, with the signing log tracked by
`signingLogTracks_of_branch_ne_zero`, and averages
it in `meanPrefixSeparatedFullVerifierNoHitWinMass_le_targetHit_add_freshCovered`.
[Verifier cases](../../HashSig/SLHDSA/SHAKE128s/Quantum/Classification/VerifierClassification.lean) ·
[Signing-log freshness](../../HashSig/SLHDSA/SHAKE128s/Quantum/Classification/SigningLog.lean) ·
[Terminal split](../../HashSig/SLHDSA/SHAKE128s/Quantum/Classification/FreshForgery.lean) ·
[Averaged events](../../HashSig/SLHDSA/SHAKE128s/Quantum/Structural/ForgeryEvents.lean)

## 5. Bound structural hits by addressed search

**Lemma.** The structural-hit mass is at most $(2q+\sqrt v)^2/N$.

Fix the canonical setup and nonce table. An eligible deviating input
identifies a node and a single short target. Its uniform full answer
matches with probability $1/N$, regardless of the padding. Sample a
table of nonmatching answers and independent uniform labels at all cells.
If a label matches its target, use the label at that cell. Otherwise keep
the nonmatching answer. The resulting table is uniform, cell by cell.
The two tables differ only at marked cells.

Honest signing agrees across the two tables, using the same nonce and
canonical values. Message-digest inputs are disjoint from eligible marked
inputs under separation. The open execution therefore sees a difference
only on its direct query ports. For a fixed output forgery, the verifier
log on the baseline table is a list of at most $v$ tests. Its first mark hit
is exactly the first point where replay on the patched table can reach a
marked cell. The earlier queries have the same answers. Under the baseline
execution the independent labels give probability at most $v/N$ for the
list to contain a mark. The rank comparison adds at most $2q/\sqrt N$ to
the square root of this probability. Squaring gives the bound. The number
of all canonical nodes never multiplies the per-input target probability.

Lean proves this for the actual verifier-log event in
`sum_uniformVerifierTargetHit_le` and averages over separated setups in
`meanPrefixSeparatedVerifierTargetHitMass_le`.

For an eligible input, let $p=1/N$ be the uniform mark probability.
A specific matching answer appears in the patched table with probability
$2^{-240}$. A specific nonmatching answer appears with probability
$(1-p)/((1-p)2^{240})$, also $2^{-240}$. Ineligible positions always
keep uniform baseline answers. The construction uses independent
labels and baseline cells at each address.

Conditional on the baseline and the forgery from that run, the ordered
verifier log is fixed. Its eligible addresses each have probability
$1/N$ of a mark. The first marked address in the log is also the first
mark reached under the patched verifier, because the answers agree
before that address. This is why the proof can use the fixed log to
bound the actual patched verification event.
[Structural search](../../HashSig/SLHDSA/SHAKE128s/Quantum/Structural/TargetSearch.lean)

## 6. Bound fresh FORS coverage with adaptive signing

**Lemma.** The remaining covered-digest mass is at most
$$
 F(q,s)=2^{-59}+\alpha q+
 \left(\sqrt{\alpha q}+
       (q\sqrt{12}+1)\sqrt{2\Gamma(s)+\alpha Cq}\right)^2,
 \quad \alpha=5/N,\quad C=2^{-91}.
$$

Transport the same execution to a compressed oracle. Its database label
represents a partial table of occupied cells. A direct query acts coherently
on that database. A first signing request samples a fresh nonce for its
frame, then reads the digest from the same oracle in the computational
basis. A repeat uses the stored nonce and digest. A rejected request leaves
the disclosure history unchanged. This is deferred sampling of an
independent nonce table. The transport preserves the weighted event and
does not replace an earlier digest cell with a new value. The terminal
read addresses the nonce carried by the forgery. The log identifies exact
digest addresses that already served signing.

The digest parsing splits the 240 bits into a 63-bit instance, fourteen
12-bit leaf indices, and nine unused bits. If the disclosed sets are
$D_{i,j}$, a uniform full answer has coverage density
$2^{-231}\sum_i\prod_j |D_{i,j}|$. For independent disclosures let
$\Gamma(s)$ be its expected density. Conditional on the number $T$ of
disclosures at the candidate's instance, its fourteen leaves are covered
with probability at most $(T/4096)^{14}$. Each falling factorial moment of
$T$ is at most $2^j$ at order $j$ because $s\le 2^{64}$ and the instance
has 63 bits. Expanding the fourteenth moment in falling factorials gives
$\Gamma(s)\le 20{,}732{,}504{,}062/2^{168}$.

To handle correlated signing reads, use a backward coverage score. For
each database and signing history, average over the remaining independent
disclosures. If $u$ is the probability that some eligible occupied digest
will become covered, use the score $u(2-u)$. This agrees with the terminal
test at $u=0,1$. Write $\Phi$ for its mass, $M$ for the mean coverage
probability of one uniform answer, and $t$ for the state trace. The direct
query estimate controls the change in $\sqrt{\Phi}$ by a term of size
$\sqrt{12Mt}$. The proof uses the compressed update on a single cell and
bounds the cross terms of its empty and occupied components.

For the signing estimate, fix the surrounding database entries. Let
$w(y)$ be a successor completion probability for answer $y$, and let
$\mu$ and $\sigma^2$ be its mean and variance under a uniform answer.
With $g(x)=2x-x^2$, the mean of $g(w)$ is $g(\mu)-\sigma^2$. Since $g$
is 2-Lipschitz on $[0,1]$, the variance of the scored answers is at most
$4\sigma^2$. Let $t_0$ and $W$ be the empty and occupied masses at the
read cell, with $t=t_0+W$. The empty component gives a uniform read.
Cauchy–Schwarz bounds its interference with the occupied component.
The weighted read therefore has mass at most

$$
 (g(\mu)-\sigma^2)t + 4\sqrt{\sigma^2t_0 W}+W
 \le g(\mu)t+5W .
$$

Use $4\sqrt{x y}\le x+4y$ with $x=\sigma^2t_0$ and $y=W$ for the
inequality. The drop by the variance pays the interference term that
depends on the empty component. Apply the same argument to $w/C$
when the successor means lie in $[0,C]$. Multiplication by $C$ gives
the scaled score $2M-M^2/C$ and a charge $5CW$.
The corresponding lemma is `coverageScore_read_le`, and
`scaledKappaScore_read_le` gives the scaled form.
[One-cell read proof](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Scores/Potential.lean)

The same argument applies to $g_\kappa(x)=(1+\kappa)x-\kappa x^2$ for
$\kappa\in(0,1]$, with $g_1=g$. The mean drops by $\kappa\sigma^2$ and the
scored variance is at most $(1+\kappa)^2\sigma^2$. The bound
$2(1+\kappa)\sqrt{\sigma^2 t_0 W}\le\kappa\sigma^2t_0+(1+\kappa)^2W/\kappa$
gives the charge $(1+(1+\kappa)^2/\kappa)W$ (`kappaScore_read_le`). The
marginal of $g_\kappa$ is at most $1+\kappa$ times the completion
probability (`unionKappaScore_insert`), so the direct-query rate is
$6(1+\kappa)$ and the initial auxiliary factor is $1+\kappa$, that is $12$
and $2$ at $\kappa=1$ (`kappaLiveEnvelope`, `kappaLoadGuardEnvelope_le_moment`).
[Live κ-envelope](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/LiveBudget.lean)

Let $U$ be the expected occupancy in the address families of unsigned
frames. At a first signing request, the nonce is uniform over that frame's
$N$ possible cells. If the selected cell has mean occupied weight $W$,
removing the entire frame from $U$ pays for $5W$ of score increase at rate
$\alpha$. This identity holds for the frame selected by the current history.
A direct query increases the occupancy by at most its incoming trace.
A used frame leaves the occupancy reserve once. The final coverage event
can still use an unserved address of that frame.

Stop at the first signing step that would disclose 41 distinct leaves in
a single instance's tree. Before stopping every count is at most 40. Any
successor has count at most 41. The shifted falling-factorial moment with
initial load 41 bounds the mean at those successors by $C$. For independent
disclosures, sum the probability of 41 arrivals over all instances to
obtain $2^{104}/41! < 2^{-60}$. The stopped-run argument compares its
actual first crossing with the independent estimate, allowing the
occupancy reserve for reads at populated cells. The crossing charge is
$2/2^{60}+\alpha q$.

In the independent estimate, a crossing at instance $i$ requires at
least 41 arrivals at that instance. If $T_i$ counts the arrivals, the
crossing indicator is bounded by $\binom{T_i}{41}$. The sum of these
expectations is $2^{63}\binom{s}{41}2^{-63\cdot41}\le 2^{104}/41!$.
The arrival event already covers a crossing in any tree of that instance.

In the actual run, let $p$ be the backward probability of crossing under
the remaining independent draws. Use the budget
$g(p)t+\alpha(U+rt)$. The fresh-read inequality and family reserve bound
the summed budget after a signing step. A direct call keeps the ledger
fixed and spends one unit of $r$. At a crossing, $p=1$, so the budget
pays the trace of the stopped branch. At initialization, $g(p)\le 2p$
and $U=0$. This proves the crossing estimate.
[Guard induction](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/GuardBudget.lean)

On live branches with $r$ remaining direct queries, the two budgets are
$$
 P=\Phi+\alpha(U+rt),\qquad A=(2M-M^2/C)t+\alpha C(U+rt).
$$
At a fresh signing request, sum over the reply and digest outcomes.
Their new budgets total at most the previous pair. Repeats and rejections
preserve the disclosure horizon. A direct call consumes one unit of $r$,
contracts $A$ and increases $\sqrt P$ by at most $\sqrt{12A}$. Under local
branching, Cauchy–Schwarz bounds the sum of the descendant envelopes by the
envelope at the summed budgets. This yields the live-run bound
$(\sqrt P+(r\sqrt{12}+1)\sqrt A)^2$, with the last unit covering the
terminal digest read. The database starts empty. Insert the initial
budgets $P\le\alpha q$ and $A\le 2\Gamma(s)+\alpha Cq$ and add the crossing
charge to obtain $F(q,s)$.

Write $c_r=r\sqrt{12}+1$. For a step that branches into budgets
$(P_i,A_i)$, Cauchy–Schwarz bounds the sum of the cross terms
$\sum_i\sqrt{P_iA_i}$ by $\sqrt{\sum_iP_i\,\sum_iA_i}$. It follows that
the sum of the descendant envelopes is at most
$(\sqrt{\sum_iP_i}+c_r\sqrt{\sum_iA_i})^2$, which is bounded by the
incoming envelope when the summed budgets contract. For a direct call
with successor pair $(P',A')$, use
$\sqrt{P'}\le\sqrt P+\sqrt{12A}$ and $A'\le A$. The difference
$c_r-c_{r-1}=\sqrt{12}$ pays for this increase. At a terminal output,
the final read uses the remaining $\sqrt A$ to test the digest address
of the submitted signature.
[Terminal-read lemma](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/TerminalBudget.lean)

The transport is `meanPrefixSeparatedFreshCoveredDigestMass_eq_deferred`.
The live induction is `stoppedDeferredMemoRun_le_of_budget`. The final
coverage bound is `deferredFreshCoveredDigestMass_le_loadGuardEnvelope`.
The companion analysis records the local score and occupancy inequalities
and the exact numerical checks.
[Deferred execution](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Deferred/Wire.lean) ·
[Run induction](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/RunBudget.lean) ·
[Coverage envelope](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/Security.lean) ·
[FORS calculation](slh-dsa-quantum-fors-coverage.md)

## 7. Compose the bounds

The structural and FORS estimates bound $P_0$ in Section 3. Substitute them
and retain the verifier, nonce-alias and exceptional-setup charges. At the
benchmark caps Lean proves $F(q,s)<2^{-33}$. It bounds $2q/\sqrt N$ by
$2^{-15}$ and $\sqrt v$ by 63. The inner square root in the resulting estimate
is at most $(3/2)2^{-15}$, giving a total below $2^{-27}$ after the two
exceptional-setup charges. The exact-type test imports `HashSig` and checks
the three exported theorems. The numerical script evaluates the closed form.

The FORS benchmark uses rational upper estimates for each square root.
At the two maximum caps, $\sqrt{\alpha q}\le 3/2^{40}$ and
$\sqrt{2\Gamma(s)+\alpha Cq}\le 25/2^{71}$. For the second inequality,
use the moment bound of Section 6 and square the proposed upper estimate.
With $\sqrt{12}\le 7/2$, the FORS estimate reduces to

$$
 F(q,s)\le 2^{-59}+5/2^{80}
 + \left(3/2^{40} + (2^{48}\cdot 7/2+1)\,25/2^{71}\right)^2
 < 2^{-33}.
$$

In the final combination, add $2^{-15}$ to the bound
$(3/2)2^{-15}$ on the inner square root and square the result. This gives
$(25/4)2^{-30}$. Its gap to $2^{-27}$ is $(7/4)2^{-30}$, which exceeds
the sum of the two setup charges.
[FORS benchmark inequality](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/Security.lean)

The composition leaves room for a weaker FORS estimate. If $F(q,s)$ were
only at most $2^{-29}$, then with $2q/2^{64}\le 2^{-15}$, $\sqrt{3824}\le 63$
and $s\le 2^{64}$ the inner sum would exceed $3\cdot 2^{-30}$ by less than
$10^{-10}\cdot 2^{-30}$. It stays below $(49/16)2^{-30}$, so the inner square
root would stay below $(7/4)2^{-15}$. Adding $2^{-15}$ and squaring gives $(121/16)2^{-30}$,
which is still below $2^{-27}$ by more than the two setup charges.

The proof works with the one shared oracle throughout. The structural
argument bounds verifier target hits directly. The FORS argument handles
the adaptive signing read without oracle reprogramming. These steps supply
the event estimates used in this proof. The multi-target and FORS
conjectures of the component-reduction approach concern separate games.
[Public theorems](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeability.lean) ·
[Exact-type checks](../../HashSigTest/ModuleAPI/QuantumStrongUnforgeability.lean) ·
[Numerical evaluator](../../scripts/slh-dsa/quantum-coverage.py) ·
[Repaired SPHINCS+ analysis](https://eprint.iacr.org/2022/346)

## Classical adversaries with syntactic caps

`QuantumGame.boundedEmbedding` places a classical adversary in the quantum game as one
classical block. A signing reply with an invalid length ends the block with the empty
forgery. The signer returns either a rejection or exactly 7,856 bytes, so this check
leaves every honest execution unchanged, and `advantage_boundedEmbedding` equates the two
winning probabilities. Each stopped continuation makes no further calls, so
`within_boundedEmbedding` keeps both syntactic caps.

The remaining replies to a signing call form a finite set. Uniform draws, hash replies
and public keys also range over finite sets. The window `QuantumGame.classicalWindow`
is therefore a finite maximum: the largest direct hash input along any path of the
adversary on which every signing reply passes the check. This includes programs that
combine a signature with other data before hashing.

With the embedding, the quantum theorems apply to every classical adversary that
satisfies the two caps, with no caller-supplied window. For classical adversaries the
classical theorem `slhDsa_sufCma_le` gives the stronger bound: at the benchmark caps the
quantum theorem gives `2⁻²⁷` and the classical theorem gives `2⁻⁶²`.
[Bounded embedding](../../HashSig/SLHDSA/SHAKE128s/Quantum/ClassicalWindow.lean) ·
[Both bounds for a classical adversary](../../HashSigTest/SLHDSA/QuantumClassicalEmbedding.lean)
