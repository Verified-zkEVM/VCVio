# A proof plan for strong unforgeability of SLH-DSA-SHAKE-128s in the QROM

The proof has one public experiment, one canonical-table representation, and
three bounds on named forgery events in that representation. The small
lemmas should come from the operations that actually recur in the proof.
A reviewer should be able to trace each term of the final inequality back
to a runtime law, a witness, and a resource bound.

The public theorem `SLHDSA.SHAKE128s.slhDsa_qrom_sufCma_27` bounds the
stock strong-forgery advantage below $2^{-27}$ for deterministic,
pure-mode SLH-DSA-SHAKE-128s at
$q_H\le2^{48}$ direct hash calls and $p\le2^{64}$ signing requests.
The proof applies to every finite direct-query window.
`SLHDSA.SHAKE128s.slhDsa_qrom_sufCma_le` gives the full expression at
arbitrary direct budgets and signing caps up to $2^{64}$. It uses the
same separated canonical experiment for structural target hits and
fresh covered digests. For direct evaluation,
`SLHDSA.SHAKE128s.slhDsa_qrom_sufCma_le_closed` substitutes the uniform
moment bound $20{,}732{,}504{,}062/2^{168}$ for the FORS mean.
[Stock bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsSecurity.lean) ·
[Concrete benchmark](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeability.lean)

## Headline theorem and paper proof

The theorem uses `QuantumGame.advantage` for the stock single-key FIPS 205
game with independent uniform key seeds, deterministic pure-mode signing
and an adaptive quantum workspace. Each signing request and forgery carries
its own context. Strong freshness compares the full request, including its
context, and the exact signature bytes. Invalid requests consume signing
budget and lost trace counts as failure.

The shared SHAKE256 random oracle returns 30 bytes. Shorter scheme hashes
read its 16-byte prefix. Direct hash inputs fit the adversary's finite byte
window, while honest scheme calls may use longer inputs. The error bound is
independent of the window and workspace. Variable-output XOF access is a
separate model extension.

The syntactic caps `Program.Within` count classical and coherent adversary
hash calls against the direct cap. Classical signing requests have their own cap. The signer’s internal
hashes are outside the direct cap. The proof charges the final verifier’s
universal cap of 3,929 calls separately.
[FIPS 205](https://csrc.nist.gov/pubs/fips/205/final) ·
[Exact ROM theorem](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/StrongUnforgeability.lean)

The proof follows six steps.

1. Relate the exact wire experiment to a finite shared-table runtime.
2. Sample the full canonical graph as an exact representation of the
   same raw table.
3. Split off the excluded setups. Compare the full run and the
   independent-memo open run using one direct-query hybrid.
4. Classify a full-verifier win without an unopened hit into a
   structural target hit or a fresh covered digest. Track the actual
   signing log to establish address freshness.
5. Bound the structural event using one target per raw address and
   the stock verifier's query cap.
6. Bound the fresh covered-digest event over the whole adaptive run.
   Substitute the parameter inequalities in the stock bound.

Keep the typed component equalities and wiring at the SHAKE-128s edge.
Expose only the exact game equality, the cut at the memoized signer, the
fixed-table classification, and the named event bounds to the final
assembly. Organize each proof around the smallest statement its caller
needs. A class of arbitrary component adversaries, a security predicate
as a hypothesis, or a proof record with freely chosen advantage fields
would leave the reductions themselves unverified.

## Exact runtime law

The finite-domain evaluator preserves every weighted observation of the
outcome and five counts, including the signing log, on any finite superset
of the collected addresses. The `QuantumComp` translation on the collected
domain uses the same table for every caller. The zero-byte-window
regression includes an out-of-window signer, repeated requests, a coherent
call and a trace-losing branch. The physical-port budget charges one for
each direct query and includes the honest hash costs of key generation,
signing and verification. A comparison indexed by direct calls needs to
retain caller provenance when expanding a classical block.
Erasing the caller tags from the expanded block gives the ordinary
counted signing phase. Its direct-call budget follows the source
syntax and charges none of the signer's internal calls.
[Fixed and sampled runtime laws](../../HashSig/SLHDSA/SHAKE128s/Quantum/RuntimeObserver.lean) ·
[Compiled budget](../../HashSig/SLHDSA/SHAKE128s/Quantum/RuntimeBudget.lean) ·
[Classical caller tags](../../HashSig/SLHDSA/SHAKE128s/Statement/Game/CallerPhase.lean)

**Statement.** Given an adversary in the present game and a syntactic
budget, construct a finite raw domain and a `QuantumComp` execution which
preserves the joint law of the forgery, ordered signing log, verification
result, and all five source counts. The translated program uses at most
$q_H$ direct point calls and $p$ signing requests on each branch. For a
fixed table the equality uses its actual restriction. The sampled
corollary uses one uniform table and transports the observation to the
purified and, where appropriate, compressed runtime.

- Extract a finite domain by recursion over the actual responses of the
  program. Coherent calls include all of `Address B`. A classical block
  is first expanded into its raw and coin program with the real sign
  handler. Use its finite support to collect continuations. Local
  instruments in the existing game have `Fin n` outcomes. Include
  key generation and final verification. The domain construction for the
  memoized experiment also includes every randomizer for each reachable
  framed request. Allow a larger domain for the graph and terminal
  comparison probes. Fix this domain before sampling any seeds, graph
  data, memo answers, or raw table. Use the union over all possible
  graph addresses and probe locations, or a uniform length bound.
- Use the existing restriction laws for a raw-and-coin block. Embed the
  original address register by its byte injection. A direct coherent
  query still acts on the original window and is charged once. Use
  coherent basis preparation and readout for direct classical hashes,
  with the same charge as one direct query. Keep direct-call provenance
  before expanding signing.
- An honest message can exceed the adversary's direct window. Collect
  those honest addresses in the analysis domain. Keep the theorem
  parameter $B$ for the original access interface. The domain collection
  is a proof construction with no oracle cost.
- The observation and cost equality belongs here. Later security hops
  may project away the signer's internal hash count. Where a hop retains
  it as an observation, count the logical randomizer read at the cut.
  Verification has a universal raw cap of 3,929 calls by the existing
  FIPS wire theorem. A sharper cap can replace it after a transport proof.

**Acceptance tests.** Check a program with $B=0$, a signing request
requiring an out-of-window digest read, a repeat of that request, and a
coherent query before or after signing. Exercise a nontrivial measurement
branch with lost mass. Compare all five counters and both budgets. Any
use of a window bound on honest requests must be inferable from the
constructed domain.
[Finite support and restriction](../../VCVio/OracleComp/QueryTracking/RandomOracle/FiniteSupport.lean) ·
[Classical query embedding](../../VCVio/Quantum/Oracle/Classical.lean) ·
[Compressed basis read](../../VCVio/Quantum/Oracle/ClassicalRead.lean) ·
[Verifier cap](../../HashSig/SLHDSA/SHAKE128s/Bridge/Wire/QueryBudget.lean)

## Memoized randomizers

The raw table includes every suffix represented in the finite analysis
domain. Close that domain under changes to both seed blocks so one tape
serves every candidate key. Draw an unmodified base table and an
independent full-response tape on the common suffix type. For public
seed $s$ and randomizer key $k$, write each tape value $T_m$ into the
raw address $k\Vert s\Vert m$. This gives the exact joint law of the
uniform table and its randomizer slice. The signer obtains its memo
by truncating the tape. Coherent queries read all 30 bytes, including
at suffixes that cannot be valid framed requests.
[Raw slice law](../../HashSig/SLHDSA/SHAKE128s/Quantum/RandomizerDomain.lean) ·
[Game sampler](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalMemoSampling.lean)

Fix the tape, base table, public seed and canonical labels, and average
over the slice key last. Stop before signing a valid frame if its memo
randomizer equals the slice key. Use the baseline signer in both
stopped runs. The stopped instrument agrees exactly with the one that
uses the patched signer until the stop. For ordinary terminal leaves,
include a forgery whose parsed randomizer equals the key in the
comparison event. Outside the aliases, the two tables give the same
stock verifier decision and the same strong freshness test. The
patched side uses good setups, so equality of the public seed and
slice key is already covered by the setup charge.
[Signing and verifier agreement](../../HashSig/SLHDSA/SHAKE128s/Quantum/RandomizerAlias.lean)

The stopped branch keeps its incoming state, including a branch whose
original continuation loses all trace. Each of the $p$ signing ranks
identifies at most one key in the common uninterrupted reference.
The terminal parsed nonce identifies at most one further key. Thus
the alias allowance is $(p+1)2^{-128}$. Repeated and invalid signing
requests count toward the same pathwise signing cap.
[First-stop accounting](../../VCVio/Quantum/Comp/StopBeforeQuery.lean) ·
[Wire signing cap](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalAdversary.lean)

At each direct-query rank, the stopped arrival's substate is dominated
by the corresponding state in the uninterrupted reference. A raw
address belongs to at most one slice. This gives mean squared Kraus
difference at most $4\cdot 2^{-128}$ times the arriving trace. Averaging
before composing the $q_H$ direct ranks gives the root charge
$2q_H/2^{64}$.
[Direct-query estimate](../../HashSig/SLHDSA/SHAKE128s/Quantum/RandomizerDisagreement.lean) ·
[History-event hybrid](../../VCVio/Quantum/Comp/HistoryEventHybrid.lean)

Let $p_{\mathrm{memo}}$ denote joint open-game winning mass on publicly
separated keys, with the independent suffix tape and the unmodified base
table. Lean proves

$$
  \operatorname{Adv}_{\mathrm{SUF}}(A)
  \le
  \left(
    \sqrt{p_{\mathrm{memo}}+(p+1)2^{-128}}
    + \frac{2q_H}{2^{64}} + \frac{2q_H+\sqrt{3929}}{2^{64}}
  \right)^2 + 2^{-128}+2^{-165}.
$$

The reference mean gives zero weight to public seed and root pairs that fail
prefix separation. The stock setup term accounts for those pairs. The signer
uses the memo and the reference setup stores the public seed in the unused
PRF field. For each wire adversary and finite direct-query window, choose a
finite domain covering its reference signing frames. Every encoded signing reply comes from
the finite signature type, so taking a union over the possible replies covers
adaptive continuations even when they choose messages longer than the window.
The first request for a valid frame outside the suffix tape has zero mass,
including on branches that later lose trace. The raw domain also contains
every digest input for each covered frame, nonce and public key. Restricting
the extended, truncated tape to the entire frame set gives exactly a uniform
function to 128-bit randomizers. A repeated frame uses the same cell. This is
a distributional statement before observing the signing transcript. The deferred compiler then draws the nonce at the first valid request.
Its actual signing instrument is the one used in the coverage proof.
[Covered stock comparison](../../HashSig/SLHDSA/SHAKE128s/Quantum/SigningFrameDomain.lean) ·
[Prefix-separated memo comparison](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalMemoComparison.lean)

For the separate-hybrid comparison at $q_H=2^{48}$ the squared sum of the two root charges is about
$2^{-28}$. At the maximum caps the exact threshold on $p_{\mathrm{memo}}$
for a strict $2^{-26}$ bound is slightly below $2^{-28}$, because the
verifier, alias and setup terms are positive. The HashSig test library
checks that $p_{\mathrm{memo}}\le(15/16)2^{-28}$ suffices throughout
$p\le2^{64}$ and $q_H\le2^{48}$.
[Benchmark test](../../HashSigTest/SLHDSA/QuantumMemoBenchmark.lean)

The final verification decision can be evaluated on the full canonical
table after the same open execution. Both decisions use the same forgery,
signing log and freshness event. The average mass of a correct
unavailable-cell guess by that verifier is at most $3929/2^{128}$. It
bounds the difference introduced by this change. In particular,

$$
  p_{\mathrm{memo}} \le p_{\mathrm{full\ ver}} + 3929\cdot2^{-128},
$$

where $p_{\mathrm{full\ ver}}$ is the winning mass with full verification
on that open execution, restricted to publicly separated keys and no
unopened match. The benchmark test checks that
$p_{\mathrm{full\ ver}}\le2^{-29}+2^{-33}$ suffices.
The classifier and structural estimate below supply the structural term
of $2^{-29}$. An adaptive FORS bound of $2^{-33}$ would complete this
budget.
[Same-run verifier comparison](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalMemoVerifier.lean)

### Joint direct-query comparison

On each eligible setup the randomizer slice key differs from the public
seed. A hidden-value disagreement requires an address whose first block
decodes to the public seed. A memo-slice disagreement requires an address
whose first block decodes to the slice key. At a given rank, both charges
use the same uninterrupted open reference. The stopped arrivals are
dominated by its arrival states in positive semidefinite order.

Redrawing an unavailable graph cell gives the inverse digest cardinality
on the public-seed block. Averaging the slice key gives the same density
on the complementary block. The two block weights sum to the incoming
trace, so Lean bounds the mean squared Kraus difference at a direct rank
by $4\operatorname{tr}(\rho)/2^{128}$. Composing at most $q_H$ ranks gives
a root charge of $2q_H/2^{64}$ for a common observed event of the stopped
runs, at fixed public seed, padding, base table and memo.
[Joint disagreement and root comparison](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalJointDisagreement.lean)

The stock experiment has exactly the joint sampler's full-table winning mass.
The public seed, raw tape, base table and padding can be drawn before the
graph cells and the slice key. On good setups the full patched table supplies
the tape randomizer. Stopping before the first signing alias preserves the
entire stock instrument when signing uses the baseline open table. At a
terminal forgery the full verifier gives the same decision after removing
the patch if the parsed randomizer differs from the slice key. The reference
therefore pays at most one key guess for each signing request and one at
the terminal output.
[Sampling and stopped signer](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalJointStock.lean)

Writing $r$ for the publicly separated, no-hit full-verifier winning mass on
the open run, Lean proves the following bound for every finite direct-query
window, including at the domain covering all reachable signing frames.

$$
  \operatorname{Adv}_{\mathrm{SUF}}(A)
  \le \left(\sqrt{r + 3929\,2^{-128} + (p+1)2^{-128}}
                + 2q_H/2^{64}\right)^2 + 2^{-128}+2^{-165}.
$$

At $p\le2^{64}$ and $q_H\le2^{48}$, $r\le2^{-27}$ suffices for a strict
$2^{-26}$ bound, and $r\le2^{-29}+2^{-33}$ gives a strict $2^{-27}$ bound.
Both implications are checked. The classifier bounds $r$ by the structural
target-hit mass plus the fresh covered-digest mass on this same reference
run. The sharper structural estimate below leaves a fresh-coverage
allowance of $2^{-29}$ for the stock $2^{-27}$ result. The stopped-run
bound puts the fresh covered-digest mass below $2^{-33}$ at those caps.
[Stock joint inequality](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalJointAdvantage.lean) ·
[Benchmark](../../HashSigTest/SLHDSA/QuantumMemoBenchmark.lean)

## Canonical table and the forgery events

### Representation of honest values

Sample the full answers at structural nodes independently of the base
raw table. A structural address depends only on the secret seed and
responses at lower ranks. Exchanging full answers in reverse rank order
gives the canonical overlay of the sampled table. For fixed public and
$\mathrm{PRF}_{\mathrm{msg}}$ seeds, the raw table on a domain containing every possible
canonical input and the secret seed have the law of independent uniform
draws. This holds in the FIPS 205 answer encoding and retains all 30
bytes at each address. Re-evaluating the honest graph on that same full
table recovers the sampled cells. The wire transport uses a domain
containing both `canonicalDomain` and the compiled game's analysis
domain. Runtime access across the canonical and other addresses remains
a single coherent query to the raw table.
[Exact canonical sampling](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalSampling.lean)

At fixed seeds, honest internal key generation reads the setup's keys
from the full table. At a fixed memo and full table, the honest signing
suffix agrees with the canonical signature assembler. This covers
invalid frames and repeated reads at the same frame. The stock signer
agrees with the assembler when the memo reads $\mathrm{PRF}_{\mathrm{msg}}$ from the full
table. The digest is still read from the ambient raw table. The wire experiment's
fixed-table observation law allows any finite superset of the original
analysis domain. Distinct prefixes also let a fixed graph representation
use an empty eligible digest database at initialization.
[Memoized signer](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalSigner.lean) ·
[Finite-domain observation](../../HashSig/SLHDSA/SHAKE128s/Quantum/RuntimeObserver.lean)

A sufficient separation event concerns the public seed alone. If an
honest digest input equals an honest structural input, $\mathrm{PK.seed}$
equals the first 16 bytes of a bounded structural address. Those bytes
encode a 3-bit layer and 54-bit tree, extended to 4 and 12 bytes. Thus
there are at most $2^{57}$ such seeds and the exception probability
is at most $2^{-71}$. The count requires uniformity of the seed and
the structural address bounds. It avoids requiring independence of the
seed and public root for the separation estimate. Apply it on valid
key-generation and signing branches. Retain all other byte strings and
answer tails in the adversary's oracle.
[Presampling](../../HashSig/SLHDSA/SHAKE128s/Proof/CanonicalGraph/Programming.lean) ·
[Structural signing at a fixed digest](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalSigningCore.lean) ·
[Address separation](../../HashSig/SLHDSA/SHAKE128s/Proof/HashSeparation.lean) ·
[Structural bounds](../../HashSig/SLHDSA/SHAKE128s/Proof/AddressBounds.lean)

### A fixed-table classifier and three events

The classifier uses the submitted signature, the actual stock verifier
trace, and the canonical graph. Sparse replay starts with the warm
graph cache and adds only the verifier's own reads. It preserves the
verification decision and reconstructs the canonical cells. Quantum
queries keep their registers coherent throughout.

| Event | Witness | Bound |
|---|---|---|
| Covered fresh digest | Its raw digest address is absent from the signing log, and each FORS index has been disclosed at its own instance and tree. | The stopped-run load-guard bound below. |
| Off-canonical match | The stock verifier reads a deviating structural payload and receives its row's canonical 128-bit output. | The raw-address target search bound below. |
| Unavailable value | The stock verifier reads a canonical FORS secret or a WOTS chain value before disclosure. | The existing unopened-hit allowance. |

The canonical case identifies the exact signature bytes. The wire log
invariant identifies the served digest ledger at each terminal outcome
of positive weight. Invalid requests append an absent reply and serve
no digest. Repeated valid requests append the same reply and digest.
If the canonical signature uses a logged digest address, framing
injectivity and the byte parser's round trip identify a replay.
A new randomizer on the same frame can still use an unlogged address.

The two events inside the no-hit residual can overlap. The averaged
bound uses the same open run and separation filter for both.
[Fixed-table classifier](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalVerifierClassification.lean) ·
[Signing-log provenance](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalSigningLog.lean) ·
[Residual event bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalForgeryEvents.lean)

## Adaptive FORS coverage

The whole-run theorem bounds the fresh covered-digest mass in the separated
canonical memo game. Let $p\le 2^{64}$ be the signing cap, $q_H$ the
direct-query cap, and $\alpha=5/2^{128}$. Write $B=2^{-91}$ and let
$\Gamma(p)$ be the mean coverage under $p$ independent disclosures
from an empty ledger. The overflow probability of those disclosures is
at most $g=2^{-60}$. The bound is

$$
  2g+\alpha q_H+
  \left(\sqrt{\alpha q_H}+
    (q_H\sqrt{12}+1)\sqrt{2\Gamma(p)+\alpha Bq_H}\right)^2.
$$

The continuation stops at the first ledger with 41 disclosed leaves
in one tree of any instance. The first two terms bound that crossing
mass, including bias from reads at occupied cells. On live branches the
coverage score is $u(2-u)$, where $u$ is the backward probability that
some eligible occupied digest becomes covered. The auxiliary score is
$G_B(M)=2M-M^2/B$, with $M$ the backward mean for a uniform candidate.
The Lean score interface specializes its optional mean threshold to $2$,
so only the load guard controls stopping.

A fresh signing request consumes one ideal disclosure and excludes
its exact digest address from eligibility. Repeat and invalid requests
leave the disclosure horizon unchanged. Both count as signing requests.
Distinct frames with the same nonce have distinct raw addresses. The
terminal read checks coverage and freshness on the stock wire log,
including valid digest addresses outside the direct-query window.

### Finite domain for the terminal digest

The forgery domain contains the direct window, the source analysis
domain, and the full digest-address families for covered signing and
terminal frames. The support certificate adds a frame marker at each
syntactic return. Its zero-branch theorem applies to the original
reference program. Every valid forgery observed with positive mass
therefore reads its digest from the sampled raw table, including a
forgery at a frame that was never signed.

Restricting the base table to this domain gives a jointly uniform raw
function. Restricting the independent memo to covered signing frames
gives a jointly uniform randomizer function before observing any
transcript. The stock bound and its numerical benchmark
apply to this enlarged domain with the same direct and signing
budgets.
[Finite forgery domain](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForgeryFrameDomain.lean) ·
[Domain-parametric stock bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalTargetSearch.lean)

### Transport to the compressed runtime

The compiler carries the disclosure ledger through the stock wire adversary.
For each fixed base table and memo it preserves the full instrument followed
by any terminal continuation. A direct call uses one coherent base query.
The routing sends the base translation into a uniform auxiliary response
on addresses answered by the overlay and restores the auxiliary register
after the query. Signing reads the honest digest in the computational basis
and computes the canonical signature locally. The terminal read tests the
stock fresh-address predicate with the actual signature and signing log.
[Coherent overlay](../../VCVio/Quantum/Oracle/Overlay.lean) ·
[Wire compiler](../../HashSig/SLHDSA/SHAKE128s/Quantum/CoverageTransport.lean)

Averaging over the full 30-byte table and keeping the public-prefix filter
gives `meanPrefixSeparatedFreshCoveredDigestMass_eq_compressed`. The
initially empty database serves all calls. Each direct source call spends
one unit of $q_H$, each request can spend one signing read, and the terminal
test can spend one more read. The compiled total is at most $q_H+p+1$.
The adaptive score estimates need the two source budgets separately.
[Sampling equality](../../HashSig/SLHDSA/SHAKE128s/Quantum/CoverageSampling.lean) ·
[Source accounting](../../HashSig/SLHDSA/SHAKE128s/Quantum/CoverageBudget.lean)

For each reachable signing frame, the first request has the same arrival
instrument after redrawing only that frame's nonce. This holds jointly for
the compressed database, the disclosure ledger, and the entire adversary
workspace. Drawing an independent nonce at this arrival and installing it
for the continuation gives the presampled memo law. The whole-run equality
`meanPrefixSeparatedFreshCoveredDigestMass_eq_deferred` starts with an
empty cache. It samples at first use, reuses the installed nonce on later
requests, and keeps the original public-prefix filter. The terminal test
recovers each signed frame's nonce from the actual signature bytes in the log.
The equality holds for every finite direct-query window.
[First signing arrival](../../HashSig/SLHDSA/SHAKE128s/Quantum/CoverageArrival.lean) ·
[Adaptive cache completion](../../HashSig/SLHDSA/SHAKE128s/Quantum/DeferredMemo.lean) ·
[Stock residual equality](../../HashSig/SLHDSA/SHAKE128s/Quantum/DeferredWire.lean)

### Independent-disclosure moment

For $p\le 2^{64}$, condition on the number $T$ of independent disclosures
at a uniform candidate's instance. Conditional on the instance indicators,
each of the 14 candidate leaves is hit independently with probability at
most $T/4096$. Thus $\Gamma(p)\le2^{-168}\operatorname E[T^{14}]$.
Expand the moment in falling factorials. The instance-hit rate is $2^{-63}$,
so $\operatorname E[(T)_j]=(p)_j 2^{-63j}\le 2^j$.
The Stirling sum is $20{,}732{,}504{,}062$, which gives
$\Gamma(p)\le20{,}732{,}504{,}062/2^{168}$.
[Independent-disclosure moment](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsLoad.lean)

### Threshold-based diagnostic

The earlier threshold calculation illustrates the cost of charging every
query at a fixed cutoff. Write $w$ for the occupied-address charge, $a=2\Gamma(p)$,
and $c=q_H\sqrt{12}+1$. For $\tau>0$,

$$
  \epsilon_{\mathrm{cov}}
  = w+a/\tau+c^2\tau+2c\sqrt{a+w\tau}
  \;\ge\; w+4c\sqrt{a}.
$$

The cross term alone is at least $2c\sqrt a$, and the two other
threshold-dependent terms contribute at least as much. With $w=0$,
the full floor $4c\sqrt a$ is attained at $\tau=\sqrt a/c$. At the
benchmark the cross-term floor is about $2^{-15.58}$ and the
threshold-only floor is about $2^{-14.58}$. Tuning $\tau$ cannot
recover a quadratic-in-query search term of order $q_H^2\Gamma$ from
this formula. The load-guard proof instead uses the actual mean at each query and
carries its scaled score through the continuation.

The table fixes $p=2^{64}$ and uses the independent-disclosure enclosure
for $\Gamma(2^{64})\approx 2^{-133.749}$. Each column chooses the dyadic
$\tau$ giving the smallest uncapped coverage formula on the grid
$2^{-1},\ldots,2^{-240}$, then caps the result at one. These are
conditional FORS coverage estimates.

| Direct queries | Fixed $\tau$ | Per-signature occupancy $5p(q_H+2)/2^{128}$ | Threshold estimate | Amortized $\tau$ | Coverage with proposed amortization |
|---:|---:|---:|---:|---:|---:|
| $2^{48}$ | $2^{-117}$ | $2^{-13.678}$ | $2^{-12.735}$ | $2^{-116}$ | $2^{-14.577}$ |
| $2^{52}$ | $2^{-121}$ | $2^{-9.678}$ | $2^{-8.735}$ | $2^{-120}$ | $2^{-10.577}$ |
| $2^{56}$ | $2^{-125}$ | $2^{-5.678}$ | $2^{-4.735}$ | $2^{-124}$ | $2^{-6.577}$ |
| $2^{60}$ | $2^{-129}$ | $2^{-1.678}$ | $2^{-0.735}$ | $2^{-128}$ | $2^{-2.577}$ |
| $2^{64}$ | $2^{-133}$ | $5$ to displayed precision | $1$ | $2^{-132}$ | $1$ |

The per-signature occupancy term dominates these examples. Its $p q_H$
dependence comes from bounding each fresh frame by the full direct-query
cap. It is a proof charge. The existence of a corresponding forgery
attack has not been established. Even with the proposed amortization,
the threshold alone makes this formula vacuous at $q_H=2^{64}$.

Reproduce both columns with
`python3 scripts/slh-dsa/quantum-coverage.py --frontier` from the
repository root.
[Numerical evaluator](../../scripts/slh-dsa/quantum-coverage.py)

### Amortizing occupied addresses over fresh frames

Retain the actual occupied mass $W$ from
`freshUnionScore_le_add_occupied`. In the canonical memo game, let $U$
be the expected number of occupied cells in digest-address families
of frames that have never been signed. This is a diagonal observable
on the joint database and history. The two masks serve different
purposes. At a fresh signing read, the occupancy count removes the
**entire frame**. The coverage score still excludes only the **exact
signed digest address**, since the same frame with another randomizer
can be a fresh forgery.

Lean proves two transition laws for finite compressed-oracle amplitudes.

1. At a fresh frame, average over its uniform randomizer. By
   `sum_filled` and injectivity within the family, the incoming
   expected occupation of the whole family is $2^{128}W$. After
   the read the family is outside the count. For each choice of
   randomizer, the outside-family count is constant on the fibre
   and the summed classical read preserves its norm. The exact identity in
   `signingPostOccupancy_add_family_eq` gives
   $U_{\mathrm{out}}+2^{128}W=U_{\mathrm{in}}$.
2. A direct query increases $U$ by at most the incoming trace $t$.
   Use the orthogonal blocks indexed by the input address, the
   answer Fourier character, and the other cells. Within each
   block the unchanged-cell count is constant, the matrix
   preserves the norm, and the selected cell changes a single
   occupation indicator. `occupancy_query_le_trace` proves the expectation inequality
   for coherent inputs, including an untouched workspace, without measuring the address.

Initialize $U=0$ after canonical setup with the safe seed. The
memoized nonce uses a private sample. Honest structural operations
stay outside the counted families. Memo hits and invalid requests
leave the count unchanged or decrease it through lost trace. A
frame never becomes fresh again. The port lemmas lift these laws to
mixed inputs. The deferred sampler supplies a uniform nonce on each
first request, independent of the full incoming state.

With augmented score $\Psi=\Phi+5U/2^{128}$, the per-signature
$5W$ charge cancels against the drop in $U$. For $r$ remaining direct
points, reserve $(5/2^{128})rt$ alongside $\Psi$ inside the inner
square root of the continuation bound. Spend one direct point
to cover the growth of $U$. This gives the candidate substitution
$w=5q_H/2^{128}$ in the same coverage formula. At the benchmark
the amortized occupancy alone is about $2^{-77.68}$. The Lean
probes check the scalar cancellation and a conditional coverage
bound below $2^{-14}$ using $\Gamma\le2^{-133}$ and $\tau=2^{-116}$.
`freshUnionScore_add_occupancy_le` combines the two signing estimates
on the same incoming state. It takes an injective joint encoding of randomizer
and frame. `raw_family_injective` provides this property when the finite
domain contains the raw addresses. The runtime reserve uses the finite signing scope from the wire program.
The stopped-run induction carries it through each measurement and port.

Exercise a previously queried frame, a repeat after more direct
queries, two distinct frames with the same randomizer, and a
terminal forgery of a signed frame at a different randomizer.
The runtime proof counts the entire family once for occupancy and
keeps its other nonce addresses eligible for coverage.
[Occupancy transitions](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsOccupancy.lean) ·
[Exact occupied-mass charge](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsUnionSigning.lean) ·
[Checked arithmetic probes](slh-dsa-qrom-proof-probes.lean.txt)

### Bounding the mean by controlling FORS load

A query is charged at the actual ledger mean $M$. For an incoming branch
of trace $t$, Lean proves
$\sqrt{\Phi'}\le\sqrt{\Phi}+\sqrt{12Mt}$ for the full compressed
query and uses the actual backward mean for the terminal digest read.
[Direct-query bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsUnionQuery.lean) ·
[Terminal-read bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsUnionRead.lean)

Stop when some FORS instance has exposed more than 40 distinct leaves in
one tree. Starting from any live ledger, every successor ledger then has
at most 41 disclosed leaves per tree and instance, including successors
where the stop fires. After $n\le 2^{64}$ further independent disclosures,
the number $T$ that hit a fixed candidate instance has binomial law with
parameter $2^{-63}$. Conditional on that instance and the disclosure tape,
the 14 candidate positions are independent uniform leaves. Their coverage
probability is bounded by $(41+T)^{14}/2^{168}$. Expanding the shifted
moment in falling factorials and using $\mathbb E[(T)_j]\le 2^j$ gives
the uniform successor mean bound $B=2^{-91}$. This estimate includes the
remaining disclosures. Lean proves this comparison for every raw encoding equivalent to the 30-byte
answer. The proof averages the terminal coverage count over instances, then
advances the load at just the instance selected by each disclosure. The same
comparison with zero initial load gives $\Gamma\le2^{-133}$ from the empty
ledger. The successor estimate applies to every answer, including the first
answer to expose a forty-first leaf.
[Ledger comparison and concrete read bounds](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsLoad.lean)

Apply the concave read inequality to the successor mean divided by $B$.
The resulting score $G_B(M)=2M-M^2/B$ lies between $M$ and $2M$.
The ideal uniform average of the successor means is the incoming
backward mean. Lean proves that the actual read increases expected scored
mass by at most $5BW$, where $W$ is the occupied mass. This also controls
interference between empty and occupied cells. For a fresh frame the
nonce must be uniform and independent of the incoming database. Retiring
the frame then pays the charge using occupancy weighted by $5B/2^{128}$.
[Scaled read inequality](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsPotential.lean)

Use two continuation budgets. Write $\alpha=5/2^{128}$, $U$ for
unsigned-frame occupancy and $r$ for the remaining direct queries. The
budgets are $P=\Phi+\alpha(U+rt)$ and $A=G_B(M)t+\alpha B(U+rt)$.
A fresh signing read keeps both budgets from increasing after summing
the branches. It consumes one ideal disclosure. Invalid requests and
repeated frames leave that horizon unchanged. Each direct query uses a
unit of $r$, keeps $A$ from increasing, and increases $\sqrt{P}$ by
at most $\sqrt{12 A}$. The scalar query step and the branch-sum inequality
give the continuation envelope $(\sqrt P+(r\sqrt{12}+1)\sqrt A)^2$.
At termination $Mt\le A$ covers the terminal digest read. The budgets
use unnormalized branch traces, including when the adversary chooses
whether to make another direct query.

`stoppedDeferredMemoRun_le_of_budget` supplies the common induction for
the crossing mass and live payoff. It follows the source's actual nonce
choices and mixed instrument posts. The live proof applies Minkowski to
the two budgets jointly over the nonce and reply, using
`ContinuationBudget.Step.tsum_rpow_le`. The signing macro spends no
direct unit. The terminal instrument sees the reached wire log, ledger
and private register.
[Stopped-run induction](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsRunBudget.lean) ·
[Live budgets](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsLiveBudget.lean) ·
[Fresh-signing composition](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsFreshBudget.lean)

The database score is a diagonal potential. Local operations
contract its sum across outcomes. The actual direct-call macro grows
its root by at most $\sqrt{12Mt}$ on a mixed state of trace $t$,
including local preparation, the compressed query, and decoding.
The compiled program also has total-table support at each physical
query. Decompressing any one cell at a query arrival rules out a
blank answer at that cell. The direct-call macro increases the expected
occupancy of any fixed address mask by at most $t$. During a direct
call the nonce cache is fixed, so the unsigned-frame mask can be held
fixed. This lets each direct query spend one unit of the reserve $rt$.

`signingPostMeanScore_add_occupancy_le` checks the auxiliary-budget
signing contraction in an unnormalized pure joint state. It averages
a uniform fresh randomizer independent of the incoming state, sums
the read over workspace and database fibres, and retires the frame's
entire address family at the same rate. Each branch of the actual
compressed basis read is conjugation by the database block for its answer
tensored with the identity on the held register. The mixed-state signing proof
identifies each block's action on a vector with
the one-cell read on each workspace and remaining-database fibre. It then sums
the result over a positive decomposition of the incoming state. The resulting
contractions hold for arbitrary trace, including a branch that loses mass. The adaptive cache-completion theorem
supplies a fresh nonce inside the signing transition. Its induction conditions
on the installed cache and averages over its independent completions. A repeat
uses the same nonce. At an in-domain signing read, `record_coverageSign` records the
observed digest on its full branch. Any intervening oracle program preserves the
recorded answer, and `run₂_coverageSign_recorded` gives the same signature and
digest upon rereading that address. The deferred wire run preserves a
record of the nonce and complete digest for each installed frame. The
record agrees with the cache, the disclosure ledger and the compressed
database. A repeat preserves the disclosed leaf sets. For a fresh in-tape
frame, the deferred port averages the scores of its actual
signing replies over the installed nonce. The candidate score and guard score
retire the full address family at rate $5/2^{128}$. The scaled mean retires it
at rate $5B/2^{128}$, where $B=2^{-91}$ bounds each successor of a live ledger.
Only the exact digest address is removed from candidate eligibility. On answers
that cross the guard, the incoming overflow budget pays the full post-signing
trace. The same inequality retains the successor budget on every live answer.
The terminal provenance proof matches installed nonces to parsed wire
replies and puts the valid forgery frame in the raw domain. The terminal
basis-read inequality charges the same live budgets at this address.
[Mixed signing estimates](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsSigningState.lean) ·
[Stock signing transition](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsSigningPort.lean)
[Compressed basis read](../../VCVio/Quantum/Oracle/Compressed/BasisRead.lean) ·
[Recorded signing history](../../HashSig/SLHDSA/SHAKE128s/Quantum/CoverageHistory.lean) ·
[Recorded table answers](../../VCVio/Quantum/Oracle/Compressed/RecordedAnswer.lean) ·
[Repeated signing](../../HashSig/SLHDSA/SHAKE128s/Quantum/CoverageRepeat.lean) ·
[Terminal provenance](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsNonceLog.lean) ·
[Terminal charge](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsTerminalBudget.lean)

[Continuation theorem](../../VCVio/Quantum/Comp/ContinuationBudget.lean) ·
[Mixed-state query score](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsQueryState.lean) ·
[Reachable database support](../../HashSig/SLHDSA/SHAKE128s/Quantum/CoverageValidity.lean) ·
[Mean and occupancy contraction](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsMeanOccupancy.lean)

The deferred run bounds its success by the sum of the first-crossing trace
and the terminal success mass on branches that stay within the load guard.
The first crossing charges the unnormalized trace of the first state whose
ledger reaches the guard, even if the unstopped continuation would later
lose trace. The guard uses the same
disclosed leaves as the forgery event. For a horizon of at most $2^{64}$
further disclosures, the mean bound $B$ holds before and immediately
after a live step.
[Load guard on the deferred run](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsLoadGuard.lean)

The independent overflow estimate is $2^{104}/41!<2^{-60}$ from
choosing 41 hits at a fixed instance and summing over instances.
The guard budget scores that backward probability by $u(2-u)$.
At the crossing this score equals one and pays the full trace. Fresh
signing contracts the expected score with its occupancy reserve, and
each direct query spends one unit of that reserve. The actual crossing
mass is therefore at most $2/2^{60}+5q_H/2^{128}$.
[Actual crossing bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsGuardBudget.lean)

The live budget starts with an empty database, so its only initial
candidate charge comes from the reserve. The two initial budgets give
the bound at the start of this section. The numerical enclosure at
$p=2^{64}$ and $q_H=2^{48}$ uses the unrounded moment and is less than
$2^{-33}$.
[Benchmark arithmetic](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsSecurity.lean)

## Structural and secret-value bounds

### Off-canonical structural match

A deviating structural payload has one 128-bit target, the truncated
canonical output at its parsed parent. These addresses lie in the
finite analysis domain and read the base table at every ledger.
Public-prefix separation excludes all honest message digest reads
from the target set.

The exact addressed coupling samples an avoiding table and patches
its marked cells with full 240-bit labels. The raw table and its
matching-address set have the same joint law as before the coupling.
Fix the avoiding table. The baseline run then has no dependence on the
marks, which have incidence at most $2^{-128}$ per address. The root
comparison charges each direct call by $2/2^{64}$ and preserves every
signing operation.

For an output of that run, the full verifier agrees across the patch
until its first marked address. The baseline verifier log is fixed
given that output and contains at most $v=3{,}929$ queries, so its hit
mass is at most $v/2^{128}$. Combining the two estimates gives

$$
  \epsilon_{\mathrm{target}} \le
     (2q_H+\sqrt v)^2\,2^{-128}.
$$

The theorem averages this estimate over the same independent memo and
publicly separated setups as the residual comparison. At the benchmark
the structural contribution is at most $33/2^{35}$. Fresh covered-digest
mass at most $2^{-29}$ suffices for stock advantage below $2^{-27}$.
The test library checks this implication for the deferred experiment.
[Addressed table coupling](../../HashSig/SLHDSA/SHAKE128s/Quantum/OffCanonicalTable.lean) ·
[Sampled table hybrid](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalTableHybrid.lean) ·
[Structural target bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalTargetSearch.lean) ·
[Benchmark](../../HashSigTest/SLHDSA/QuantumMemoBenchmark.lean)

### Unavailable canonical value

**Statement.** Use the real classical verifier trace to test for a
canonical raw input carrying a correctly guessed value from a coordinate
still unavailable under the signing log. If a terminal claim is not
present on that trace, compute an explicit bounded list of extra probes
and charge their generation and checks. An unopened FORS leaf secret,
a WOTS value below the honest digit, and the secret derivation seed at
a PRF input belong to this event through the structural locator.
The target is a cost on the scale of
$(2q_H+\sqrt{v+b})^2 2^{-128}$. Aim for $b=0$. In the transcription,
the verifier reads every FORS leaf claim and every WOTS claim whose
digit is below $w-1$. An unavailable WOTS claim is strictly below
the honest digit and hence below $w-1$. Transport these witness
reads to the stock verifier. A fallback can use the broader list of
at most 259 explicit probes. Prove that the list is computed from
the existing verification trace and charge any additional reads.

Define the reference at each realization of the base raw table, graph
labels, tails, seeds and memo coins. The reference answers a canonical point from the graph only when its children are
available at the current signing ledger, using `openAt`. All other
points use the base table. Newly disclosed values may change this
comparison oracle. The real table remains fixed. The stored signer
log and honest digest and structural responses have the same semantics
given a common history. The digest address separation is needed even
when an adversary previously queried a structural address in superposition.

The decisive local statement is about one common reference process.
For a raw locator coordinate $i$, consider the unnormalized substate
at a reached direct-query rank restricted to histories before the first
release of $i$. Resampling only $i$ while holding the other draws fixed
leaves that substate unchanged.
Use monotone availability, closure of the graph, and signer congruence.
Use `children_alwaysAvailable_or_singleton` to identify the one-child
inputs on which the two tables can differ. In the redraw induction,
take the new digest from the common digest table, decide whether it
releases $i$, and drop released branches before
using the assembly congruence. The parked substate keeps its original
trace. The raw input parser must locate the one protected coordinate
without inspecting its value. Then averaging the disagreement projector
over that one coordinate gives density $2^{-128}$ times its locator
projector. Sum those disjoint locator projectors on the **same**
reference state. This gives a per-call weight bound independent of the
number of graph nodes. A family of separately optimized reference
states would not have that property.

The concrete overlay agrees with the full raw table away from unopened
matches of the graph's locator. Redrawing a coordinate preserves its own
availability at every ledger. On a good setup, signing uses the same
digest in both overlays. The signer advances the ledger before comparing
responses, and redrawing a cell preserves the response on branches that
leave it unavailable.

The prefix theorem now composes these local laws for a coherent raw port
and request-indexed signing ports. At any selected direct rank, the two
reference runs have equal branch maps at each arrival whose ledger leaves
the coordinate unavailable. This equality preserves the full incoming
substate. Releasing branches can have different outputs. The ledger
only appends digests, so those branches contribute zero at later
unavailable arrivals.
[Canonical overlay and signer](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalOverlay.lean) ·
[Selected-call prefix](../../VCVio/Quantum/Comp/RankPrefix.lean) ·
[Canonical prefix](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalRankPrefix.lean)

For each direct rank, `directMatchMass` sums the physical address marginal over every
distinct arrival. The prefix instrument bounds the sum of any finite subset of branch
traces by the incoming trace. Passing to the full sum preserves the inequality, including
for programs with infinitely many possible local outcomes. With input trace $t$, the
expected unopened-match mass at one rank is at most $t/2^{128}$. Every rank at or above
the syntactic direct cap $q_H$ has zero mass. The expected sum over all natural ranks is
therefore at most $q_H t/2^{128}$.
[Direct-rank bounds](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalArrivalBudget.lean)

The terminal instrument reports the final signing ledger, returned value and residual
substate of this same reference interpreter. Redrawing a still-unavailable coordinate
preserves that branch, the open verifier table and the public key. Thus it preserves each
position in the adaptive verification log, including the address the verifier chooses.
The fixed-ledger first-hit theorem transfers a full-table verifier hit to one of these
positions. When there is no hit, the stock verifier gives the same decision on the two
tables. On the reference run, either verifier's acceptance mass is bounded by
the other's acceptance mass on outcomes without an unopened match, plus the hit
weight. Both use the same freshness test. Averaging and summing over
the actual terminal branches bounds that weight by
$3929t/2^{128}$, including when the adversary made zero direct calls.
[Terminal verifier bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalTerminal.lean)

The reference adapter takes the wire adversary's original program, preserves its
workspace, relabels all 30 answer bytes, returns only the signature to the adversary, and
records the ordered signing log. Its direct-port cap follows from the source program's
separate budgets. With a uniform graph cell table, and the base, memo, seeds and padding
fixed independently of those cells, write $D$ for expected total direct match weight
and $T$ for reference terminal verifier-hit weight. Lean proves
$(2\sqrt{q_H D}+\sqrt T)^2 \le (2q_H+\sqrt{3929})^2/2^{128}$.
This charge is below $2^{-29}$ at $q_H=2^{48}$ and $p=2^{64}$.
[Wire adapter and benchmark](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalAdversary.lean)

The checked two-coordinate example makes a coherent call, then releases
a coordinate on one branch of a prior measurement, and makes a second
coherent call. Resampling an unopened value preserves the entire
unnormalized pre-query substate. The released coordinate carries half
the trace and contributes zero to the next unopened-match projector.
The other coordinate can still contribute half for a matching sample.
The terminal probe checks a still-unopened match that neither coherent
call tried. It uses the same reference branch. The stock FIPS 205
verifier's chronological raw log agrees with the paper replay's query
relation, and the unopened first-hit event is the same under the full
and open overlays at a fixed ledger. The log length is at most 3,929.
[Redraw and projector lemmas](../../HashSig/SLHDSA/SHAKE128s/Quantum/HiddenRelease.lean) ·
[Release regression](../../HashSigTest/SLHDSA/QuantumHiddenRelease.lean) ·
[Stock verifier trace](../../HashSig/SLHDSA/SHAKE128s/Quantum/HiddenVerifier.lean)

The history-dependent hybrid compares two runtimes using a coherent
control bit. Each diagonal block recovers one run on the same
initial state. Local instruments are common to both runs. A signing
result has the same Kraus operator in each run. Each selected direct
rank incurs the square root of the Kraus difference on the open run's
incoming substate. A terminal
contraction can depend on the final ledger and output. The one-query
estimate bounds its squared Kraus difference by four times the diagonal
mass on disagreement addresses, including spectator registers.
[History-dependent hybrid](../../VCVio/Quantum/Comp/HistoryHybrid.lean) ·
[Oracle disagreement](../../VCVio/Quantum/Oracle/OracleDisagreement.lean)

At a good canonical setup, the full and open runs share each signing
transition. Only direct queries advance the discrepancy rank. The
fixed-setup hybrid holds for any common terminal event. Averaging its
inequality with the good-setup indicator and applying the verifier
comparison gives
\[
  \sqrt{p_{\mathrm{full}}}
  \le \sqrt{p_{\mathrm{open}}} + 2\sqrt{q_H D} + \sqrt T .
\]
The two acceptance weights include only good setups. The charges $D$
and $T$ average all cells in the same open run, with the base table,
memo, seeds, and response tails held fixed. The terminal test uses the
same freshness predicate on both sides.
[Fixed-setup hybrid](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalHybrid.lean) ·
[Averaged root bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalAverageHybrid.lean)

At a fixed full canonical table, the split-port adversary has the same
instrument as the wire source program. A basis read and a coherent
query consult the same raw word. Signing supplies only the reply bytes
to the source continuation. When the memo reads $\mathrm{PRF}_{\mathrm{msg}}$ from the full
table, erasing the analysis ledger preserves the stock adversary's
forgery, ordered signing log, and unnormalized workspace.
[Fixed-table wire adversary](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalTransport.lean)

The full overlay with its table-derived memo now has an exact wire-game
interpretation. Stock FIPS key generation has the joint law of the
canonical keys and the full raw table. The finite domain contains the
canonical addresses and the entire wire analysis domain, including
honest reads outside the adversary’s window. The weighted-outcome law
preserves the forgery, ordered log, stock verification decision and
branch weight. It projects away the separate source-count record.
The theorem `advantage_eq_mean_fullWireWinMass` identifies the original
SUF-CMA advantage with the mean of the `wireAcceptanceEvent` on
`fullTerminal`, starting with empty logs. Strong freshness still permits
a new valid signature on a previously signed request.
[Terminal acceptance](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalWireObservation.lean) ·
[Key generation and verification](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalExperiment.lean) ·
[Weighted wire-game law](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalGameLaw.lean)

On good setups, the PRF and public seeds differ. Canonical programming
therefore preserves the full answer at every $\mathrm{PRF}_{\mathrm{msg}}$ input. With the
base table and seeds fixed, the stock memo is constant across draws of
the cells and response tails. This suffices for the hidden-value
comparison. The open-game memo comparison then accounts for direct
queries to the PRF slice and for honest aliases.
[Stock memo law](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalWireObservation.lean)

The excluded-setup probability under the canonical sampler is at
most $2^{-128}+2^{-165}$. The first term charges equal seeds. The
second uses the joint uniform law of the public seed and the root
cell to bound the address-prefix event. Each setup contributes at
most one unit of winning mass.
[Setup charge](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalSetupCharge.lean)

The stock-to-open comparison averages first over cells and then over
the base table, response tails, and two seeds. Let $p_{\mathrm{open}}$
be the open-game winning mass with the base-table memo, counting
only good setups in the original sampling measure. Lean proves
\[
  \operatorname{Adv}_{\mathrm{SUF}}(A)
  \le
  \left(\sqrt{p_{\mathrm{open}}}
          + \frac{2q_H+\sqrt{3929}}{2^{64}}\right)^2
  + 2^{-128} + 2^{-165}.
\]
The hidden-value charge grows quadratically after squaring. Its
squared value is below $2^{-29}$ for $q_H\le 2^{48}$ and reaches one
near $q_H=2^{63}$. The memo comparison carries this charge to the
independent-tape game.
[Stock-to-open comparison](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalOpenExperiment.lean)

**Go/no-go tests.** Build an addressed toy graph with two secret
coordinates, one release and two distinct locator projections.
A query before release has mass at most the single-value density
after averaging. A query of the known value after release can have
weight one and must be outside the pre-release charge. Exercise a
release between two coherent queries, branching before the first
query, and a verifier witness with no previous matching query. Check
the graph closure and locator invariant on FORS paths, WOTS steps and
PRF nodes. If either invariant needs to be weakened, expose the
resulting incidence factor and re-evaluate the caps. A generic
unaddressed collision estimate of order $q_H^3/2^{128}$ is already
vacuous at $q_H=2^{48}$. Charging the virtual graph traversal or all
signer's internal calls to the hybrid also loses the intended bound.
[Open overlay and signing congruence](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalOverlay.lean) ·
[Signature dependence on available cells](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalSignatureReads.lean) ·
[Sensitive inputs and their locator](../../HashSig/SLHDSA/SHAKE128s/Quantum/CanonicalAvailability.lean) ·
[Claimed inputs on the stock verifier path](../../HashSig/SLHDSA/SHAKE128s/Quantum/VerifierClaims.lean)

### Literature boundary

The addressed approach takes the canonical-table statements already
available for the exact SHAKE profile as its starting point.
Hülsing–Kudinov and the EasyCrypt development are references for the
WOTS-TW checksum argument and component reductions. Their interactive
multi-target games have specific setup, challenge and opening
interfaces. If a library component is imported from this route, name
the reduction constructed from the forger, show its interface
simulation, and prove all overhead. In particular the tight
multi-target DSPR term should only enter an unconditional theorem
after a matching proof. SHRINCS describes a compressed-oracle
alternative for adaptive digest coverage with an additional
hypothesis. The FORS proposal here instead states the local score
invariants it needs and leaves their runtime lift explicit.
[Repaired SPHINCS+ proof](https://eprint.iacr.org/2022/346) ·
[EasyCrypt development](https://eprint.iacr.org/2024/910) ·
[T-openPRE and DSPR](https://eprint.iacr.org/2019/492) ·
[SHRINCS analysis, §7 and Appendix F](https://github.com/SHRINCS/Security-Analysis)

## Work order and review gates

| Slice | Ready when |
|---|---|
| Exact runtime transport | Finite-support and basis-read probes pass with shared addresses and five caller counts. The public adversary class and budgets are preserved. |
| Fixed-table classifier | The explicit-randomizer same-pair case, fresh pair case and actual verifier-read provenance all type-check against the existing game. |
| Canonical memo representation | Full raw answer law, safe seed, pure assembly, and no added setup queries in the information-theoretic representation are verified. |
| Whole-run FORS | The stopped-run theorem uses the actual mixed states and accounts for both guard crossings and live terminal reads. The checked envelope is below $2^{-33}$ at the benchmark. |
| Memo comparison | The full-answer coupling and prefix comparison are proved. The cutoff regression retains the pre-stop state even when the original continuation loses all trace. The direct-only root bound and alias allowance use separate pathwise caps. |
| Off-canonical probability | Raw row masks and the verifier first-hit lemma yield a nonvacuous addressed term at the caps. |
| Hidden-coordinate probability | Dynamic open-table comparison passes the toy release test with one common reference. Its verifier witnesses and incidence constants are tied to the actual classifier. |
| Main theorem | Each term has a checked source and a budget. Substitute at the target caps and independently re-evaluate the composition. |

The general stock bound assembles the runtime transport, fixed-table
classifier, memo comparison, structural search and whole-run FORS bound.
The benchmark instantiates that chain over actual adversaries with the
two resource caps. The production theorem is exported through `HashSig`.
[Review series](slh-dsa-qrom-review-plan.md) ·
[Whole-run and stock bounds](../../HashSig/SLHDSA/SHAKE128s/Quantum/ForsSecurity.lean)

Put general matrix, trace and tensor facts in QuantumFoundations only
when the statement belongs at that layer. Keep program semantics
and reusable oracle hybrids in VCVio. Keep the typed witness,
framing, encodings, parameter counts and concrete theorem in HashSig.
A helper belongs at a shared boundary when it has a clear statement
without the scheme's data. Preserve local names and direct proofs
when a generic interface would increase the amount a reader has
to unfold. Use ordinary public sections and selective exposure.

Before committing a production slice, review its public theorem types
and work counts independently, exercise the corresponding adversarial
example, and check the standard axiom set on its headline declarations.
Build the needed library and tests and run exposure, generated-import
and import-isolation checks. The scope records model and validation
obligations separately. A checked arithmetic bound on a candidate
formula becomes a cryptographic bound when the theorem supplying
that formula is proved.
[Contribution guide](../../CONTRIBUTING.md) ·
[Proof workflows](../agents/proof-workflows.md)

## Checked design probes

The [Lean probes](slh-dsa-qrom-proof-probes.lean.txt) check the two scalar
inequalities for the continuation proof, the Bernoulli factorial moment
and its exact Stirling sum, and the raw byte-prefix implication with
its $2^{-71}$ bound for a uniform seed. The production load comparison connects the Bernoulli count to the backward
mean for the SHAKE parser. Its initial, successor and ideal overflow bounds
are exercised through their public Lean declarations.

The probes also check the original threshold-based fallback. If the
coverage and structural estimates hold, the following conservative
values suffice at the benchmark.

| Term | Conservative value used in the checked arithmetic |
|---|---:|
| Coverage for $\tau=2^{-117}$ and $\Gamma\le2^{-133}$ | $225/2^{20}$ |
| Each structural term in the original heuristic, for $v+b\le 4{,}188$ | $2^{-29}$ |
| Seed separation | $2^{-71}$ |
| Alias probability | $2^{-63}$ |
| Randomizer comparison, in root units | $2^{-15}$ |

The original planning formula gave a fallback below $2^{-12}$ and a
value below $2^{-26}$ with the load-guard target $2^{-32}$. These probes
record the original arithmetic assumptions. The current benchmark uses
the [joint stock comparison](#joint-direct-query-comparison) and the proved
structural bound. The fresh covered-digest mass remains to be bounded.

Run the probes from the repository root.

```sh
(
  set -eu
  probe="$(mktemp --suffix=.lean)"
  trap 'rm -f "$probe"' EXIT
  cp docs/design/slh-dsa-qrom-proof-probes.lean.txt "$probe"
  lake env lean "$probe"
)
```

## Review disposition

The two acceptance tests from the proof-plan review have checked
instantiations. The hidden-value comparison follows a single reference
run through releases. The FORS proof bounds the actual deferred signing
run up to the wire terminal read. The 26 November review is archived in
`~/SPHINCS/reports/review-qrom-fors-2026-11-26.md`.

| Finding | Disposition |
|---|---|
| Charging occupied mass per candidate would multiply the loss by the candidate count. | A single union score covers all eligible occupied digests. |
| The fixed threshold loses a square root of $\Gamma$. | The cutoff calculation is a diagnostic. The load-guard proof pays the actual mean using the auxiliary budget. |
| The crossing mass needs its own probability bound. | Fresh signing contracts the overflow budget, including at actual crossing answers. The first-crossing mass is at most $2/2^{60}+5q_H/2^{128}$. |
| Charging every fresh frame by the full direct-query cap gives a $p q_H$ term. | Retiring a frame pays the signing charge. The direct reserve totals $5q_H/2^{128}$. |
| Signing costs must compose over adaptive branches with lost trace. | The stopped-run induction sums the actual posts over nonce and reply, preserves repeat and invalid histories, and charges the terminal read. |
| Security must hold uniformly in the direct-query window. | The stock theorem quantifies over every finite window and its bound has no window parameter. |
| The original game branch exceeded the exposure ceiling. | The game modules use selective exposure and pass the repository check. |
| A guess at an unreleased secret could be tested against its public image. | The joint oracle comparison charges hidden guesses and memo-key guesses against one reference state per query. |
