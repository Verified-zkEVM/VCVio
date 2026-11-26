# Deterministic SHAKE-128s strong unforgeability in the QROM

The target is the pure-mode FIPS 205 game with a classical signing interface and a classical
forgery. The adversary retains quantum memory across signing requests. All four callers
(key generation, adversary, signer and verifier) use one raw SHAKE table with 30-byte answers.
The window bounds the length of direct adversary queries. Honest calls can reach outside it,
including calls on framed messages supplied by the adversary. A forgery can use a previously
signed message if its valid signature differs from every signature returned for that message.
[Game and classical embedding](../../HashSig/SLHDSA/SHAKE128s/Quantum/Game.lean)

## Finite analysis domain

`analysisDomain` collects the coherent window and the raw addresses of all
counted classical phases, including key generation and verification. It
includes the continuations for every supported classical response and every
local instrument outcome. The construction depends on the adversary and
scheme before any oracle values are sampled.

`experimentRestricted_eq_experiment` permits any finite superset of
that domain. The restricted evaluator preserves every weighted
observation of the recorded outcome and all five source counts. It
carries the original quantum substate and the shared cache through
signing. The regression uses a zero-byte direct window, two requests
whose signer reads a two-byte address, a coherent call between them,
and a local instrument with a trace-losing branch.
[Finite-domain evaluator](../../HashSig/SLHDSA/SHAKE128s/Quantum/FiniteDomain.lean) ·
[Finite-domain regression](../../HashSigTest/SLHDSA/QuantumFiniteDomain.lean)

`experiment_eq_lintegral_fixed_table` then replaces the lazy cache by a
single uniform table on the analysis domain. The proof expands each
local instrument into an auxiliary uniform choice and weights its
unnormalized post-state by the inverse choice probability. Taking the
weighted expectation recovers the original sum over instrument outcomes,
including an empty outcome type. The coherent gates still act on the
full workspace matrix. The weighted evaluator reads all window cells as
bookkeeping for a gate, while the recorded direct-query count increases
by one. The fixed-table law preserves every observation of that record.
[Weighted trace and fixed-table law](../../HashSig/SLHDSA/SHAKE128s/Quantum/WeightedRun.lean)

`queryPerm_relabel_eq_oracleQuery` identifies the game's window gate with
the additive oracle instrument on the same response register. The XOR
group is supplied locally. The address embedding sends each window address to its
original bytes in the analysis domain and leaves the full response register available.
Every port call in the smaller program translates to one port call on the larger domain.
A compiled classical phase uses the same port for basis reads and local instruments for
coins. On every classical outcome its branch map is the fixed-table probability times the
identity on the held workspace.
[Domain embedding](../../VCVio/Quantum/Oracle/DomainEmbedding.lean) ·
[Classical phase](../../VCVio/Quantum/Oracle/ClassicalPhase.lean)

`Runtime.compile` runs key generation, classical blocks, coherent queries, local instruments
and verification on this port. `Runtime.simulate_address` proves that routing a supported raw
computation produces exactly its domain-restricted lookup computation. This covers honest
reads beyond the adversary's window. `Runtime.run_compile` compares the compiler to a
local interpretation for each fixed table at the level of complete result instruments.
`Runtime.observe_compile` gives the same expectation as `weightedExperimentAt` on each
table. `Runtime.experiment_eq_runtime` averages over one uniform table and proves equality
with the original wire experiment for every nonnegative result statistic, including trace loss.
[Runtime](../../HashSig/SLHDSA/SHAKE128s/Quantum/Runtime.lean) ·
[Wire observation](../../HashSig/SLHDSA/SHAKE128s/Quantum/RuntimeObserver.lean)

With direct and signing caps $q$ and $s$, key generation cost $k$, per-signature raw cost $c$,
and verification cost $v$, the syntactic bound on the physical port is $k+q+sc+v$.
A component reduction charged only for direct adversary calls must justify that accounting
in its own oracle interface. The source counts remain available in the result.
[Physical budget](../../HashSig/SLHDSA/SHAKE128s/Quantum/RuntimeBudget.lean)

## Reading the headline proof

The classical benchmark ends with a game equality, a budget transfer and an evaluated bound.
For the quantum theorem each inequality below needs a named lemma. The table distinguishes
the obligations from the results available on the game branch.
[Classical theorem](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/StrongUnforgeability.lean)

| Step | What the lemma must establish | Evidence and outstanding work |
|---|---|---|
| Runtime equality | Preserve the joint law of the forgery, ordered signing log, verification decision and source counts for every bounded program. | The classical embedding, finite-domain restriction, and exact fixed-table law preserve these observations. The compiler preserves the full fixed-table instrument and transfers the two source caps to a physical port budget given honest phase caps. |
| Deterministic randomizers | Bound the advantage change when replacing raw `PRF_msg` by a randomizer memoized by framed message. | The reference run needs independence from `SK.prf`. Count coherent weight on the secret address family and honest raw aliases, including `H_msg` calls whose randomizer equals the secret. Repeated requests reuse the stored value. |
| Fixed-table forgery split | Classify a fresh message–randomizer pair into coverage or a component witness. Classify a different valid signature on a signed pair into a component witness. | The prototype proves the same-randomizer witness relative to the deterministic honest signer. Its use after the randomizer hop requires a witness relative to the signer in that game, or a split before the hop that transfers only the relevant event. |
| Probability bounds | Bound adaptive coverage and each witness event for reductions constructed from the original adversary. | For each reduction, state the challenge interface, the event implication, and the extra queries to reconstruct honest data. The terminal forgery is available classically. The direct quantum queries supply no classical query log. |
| Parameter evaluation | Substitute separate caps for direct queries and signing requests into the proved terms. | The first acceptance test is a whole-run coverage bound at 2⁴⁸ direct hash queries and 2⁶⁴ signing requests. The classical 127-bit work calculation applies to its own game. |

[Budget theorem](../../HashSig/SLHDSA/SHAKE128s/Quantum/Budget.lean) ·
[Basis-read regression](../../HashSigTest/SLHDSA/QuantumBasisRead.lean)

## Concrete comparison

At these caps the generic SHRINCS F.3 comparison gives a digest-search term of about
$2^{-33.75}$ and a reprogramming term of about 16. The latter counts the previous classical
digest reads through the prefix sum. Deleting the pairwise part would leave about 2⁻¹¹
for reprogramming. A proof using disjoint digest-address families for distinct framed messages
would have to justify that deletion in the presence of coherent queries and other honest raw
accesses. The comparison gives no concrete SUF-CMA exponent for the target game.
[SHRINCS analysis, Theorem F.3](https://github.com/SHRINCS/Security-Analysis/blob/f3bc554db17b4158a977fe867428ce4534ef42a4/SHRINCS-Security-Analysis.pdf)

## Outstanding review feedback

The local proof plan at `1e6895a72` asks for one deterministic classifier on the signing log
and verifier trace. The three events are fresh FORS coverage, an addressed structural
collision, and a correct claim of an unavailable secret. For a previously logged
message–randomizer pair, a different valid signature must yield a component witness.
For each probability lemma the review asks for its challenge interface, a reduction from the
original adversary, its additional queries, and a test of the claimed independence.

The scaffold at `7c6453a38` checks the two-coordinate release example and the addressed
truncation incidence bound. The hidden-value hybrid still needs a single reference execution
whose full substate before each first release is independent of the unreleased value,
including branches that have released other values. The FORS continuation still needs
the concrete whole-run ledger invariant with honest digest reads. Memoization must account
for repeat messages and honest aliases in the one raw table. The full verifier classifier
and the game-level comparisons remain open.

At $2^{64}$ signing requests and $2^{48}$ direct calls, the scaffold's arithmetic gives a
conditional FORS target below $2^{-32}$ and a conditional composition below $2^{-26}$.
These are acceptance tests for the component proofs. The two-coordinate example and the
runtime transport discharge narrower obligations.
