# The SHAKE-128s quantum signature game

The game models deterministic, pure-mode SLH-DSA-SHAKE-128s with uniform key seeds.
The adversary makes classical signing requests and submits a classical forgery. It retains
quantum memory across signing requests. Key generation, the adversary, the signer and the
verifier all use one raw random oracle with 30-byte answers. Direct adversary queries fit a
finite byte window. Honest calls may reach outside it, including calls on framed messages
supplied by the adversary.
[Game and classical embedding](../../HashSig/SLHDSA/SHAKE128s/Quantum/Game.lean)

## QROM review checklist

- **Winning event.** Check that `QuantumGame.advantage` runs the stock FIPS 205 scheme and
  observes `Game.Wins`. Strong freshness compares the full request, including its context,
  and the exact signature bytes. A different valid signature on a previously signed request
  can win.
- **Signing interface.** Check that signing takes a classical request and returns the
  classical reply while preserving the quantum workspace. Each request carries its own
  context. Rejected requests, including contexts longer than 255 bytes, still consume
  signing budget and are recorded.
- **Shared oracle.** Check that both classical and coherent reads see the same raw table
  used by all honest phases. A coherent query XORs all 30 answer bytes into the response
  register, preserving superposition and spectator memory. The finite window applies to
  direct reads.
- **Initial state and trace.** Check that the initial substate is independent of the sampled
  oracle, that the program may depend on the public key, and that lost trace counts as
  failure.
- **Budgets.** `Program.Within` imposes query caps on the program for each public key. It checks
  every continuation, including branches for replies the signer never returns. Classical
  blocks also require `Fits` on every possible direct hash input. Classical and coherent direct
  hash calls share one cap, and every signing request uses the separate signing cap. The adversary
  can apply arbitrary local operations to its finite workspace. The experiment records honest
  hash work separately.

[Winning event](../../HashSig/SLHDSA/SHAKE128s/Statement/Game/Data.lean) ·
[Budget theorem](../../HashSig/SLHDSA/SHAKE128s/Quantum/Budget.lean) ·
[Basis-read regression](../../HashSigTest/SLHDSA/QuantumBasisRead.lean) ·
[Strong-freshness regressions](../../HashSigTest/SLHDSA/QuantumGameWins.lean)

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
group is supplied locally.

## Adversary programs

`Program` separates local quantum instruments from classical code that can keep
byte strings of unrestricted length. A classical block draws coins and can issue
adaptive signing requests. The shared oracle serves the honest calls inside a
signing request even when they use inputs beyond the adversary's direct query
window. The program syntax gives the evaluator those signing boundaries and
identifies the direct calls for the separate budgets. The finite-table theorem
relates this evaluator to fixed-table executions.
