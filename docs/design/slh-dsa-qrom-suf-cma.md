# Deterministic SHAKE-128s strong unforgeability in the QROM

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
- **Budgets.** Check that `Program.Within` imposes separate syntactic caps on every branch.
  Both coherent and classical direct hash calls count against the hash cap. A signing
  request counts against the signing cap. The experiment records honest hash work separately.

[Winning event](../../HashSig/SLHDSA/SHAKE128s/Statement/Game/Data.lean) ·
[Budget theorem](../../HashSig/SLHDSA/SHAKE128s/Quantum/Budget.lean) ·
[Basis-read regression](../../HashSigTest/SLHDSA/QuantumBasisRead.lean)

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
group is supplied locally. The wire-runtime slice uses the corresponding
permutation equality to embed the gate in a shared-table `QuantumComp`
program and preserve the syntactic query charges.
[Coherent gate equality](../../HashSig/SLHDSA/SHAKE128s/Quantum/XorGate.lean) ·
[Call embedding](../../VCVio/Quantum/Oracle/Emulated.lean)

## Reading the headline proof

The end-to-end proof is machine-checked at `d378ad741`. This cut contains the game,
the classical embedding and the finite-table laws. The subsequent slices carry the
remaining proof layers.

| Step | What Lean proves in the full proof |
|---|---|
| Wire runtime | The compiled shared-table `QuantumComp` program preserves the joint outcome and carries the syntactic query bounds. |
| Canonical game and randomizers | Exact canonical sampling preserves the stock experiment. A joint hybrid charges guesses of unopened values and the randomizer key, and accounts for aliases when moving to an independent memo indexed by the framed request. |
| Forgery classification and structural bound | A fresh accepted forgery in the comparison run without an unopened verifier hit yields a structural target hit or a fresh digest whose selected FORS leaves were all disclosed. The addressed search bound charges the structural event. |
| Adaptive FORS coverage | Exact transport to a compressed oracle preserves the coverage event. A bound over the entire run accounts for coherent queries, first and repeated signing reads, the terminal read and the chance of crossing the load guard. |

## Concrete bound

In the full proof at `d378ad741`, `SLHDSA.SHAKE128s.slhDsa_qrom_sufCma_27` bounds the
stock strong-forgery advantage strictly below 2⁻²⁷ for every finite direct-query window
when the adversary makes at most 2⁴⁸ direct hash calls and 2⁶⁴ classical signing requests.
The final slice exports that theorem and the bounds for other budgets. The classical
strong-unforgeability theorem uses its own game and work budget.
[Classical theorem](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/StrongUnforgeability.lean)
