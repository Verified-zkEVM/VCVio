# History-dependent quantum hybrids from leanSPHINCS

Use these comparisons to bound the probability of an event when an adaptive
program changes oracles. The program may retain quantum memory between calls.
The [leanSPHINCS proof at c709342](https://github.com/ethereum/lean-sphincs/tree/c709342add4d58aa7002cfca98804289f7574f72/formal/Proof/Quantum)
uses two independent ideal hash functions. Its numerical bounds depend on
that choice and on the signature parameters.

## Framework interfaces

| Component | Module under `VCVio/` | Contract |
|---|---|---|
| Completion of a substate or instrument | `Quantum/Foundations/Completion` | Preserve each original outcome and expose missing mass as a separate outcome. |
| Two-sided history hybrid | `Quantum/Comp/HistoryHybrid` | Bound the two directions of every leaf's root-mass difference from one family of errors, including after a common terminal contraction. |
| Normalized binary event | `Quantum/Comp/HistoryChord` | For lossless runs from a density matrix, group leaves by a common event. If the reference rejects, the event probability is at most `1 - (1 - min 1 (c / 2))²` for squared chord budget `c ≥ 0`. |

The theorem `rpow_inv_two_trace_historyRun_le` bounds the increase in root mass under
a common terminal contraction. One application is
[the full-overlay comparison](https://github.com/Verified-zkEVM/VCVio/blob/b07c3a0d63880a48baf6227fed3ac353b5877feb/HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Comparison/Hybrid.lean#L231-L257).

## How the bounds compose

Let a branch use at most D selected rounds and at most Q points. A selected port
with width k must have squared disagreement at most k times a fixed rate r
times its incoming trace. If an isometry embeds the incoming states into a larger
space, it suffices to prove the estimate on its image. The total charge for arrivals is at most Q times
the source trace. Cauchy–Schwarz over the selected ranks gives squared budget
at most D r Q for a source of trace at most one. With width cap P, Q can
be replaced by min(Q, PD) when every charged point belongs to a selected round.

Suppose the reference event has zero mass and both runtimes agree on unselected calls.
Let c bound the squared sum of the square roots of the Kraus weights of U − W
at selected ranks of the reference run. For a normalized input, a lossless program
and two lossless runtimes, `Quantum.QuantumRuntime.historyEventMass_le_of_reject`
improves the bound c to c − c²/4 when 0 < c ≤ 2.
A separate argument must relate that cost to the work and round limits
for the chosen runtime.

## Surviving trace

The observed losing mass in a projected run can be smaller than one minus its
winning mass. Use `blockChord_subprob_le` for the observed masses. If the reference
rejects and loses at most ℓ, `historyEventMass_le_of_reject_of_loss` gives

`p ≤ min(c, ℓ + F(max(0,c-ℓ)))`, where `F(t) = 1 - (1 - min(1,t/2))²`.

Here the initial trace is at most one and the reference must retain mass at least
`1-ℓ`. For `ℓ ≤ c ≤ ℓ+2` the second term is `c - (c-ℓ)²/4`.
This comparison needs no change to the Kraus operators. Completing an instrument
is still useful when the caller needs an explicit rejecting outcome. In that case
also check the resource cost and disagreement of the new branches.

## Application to SLH-DSA

The [projected SLH-DSA reference](https://github.com/Verified-zkEVM/VCVio/blob/b07c3a0d63880a48baf6227fed3ac353b5877feb/HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Comparison/ProjectedReference.lean#L159-L190)
uses a direct operator `U G` with `Uᴴ U = 1` and `G` an orthogonal projector.
The missing mass at this step is the weight of `1-G` on the incoming state.
Sum these losses on the projected reference prefixes. Account separately for
any mass lost by local operations or signing. A numerical gain requires a
survival estimate and a compatible rejecting event on the same comparison.
In particular, a terminal measurement expressed as a contraction needs a
justified conversion to a classical bit or a separate two-outcome bound.

## Further transfers

* **Adaptive disclosure.** The retirement comparison uses the live part of each
  released slice. Repeated releases can have zero local charge while still
  counting toward the selected-port cutoff. Verify the bank invariant on the
  actual arrival states. The classical scan result in [#1532](https://github.com/Verified-zkEVM/VCVio/pull/1532)
  needs a separate argument for freshness after coherent access.
* **Coherent batches.** Check the hidden-register distribution and the
  per-lane exception and overlap estimates against the scheme. The proof
  allows repeated addresses and shared hidden values. A sum over lanes may
  overcount the distinct addresses.
* **Multiple blocks.** Use the rational doubling and Jensen results only
  after proving a uniform squared chord bound for every adjacent comparison.
  A single whole-path bound does not imply this hypothesis.
* **Several users.** Compare a direct, public-seed-indexed joint simulation
  against the target-key reduction under matched signing policies. With
  distinct tags, a lane may address at most one user's targets. Prove the
  corresponding bound on superpositions by summing orthogonal address
  weights. Charge seed collisions and untagged calls separately. The
  target-key reduction alone supplies no lower bound on the user factor.
* **Shared permutation.** Separate reversible forward and inverse access from
  the joint sponge comparison. The latter requires a commutator bound and
  two duplex restoration estimates. See the formulation in
  [#1509](https://github.com/Verified-zkEVM/VCVio/pull/1509) at `cc9eba74d`.

Keep byte encodings, verifier replay, FORS disclosure laws and numerical cutoffs
in the scheme layer. Use [#1527](https://github.com/Verified-zkEVM/VCVio/pull/1527)
for generic uniform-table facts when its hypotheses match.
