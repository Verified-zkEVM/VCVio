# Parallel structural search for SHAKE-128s

[Parallel.targetMass_le](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/TargetSearch.lean)
bounds the joint mass of prefix separation and a structural verifier target hit in the
canonical independent-memo experiment. Prefix collisions contribute zero to this event.
A complete unforgeability proof must charge those collisions separately.

For a finite table domain containing the canonical domain, let B be either

- √(dQ), given at most d direct batches and Q total lanes on each branch, or
- ∑ᵢ √kᵢ, given at most d batches and a cap kᵢ on the width at each rank i < d.

The bound is

    (√(verifierCap / 2¹²⁸) + 2B / 2⁶⁴)².

With uniform width P, Q ≤ Pd gives a direct contribution at most 4Pd² / 2¹²⁸
before the verifier and cross terms. A public-key-dependent program may stop early,
use trace-decreasing instruments and interleave signing requests. The same cap must
hold for every public key. Signing updates the ledger but consumes no direct rank or lane.
This step needs no numerical signing cap.

## Proof structure

1. [MeanHistoryWork](../../VCVio/Quantum/Comp/MeanHistoryWork.lean) averages squared
   disagreement over a hidden challenge at each rank on one challenge-independent
   reference history. This order permits a local incidence bound for each address.
   Summing the root costs uses either the schedule or Cauchy–Schwarz and the total
   point budget.
2. [TableHybrid](../../HashSig/SLHDSA/SHAKE128s/Quantum/Parallel/TableHybrid.lean)
   uses the parallel additive oracle on an arbitrary finite address type. Slots may
   coincide. The union bound over slots charges width even for entangled input.
   The patch must preserve signing replies. This is a condition on the comparison,
   discharged by the structural argument.
3. [Structural.TargetSearch](../../HashSig/SLHDSA/SHAKE128s/Quantum/Structural/TargetSearch.lean)
   supplies the same patch distribution, incidence estimate and stock verifier reads
   for the serial and parallel proofs. The final averaging step includes the seed,
   labels, randomizer tape and closed base table.

## Reproduction and scope

Run `lake --wfail build HashSigTest.ModuleAPI.ParallelTargetSearch`.
The [examples](../../HashSigTest/ModuleAPI/ParallelTargetSearch.lean) use 63 as a conservative upper bound for √3824
and use integer upper bounds on √(dQ).

| Work Q | Rounds d | Structural mass below |
|---:|---:|---:|
| 2⁷² | 2²⁴ | 2⁻²⁹ |
| 2⁸⁰ | 2⁴⁰ | 0.015626 |

These bounds concern one event in an intermediate experiment. The
[serial security results](slh-dsa-serial-survival.md) still use the serial public game.
The [parallel wire security proof](slh-dsa-parallel-fors.md) uses the
first deviation at an available parent. It bounds the corresponding
structural event on the same projected history as fresh FORS coverage.
The standalone structural mass above is useful for comparing the two estimates.
