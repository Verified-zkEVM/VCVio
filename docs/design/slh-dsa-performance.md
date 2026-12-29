# Compiled SLH-DSA performance

## Decision

Use the portable implementation in [PR #1645](https://github.com/Verified-zkEVM/VCVio/pull/1645)
as the baseline for [issue #1402](https://github.com/Verified-zkEVM/VCVio/issues/1402).
Keep the oracle programs as specifications. Direct execution in `Id` and the SHAKE
representation using Keccak lanes each provide a substantial gain. The equality theorems
compose through `Primitives.Hom`, so a change in representation only needs proofs about
the primitives.

Use `@[csimp]` for unconditional equalities between named functions. A generic caller
taking an arbitrary primitive bundle cannot assume FIPS addresses, widths or SHAKE.
The [approved external entry points](../agents/slh-dsa.md#running-the-approved-algorithms)
select the implementation through `approvedAlgorithms` after checking the message framing.
The compiled-call tests in [External.lean](../../HashSigTest/SLHDSA/External.lean)
catch a missing substitution even when every test vector still passes. A compiled call
graph shows possible calls. Timings and known-answer tests exercise particular branches.

Keep choices that affect resource use, such as retaining a tree or spawning worker tasks,
explicit. The proof of equal outputs alone gives callers no control over memory or parallelism.

## Measurements

One Intel Core Ultra 7 165U performance core, Linux x86-64, Lean 4.37.0 with default Lake
flags, OpenSSL 3.5.9. The table shows milliseconds per operation, with Lean time divided
by OpenSSL time in parentheses. The comparison uses the internal algorithms. OpenSSL
uses its own inputs and a different harness. Each Lean measurement spans at least one
second, so a slow signing time may represent one invocation. Small differences near
parity should be treated as noise.

| Set | Key generation | Signing | Verification |
| --- | ---: | ---: | ---: |
| SHAKE-128f | 1.587 (1.05×) | 37.496 (1.06×) | 2.373 (1.05×) |
| SHAKE-192f | 2.297 (1.01×) | 59.067 (1.05×) | 3.467 (1.06×) |
| SHAKE-256f | 6.015 (1.00×) | 131.650 (1.12×) | 3.673 (1.15×) |
| SHAKE-128s | 101.155 (0.95×) | 755.951 (0.95×) | 0.789 (1.14×) |
| SHAKE-192s | 144.311 (1.04×) | 1333.159 (1.05×) | 1.160 (1.09×) |
| SHAKE-256s | 93.071 (1.02×) | 1149.159 (1.04×) | 1.757 (1.13×) |
| SHA2-128f | 12.578 (24.14×) | 295.963 (24.44×) | 18.184 (23.55×) |
| SHA2-192f | 18.413 (22.24×) | 537.799 (23.16×) | 27.505 (22.22×) |
| SHA2-256f | 49.218 (19.49×) | 1094.737 (24.15×) | 28.919 (23.82×) |
| SHA2-128s | 809.446 (24.16×) | 6061.754 (23.77×) | 5.606 (22.51×) |
| SHA2-192s | 1134.433 (22.58×) | 12059.623 (22.54×) | 10.652 (22.66×) |
| SHA2-256s | 730.855 (22.18×) | 11057.456 (22.20×) | 14.604 (22.16×) |

The comparison on SHAKE-128f used the same three seeds and 32-byte message for the first
sample of each implementation. The executable checks exact agreement of the first key
pair and signature outside the timer. The SHAKE256 microbenchmark, with 64 input bytes
and 32 output bytes, took 445 ns per invocation including the feedback step.

| SHAKE-128f execution | Key generation (ms) | Signing (ms) | Verification (ms) |
| --- | ---: | ---: | ---: |
| Oracle program interpreted by `simulateQ` | 4.266 | 118.407 | 5.817 |
| Direct byte vectors | 3.155 | 72.605 | 4.393 |
| Approved lanes | 1.587 | 37.496 | 2.373 |

The same timing harness on the PR head `eb661a8b5` measured SHA2-128f, 192f and 256f
signing at 445.214, 788.565 and 1607.006 ms. Grouping the SHA-256 rounds, extracting
digest bytes directly and writing compressed addresses from words together cut those
times by 32–34%. The remaining SHA-2 gap warrants profiling the message schedule and
reuse of the first compression block for a fixed public seed.

To repeat on Linux, choose an available core and change the set name as needed.

```sh
lake build slhdsa_bench
taskset -c 0 .lake/build/bin/slhdsa_bench --compare SLH-DSA-SHAKE-128f
taskset -c 0 openssl speed -seconds 2 -elapsed SLH-DSA-SHAKE-128f
```

## What transfers from leanSPHINCS and leanXMSS

Both consumers pin HashSigTools at `7e24581f`. Their concrete entry points and compiled
IR checks transfer directly as a design pattern. Their 20-byte chains, compressed
headers and search procedures depend on their schemes. The FIPS SHAKE sets here use
16-, 24- or 32-byte nodes, full 32-byte addresses and SHAKE domain separation.

A separate exploratory comparison used the permutation bodies from HashSigTools
`4e227ee1` and the PR on the same core and toolchain. Each sample ran 20,000 dependent
permutations of a scalar or interleaved state. The figures are approximate medians of
12 samples, in ns per state, excluding transposition, framing and tree construction.

| Build | Complemented scalar | Packed scalar | Four states | Eight states |
| --- | ---: | ---: | ---: | ---: |
| Portable, ordinary LLVM flags | 319 | 353 | 365 | 385 |
| Portable, HashSigTools SLP tuning on wide kernels | 311 | 347 | 210 | 220 |
| Native CPU, SLP tuning and 256-bit vector preference | 306 | 315 | 149 | 147 |

The wide kernels benefit from explicit LLVM vectorization settings. The next useful
experiment is a four-way WOTS public-key generation path that keeps states interleaved
across steps. Compare complete key generation and signing, including packing, incomplete
batches and compression, before enabling it. The table does not establish an end-to-end
SIMD speedup or a portable optimum.
