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

## Initial measurements at `43f2afbfd`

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
times by 32–34%. The subsequent measurements below include a different schedule and
reuse of the first compression block for a fixed public seed.

To repeat on Linux, choose an available core and change the set name as needed.

```sh
lake build slhdsa_bench
taskset -c 0 .lake/build/bin/slhdsa_bench --compare SLH-DSA-SHAKE-128f
taskset -c 0 openssl speed -seconds 2 -elapsed SLH-DSA-SHAKE-128f
```

## What transfers from leanSPHINCS and leanXMSS

[leanSPHINCS](https://github.com/alexanderlhicks/lean-sphincs-faster) and
[leanXMSS](https://github.com/alexanderlhicks/lean-xmss-faster) both pin
[HashSigTools](https://github.com/alexanderlhicks/lean-hashsig-tools) at `7e24581f`. Their concrete entry points and compiled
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

## Four-way public keys and whole-scheme timings

The optional [HashSigWide library](../../HashSigWide.lean) interleaves four independent
Keccak states, keeps a group together for the PRF and all 15 steps, then handles the
last three chains separately. It batches only full WOTS+ public keys. Signing and
verification of variable-length chains remain scalar. The proof follows the permutation,
the chain recurrence and the list of endpoints up to `wideAlgorithms_eq`.

Each cell below gives **serial / four-way** signing time in ms in a single invocation of
`slhdsa_bench --wide`. Both paths use the same inputs. The compiler settings apply to
`HashSigWide` only. The first two columns cover the fast sets. The last covers all six
SHAKE sets. These are CPU-specific measurements, with one sample for some slow operations.

| SHAKE set | Default LLVM | SLP tuning | Native CPU, SLP and 256-bit preference |
| --- | ---: | ---: | ---: |
| 128f | 51.415 / 64.466 | 37.886 / 33.688 | 37.044 / 28.950 |
| 192f | 64.080 / 74.824 | 61.673 / 54.851 | 59.839 / 45.376 |
| 256f | 127.660 / 161.067 | 126.877 / 116.801 | 129.552 / 94.415 |
| 128s | — | — | 780.608 / 532.368 |
| 192s | — | — | 1337.087 / 999.016 |
| 256s | — | — | 1198.757 / 906.747 |

The portable four-way implementation lost time on all three fast signing tests.
Tuning LLVM's superword-level parallelism (SLP) vectorizer reduced time by 8–11%
relative to the serial path in those runs. Native tuning reduced signing time by
22–32% across the six sets and key generation by 32–35%. This is why the library
is opt-in and has no global compiler substitution. Other LLVM versions, CPUs and
loads can change the result.

## SHA-2 and explicit workers

The [SHA-2 compressor](../../VCVio/Algorithms/Sha2.lean) keeps a window of sixteen
schedule words for SHA-256 and SHA-512. Its compiler equalities hold for any chaining
state, message and offset. The [seed bundle](../../HashSig/SLHDSA/Concrete/Sha2Seed.lean)
uses the public seed once per operation to prepare the initial SHA-256 state.
F, PRF and category-1 H then need a single compression. The proof accounts for the
original bit length and covers rejection of noncanonical addresses by PRF.
Longer inputs and the SHA-512 tree hashes keep their existing framing.

At SHA2-128f a single-core comparison of the three execution paths measured
155 ms for approved signing, 203 ms for direct byte vectors and 239 ms for the
interpreted oracle program. These three runs share the new compression functions.

[Parallel execution](../../HashSig/SLHDSA/Concrete/Parallel.lean) splits key generation
at depth three, launches one task per independent FORS tree and prepares one XMSS
path per layer before consuming the dependent WOTS+ messages. The task pool limits
concurrent execution. Only public seed state is cached. Each task can hold references
to key material for the duration of its calculation. No cache survives a call.

Each pair is **approved serial / optional mode**, in ms, measured back to back
with `LEAN_NUM_THREADS=6`. The SHA2 rows use `--parallel`. The SHAKE rows use
`--wide-parallel` with native tuning. Thread placement and frequency were left
to the OS. Compare values within a pair. In particular, the serial baselines
vary between runs. The benchmark checks exact key and signature bytes outside
the timer. Verification uses the serial algorithm in every mode.

| Set | Key generation | Signing |
| --- | ---: | ---: |
| SHA2-128f | 7.306 / 2.741 | 166.784 / 68.708 |
| SHA2-192f | 10.501 / 3.939 | 320.423 / 119.037 |
| SHA2-256f | 30.011 / 10.388 | 678.833 / 217.651 |
| SHA2-128s | 481.288 / 167.262 | 3752.729 / 1349.544 |
| SHA2-192s | 697.639 / 236.473 | 7457.598 / 2447.801 |
| SHA2-256s | 510.382 / 153.975 | 7126.346 / 1978.226 |
| SHAKE-128f | 1.724 / 0.336 | 37.764 / 12.217 |
| SHAKE-192f | 2.329 / 0.710 | 61.921 / 33.162 |
| SHAKE-256f | 8.207 / 1.665 | 158.370 / 48.894 |
| SHAKE-128s | 122.809 / 26.625 | 887.377 / 255.556 |
| SHAKE-192s | 186.285 / 49.940 | 1634.319 / 709.100 |
| SHAKE-256s | 156.047 / 31.991 | 1758.814 / 660.104 |

See [execution modes](../agents/slh-dsa.md#choosing-an-execution-mode) for build options.
For the single-core comparison, pin the executable after building each variant.

```sh
lake -R -KslhWide=slp build slhdsa_bench
taskset -c 0 .lake/build/bin/slhdsa_bench --wide
lake -R -KslhWide=native build slhdsa_bench
taskset -c 0 .lake/build/bin/slhdsa_bench --wide SLH-DSA-SHAKE-128s
lake -R build slhdsa_bench
```

## Remaining trade-offs

* **SHA-2** still trails hardware-backed implementations. The next portable targets
  are direct construction of the final schedule words from address and node bytes,
  and SHA-512 prefix reuse for category-3/5 H. The current proof only specializes
  messages with at most 55 bytes after the first SHA-256 block.
* **Verification** mainly needs partial chains of differing lengths. Grouping by
  remaining length and restoring the initial order would need a separate benchmark
  and proof. The timings for full chains do not establish a gain here.
* **SHAKE** multi-node compression and FORS leaf batches can use the same lane
  layout. Eight-way Keccak did not consistently beat four-way in isolation.
  Larger batches would need to justify additional state and remainder handling.
* **Repeated signing** could reuse public tree nodes across calls. That requires
  a caller-controlled memory budget and a cache tied to the correct key, layer and
  tree. No persistent state is required by these algorithms.
* **Hardware backends** would require a separate trust boundary. The portable and
  optional Lean implementations are linkable without native submodules. No timing
  measurements here certify constant-time behavior or establish a global optimum.
