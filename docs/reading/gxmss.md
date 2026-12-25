# Generalized XMSS

`HashSig/GXMSS` formalizes the generalized XMSS construction and conditional
security bounds of Drake, Khovratovich, Kudinov and Wagner,
[*Hash-Based Multi-Signatures for Post-Quantum Ethereum*](https://eprint.iacr.org/2025/055).
The security development uses the interval scheme first. Complete-tree bounds
specialize it to the full range. Remark 7 of the paper proposes deriving the secret
key with a PRF. The Lean variant also derives the retry randomizers from the same key
as the chain starts and, as the paper and leanSig do, samples the public seed
independently of that key. The interval variant also derives a digest for each maximal
inactive subtree.

## Construction and correctness

The generic scheme accepts an arbitrary globally incomparable encoding from
[`VCVio.CryptoFoundations.IncomparableEncoding`](../../VCVio/CryptoFoundations/IncomparableEncoding.lean).
Incomparability concerns distinct codewords. It does not assert message
injectivity or collision resistance. Winternitz and target-sum encodings have
separate instances in that namespace; neither is required by general GXMSS.

[`Scheme.lean`](../../HashSig/GXMSS/Scheme.lean) captures configuration before
parameterless key generation. Hash input embeddings may overlap, while chain
and tree tweaks are the two sides of one injective tweak map, so their images
are disjoint. Positive chain steps use the paper's `k + 1` convention. Merkle
collision witnesses place the honest ordered child pair in `first` and the
forged pair in `second`.

For `N = 2^h`, the interval `I = [a,b]` is inclusive, with `a ≤ b < N`.
[`Interval/Scheme.lean`](../../HashSig/GXMSS/Interval/Scheme.lean) retains a
complete sampled start array and independent uniform filler digests at maximal
inactive subtrees. Only active starts affect its honest public tree.
Verification remains defined at every epoch.

The shared synchronized interface distinguishes correctness observations:

| API | Observation |
| --- | --- |
| `SyncSignatureAlg.CompletePerKey` | Correctness at every generated key. |
| `SyncSignatureAlg.Complete` | Joint keygen-sign-verify correctness. |
| `SyncSignatureAlg.CompleteOnPerKey` | Per-key correctness at selected epochs. |
| `SyncSignatureAlg.CompleteOn` | Joint correctness at selected epochs. |

[`Completeness.lean`](../../HashSig/GXMSS/Completeness.lean) proves both complete
forms from the pointwise canonical encoding bound `CanonicalErrorAtMost δ`.
The correctness error is at most `δ^K` for retry budget `K`. For finite randomizer types,
`uniformErrorAtMost_uniformSample_iff` rewrites the uniform encoding-error law
as this canonical bound.
Keygen losslessness needs no additional public-seed premise.
[`Interval/Completeness.lean`](../../HashSig/GXMSS/Interval/Completeness.lean)
proves `completePerKey_isActive` and `complete_isActive`. Inactive signing has
zero success mass; the full range gives correctness at every epoch.

Returned signing failure, retry exhaustion, returned `false`, and unreturned
mass are distinct. A first signing request consumes its epoch even when it
fails. `SigningQueryBound qs A` bounds the number of signing requests for
every public key and every sequence of possible oracle answers. Repeated,
failed and inactive requests all count. Strong freshness excludes
the exact previously returned message/signature pair at the forged epoch.
A different valid signature for the same message can remain strongly fresh.

## Direct security endpoints

Import
[`Security/Interval/Unforgeability.lean`](../../HashSig/GXMSS/Security/Interval/Unforgeability.lean).
Its `strong_unforgeability_reduction_bound` uses `NoMaximumOutput`, explicit
`0 < v` and `0 < w`, the stated sampling/equality instances and the all-request
signing-query bound. Positivity does not follow from `NoMaximumOutput` alone.
The `_of_two_codewords` corollaries derive these encoding premises from two
distinct members of one globally incomparable code.

Write `D = 2^w`, `L = b-a+1` and `C = L*v*(D-1)`. The adjacent numerical
definition `strongUnforgeabilityBound` has ten terms:

```text
MerkleTCR + EncodingTCR + SameMessageRandomizerChainTCR + ChainCutTCR
+ C*ChainPRE + C*(D-1)*ChainUD
+ VectorUD + VectorPRE + PairUD + PairPRE.
```

The Merkle game has `N*v*(D-1) + 2*N-1` target slots. With positive chain
count, this fits the paper’s cap of `2*N*v*D`. Each chain TCR game has
capacity `N*v*D`, and the encoding game retains
`qs` records with retry budget `K`. Failed eligible encoding queries retain
their consumed slots. Chain PRE/UD use one selected challenge in the original
digest domain. Filler challenges retain endpoint-vector and ordered-pair
domains, with their respective frontier capacities. No `min(qs,L)` improvement
is asserted. The public seed uses the actual hash `seedGen`.

`strong_unforgeability_power_of_two_reduction_bound` relaxes the chain
coefficients to `L*v*D` and `L*v*D²`. It retains four separate filler terms.
[`Security/Interval/FullRange.lean`](../../HashSig/GXMSS/Security/Interval/FullRange.lean)
removes the empty-frontier terms at full range. The complete endpoint in
[`Security/Unforgeability.lean`](../../HashSig/GXMSS/Security/Unforgeability.lean)
names the six full-range interval reductions. Its sharp `reductionBound` and
relaxed `powerOfTwoReductionBound` have respective chain contributions
`N*v*(D-1)*PRE + N*v*(D-1)²*UD` and `N*v*D*(D*UD + PRE)`.
The combined chain-collision reduction registers the same targets once, checks the
same-payload candidate with the public hash, and falls back to the designated-cut
candidate when needed. The resulting bound has nine terms on an interval, five on
the complete tree and six for the complete PRF-derived signer. The combined advantage
lies between the maximum and the sum of the two separate advantages on the same
signing view. In the [empty-history test](../../HashSigTest/GXMSS/ChainCollision.lean),
both candidates return the same fallback. Its win has probability one half, while the
separate charges sum to one. Both bounds use the same chain PRE and UD coefficients
and target budget.

The two complete-tree `_paper_cap` theorems give the separate-collision bounds in the Merkle game with
`2*N*v*D` target slots. The reduction registers the same ordered targets at both capacities,
so its Boolean collision experiment is equal in the two games. The generic reduction from
encoding collisions to message-hash collisions is in
[`TargetCollisionReduction.lean`](../../VCVio/CryptoFoundations/IncomparableEncoding/TargetCollisionReduction.lean).

## Shared-response PRF derivation

[`PRFDerived/Query.lean`](../../HashSig/GXMSS/PRFDerived/Query.lean) owns the
complete chain-start and retry query families. The interval adds a filler family.
The public seed is not a query: key generation and the reductions draw it from the
hash's `seedGen`. The generic simulation in
[`PRF/QuerySimulation.lean`](../../VCVio/CryptoFoundations/PRF/QuerySimulation.lean)
stores each complete response before projection. Repeated coordinates reuse
that response. Projections of the same response need not be independent.
The scheme samples its actual `prf.keygen`.

[`Security/Interval/PRFDerivedUnforgeability.lean`](../../HashSig/GXMSS/Security/Interval/PRFDerivedUnforgeability.lean)
adds one native PRF advantage to the interval bound. Its used-frontier theorem requires
uniform chain starts and uniform retry randomizers.
It requires uniform filler digests when the interval has a frontier node.
The three-law corollary applies a global filler law to any interval. The function-query cap
is `L*v + F + min(qs,L)*K`, where `F` is the frontier cardinality. Only the
first signing request at an active epoch makes function queries. Its eager retry suffixes
are charged even after an earlier success. This counts function calls,
including repeats, rather than distinct cache misses or running time.

[`Security/PRFDerivedUnforgeability.lean`](../../HashSig/GXMSS/Security/PRFDerivedUnforgeability.lean)
proves the complete endpoint on its complete-tree domain. The actual
full-range interaction never queries a filler coordinate. This supports the
two-law idealization and function-query cap `N*v + min(qs,N)*K` without a filler
law or a security assumption about an arbitrary extended PRF. The retraction to the
complete-tree domain sends a filler input to a retry input at a default message, so
the complete-tree distinguisher and its theorems take `[Inhabited M]`.
[`PRF/DomainTransport.lean`](../../VCVio/CryptoFoundations/PRF/DomainTransport.lean)
preserves the actual key sampler and the query budget. At every input in the
image of the injection, the ideal cache contains the same complete response.
[`Security/Interval/PRFDerivedFullRange.lean`](../../HashSig/GXMSS/Security/Interval/PRFDerivedFullRange.lean)
contains `fullRangeRealCorrespondence`, `fullRangeIdealCorrespondence`,
`fullRangeStrongExperiment`, `fullRangeDisplayedBound` and
`fullRangeStrongReductionBound`. The final bound uses two projection laws;
its `_of_two_codewords` corollary supplies the paper-facing encoding premise.

## Applications and scope

The [interval application](../../HashSigTest/GXMSS/IntervalEndpointApplication.lean) expands all ten
terms at the paper’s Merkle target allowance, including the four filler terms. The tests
[`CompleteEndpointApplication.lean`](../../HashSigTest/GXMSS/CompleteEndpointApplication.lean)
and
[`CompletePRFEndpointApplication.lean`](../../HashSigTest/GXMSS/CompletePRFEndpointApplication.lean)
expand the six direct terms and the additional PRF advantage in the derived scheme. The
[`PRFProductResponse.lean`](../../HashSigTest/GXMSS/PRFProductResponse.lean)
fixture applies the interior, complete and full-range interval bounds. A start query
returns true with probability one third in its real game and one half in its ideal game.
The complete signing reduction observes the same two probabilities through strong freshness,
giving it PRF advantage one sixth.
Its full-range filler projection fails the global filler law, while the
two-law theorem still applies. The
[singleton-code test](../../HashSigTest/GXMSS/PRFCompleteSingleton.lean) also records
the chain start and both retry inputs in order when the first retry succeeds.

Generic encodings, retry, chains, checksums, Merkle adapters and oracle
simulation belong below `HashSig` in VCVio or ToMathlib. GXMSS construction and
scheme-specific security remain in `HashSig/GXMSS`. Complete security uses the
interval proof; it does not maintain a second complete reduction proof cone.

These are conditional standard-model bounds. They do not establish hardness
of a concrete hash, a concrete parameter recommendation, PRF correctness,
Rust extraction, implementation refinement, measured runtime or SLH-DSA
certificate discharge. The finite-query bounds do not supply the paper's
asymptotic runtime claims.
