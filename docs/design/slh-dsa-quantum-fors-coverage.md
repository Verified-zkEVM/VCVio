# Quantum FORS coverage for SHAKE-128s

## Standalone game

The challenger gives a quantum searcher a tape of $p$ independent pairs. Each pair contains
a uniform 128-bit randomizer and a uniform parsed signing digest. The searcher can choose its
program, mixed initial state and final guess as functions of the entire tape. Inside that
conditional experiment the challenger samples a fresh uniform function. The searcher has
coherent addition-oracle access to its full answers and outputs a classical address. The
challenger applies a freshness predicate to the address and checks whether its digest selects
a previously disclosed leaf in every FORS tree of the selected instance.

For a fixed tape, let $D_{i,j}$ contain the disclosed leaves in tree $j$ of instance $i$.
The parsed digest chooses a 63-bit instance and fourteen 12-bit leaves. Its other nine bits
are also present in the adversary's response register. Each parsed view has exactly 512
raw preimages. The accepted full-answer density is therefore

$$
  \lambda(D) = 2^{-231}\sum_i \prod_{j=1}^{14} |D_{i,j}|.
$$

The Lean theorem `freshSearch_le` bounds success by $(1+2q)^2\,\mathbb E[\lambda(D)]$
for programs with at most $q$ oracle rounds and $q$ queried points in total. In particular
this covers sequential queries. The proof sums the fixed-target preimage bound over the disjoint
acceptable **full answers**. Freshness can only reduce the probability. The result permits an
arbitrary finite address domain. The XOR representation is given by `bitsEquiv_xor`. This
prototype uses the search lemmas from VCVio PR #1190 at `fd1804d6a`.
[Search primitives](https://github.com/Verified-zkEVM/VCVio/pull/1190)

## Concrete calculation

Write $\Gamma(p)=\mathbb E[\lambda(D)]$. Fix one uniform target. For any chosen set of $j$
of its fourteen leaves, a single disclosure misses all $j$ with probability
$1-2^{-63}(1-(4095/4096)^j)$. The disclosure can hit any of them only in the target instance.
Independence across disclosures and inclusion–exclusion over the fourteen leaves give

$$
\Gamma(p)=\sum_{j=0}^{14}(-1)^j {14\choose j}
  \left[1-2^{-63}\left(1-(4095/4096)^j\right)\right]^p.
$$

The accompanying Python calculation bounds this expression by directed rounding. The general
closed-form identity above is derived mathematically here. The Lean proof uses the finite
expectation directly.

For comparison, Theorem F.3 (15) of the SHRINCS analysis gives the following upper bound in its
halting ITSR game with independently sampled challenge randomizers. Here $p$ counts challenge
requests, $q$ counts direct quantum hash queries and the randomizer has 128 bits.

$$
  16(q+1)^2\Gamma(p) + 32\big[pq+p(p-1)/2+1\big]/2^{128}.
$$

The table reports approximate negative base-two logarithms of the two terms and of their
sum capped at one. These exponents describe a component-game upper bound at the stated work
budgets. They cannot be read as bits of security of deterministic SLH-DSA.
[SHRINCS analysis, Appendix F](https://github.com/SHRINCS/Security-Analysis/blob/f3bc554db17b4158a977fe867428ce4534ef42a4/SHRINCS-Security-Analysis.pdf)

| Signing requests | Direct hash queries | Digest search | Reprogramming | Capped sum |
|---:|---:|---:|---:|---:|
| $2^{16}$ | $2^{32}$ | 147.000 | 75.000 | 75.000 |
| $2^{32}$ | $2^{48}$ | 99.000 | 43.000 | 43.000 |
| $2^{48}$ | $2^{48}$ | 82.678 | 26.415 | 26.415 |
| $2^{64}$ | $2^{48}$ | 33.749 | −4.000 | 0.000 |

## Transport to the signature game

The SHRINCS Lean development at `f3bc554` proves a fidelity inequality between the two
reprogramming experiments. Its `lemmaC3_both_sharp` bounds both the probability difference
and the difference of square roots in terms of the sum of prefix query counts. The stage
schedule fixes the number of oracle calls between reprogramming requests. The initial vector
has squared norm one, each stage is unitary and the call readout and final test are
projective. The standalone ITSR theorem in that development proves the classical part of F.2.
[Fourier proof](https://github.com/SHRINCS/Security-Analysis/blob/f3bc554db17b4158a977fe867428ce4534ef42a4/lean/ShrincsSecurity/Undetectability/Quantum/ReproQrom.lean)
[ITSR theorem](https://github.com/SHRINCS/Security-Analysis/blob/f3bc554db17b4158a977fe867428ce4534ef42a4/lean/ShrincsSecurity/ITSR/TheoremF2.lean)

A transport proof must preserve the two games' acceptance probabilities and prefix query
costs through intermediate signing outcomes, adaptive stopping and possibly trace-decreasing
instruments. A purification argument needs an explicit abort outcome. Padding an adaptive
schedule requires a proof of its effect on the prefix counts used by the bound. Equivalently,
the Fourier invariant could be transported to VCVio's instrument semantics directly.
[Adaptive reprogramming in the QROM](https://arxiv.org/abs/2010.15103)

For deterministic pure-mode signing, repeated valid requests reuse the same framed message,
randomizer and digest. The game hop must therefore memoize by framed message. For distinct
requests it must control superposition queries to the raw encodings of the secret-keyed
randomizer and the digest. Both calls use the shared byte-string table accessed by the rest
of the signer. A proof of table separation must address intersections of those encodings,
including arbitrary adversary byte strings. Charges for honest accesses and the reduction's
reads remain distinct from adversary $q$. The numerical table does not bound this hop.
[FIPS 205](https://csrc.nist.gov/pubs/fips/205/final)

A different valid signature on an already signed message can reuse its covered digest. The
fresh-address search theorem therefore addresses just one branch of strong unforgeability.
The remaining branch needs a FORS, WOTS+ or authentication-path witness and a reduction
valid under coherent access. The classical transcript of every adversary hash input is
unavailable in this game.
[Repaired SPHINCS+ reduction](https://eprint.iacr.org/2022/346)

## Reproduction

```sh
lake build HashSig.SLHDSA.SHAKE128s.Quantum.ForsCoverage
python3 scripts/slh-dsa/quantum-coverage.py
```
