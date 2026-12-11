# Headline security results

Each entry identifies the experiment, the assumptions a caller must supply, the work counted and the bound that Lean checks. The theorem names resolve in the documentation check. The linked test modules use Lean's `recall` command to compare the full type with the public declaration, including its hypotheses. Run `lake test` after changing a statement. The library axiom sweep enforces the standard axioms across production declarations. Keep a separate axiom guard when a result promises a stricter dependency set.

## SLH-DSA-SHAKE-128s

These results bound strong unforgeability of deterministic pure-mode signatures. Key generation draws independent uniform seeds. All hash roles share one classical random oracle on byte strings with 30-byte answers. A forgery must verify and its request/signature pair must be fresh. The numerical bounds are analyses of this experiment. FIPS 205 specifies the algorithms. [FIPS 205](https://doi.org/10.6028/NIST.FIPS.205) · [Proof and source map](../design/slh-dsa-shake128s-suf-cma.md) · [Checked statements](../../HashSigTest/SLHDSA/SHAKE128s/HeadlineStatements.lean)

| Statement | Budget and guarantee |
| --- | --- |
| `slhDsa_sufCma_le` | Each request carries its own context. With probability one there are at most 2⁶⁴ signing attempts and at most *q* units of work. Work counts every attempt, direct adversary hash and actual final-verifier hash. Forgery has probability zero when *q* < 569, since an accepting verification alone costs 569 hashes; it is at most (32*q* − 1)/(16 · 2¹²⁸) + 34 · Aₕₒₙ/2²⁵⁶ up to *q* < 2¹²⁷, and at most one thereafter. Aₕₒₙ counts honest addresses. |
| `slhDsa_sufCma_127` | In the same game, every positive budget gives forgery probability at most *q*/2¹²⁷ under the signing lifetime. |
| `wireStrongAdvantage_le_jointWorkBound` | At a fixed valid context, structural hash and signing caps *qh*, *qs* hold on every adversary path, with *qs* ≤ 2⁶⁴. Take the minimum of the general byte bound with its weak-seed correction and `jointWorkBound` at *qh* + *qs* + 3824. |
| `wireStrongAdvantage_le_workBound` | Under the same fixed-context hypotheses, the conservative linear estimate is (*qh* + *qs* + 3929)/2¹²⁷. |

Hashes internal to key generation and signing have zero weight in the native budget. The proof bounds bad events in the shared oracle directly. Both the structural and actual-work arguments use `bad_event_or_logged_of_settled` to classify forgeries. The wire bridge transports the result to the fixed-context game. [Budget comparison](slh-dsa.md#choosing-a-security-theorem)

The semantic contracts check the definitions behind those bounds. The existing ordinary-test gate checks the signing experiment and structural caps, general bound expressions and profiles, native cost and lifetime accounting, and FIPS framing and construction order. The archived kernel-type inventory and the current checks have separate coverage descriptions. [Contract modules](../../HashSigTest/SLHDSA/Refactor/SemanticContracts.lean) · [Checked equations and historical evidence](../design/slh-dsa-reuse-evidence/r0b/README.md)

## Pointer-chain hiding

The leanSeal hiding game compares two equal-length messages and leaks their length. The attacker gets *Qpre* preprocessing queries and *Qon* online points spread over at most `keyRound n m - 1` rounds. In the ordinary game the attacker proves a cap *qEnc* on challenges. In the capped game the challenger enforces it. Write *Q* = *Qpre* + *Qon*, *P* = `solvePoints n m` and *P′* = *P* + 2*qEnc*. The reduction uses a PRF with 2*qEnc* independently sampled keys. Its running time is an open part of the comparison with the paper. [Paper, hiding theorem and game](https://github.com/leanEthereum/leanSeal/blob/18fe7863b2268d061b89a2e6274eb10065cb2ea6/paper/sections/security.tex) · [Specification §§7–8](https://github.com/leanEthereum/leanSeal/blob/18fe7863b2268d061b89a2e6274eb10065cb2ea6/SPEC.md) · [Declaration-to-source correspondence](../../VCVio/Schemes/PointerChainPuzzle/HidingTheorem.lean)

**Typed random oracles.** Assume finite carriers, an injective salt-to-context map and uniform PRF keys. The generic bound is twice the sum of the following terms. The paper-size bound substitutes 256-bit hashes, 8*b*-bit links, 128-bit salts and nonces, and uses (*Q P′* + *P′*²)/2²⁵⁶ for the hash term. [Exact statements](../../VCVioTest/PointerChainPuzzle/HidingTheorem.lean)

- *Qon*/|L| when *n* ≥ 2, and zero otherwise
- *Qpre*/(|Salt| · |L|)
- (*Q*(*P* + 1) + *P*²)/|S|
- *qEnc*²/(2|N|)
- the multi-key PRF advantage of `hidingDistinguisher`

| Statement | Guarantee |
| --- | --- |
| `hidingAdvantage_sealScheme_le` | Generic bound for one budgeted adversary. |
| `hidingAdvantage_sealScheme_le_paper` | Paper-size bound for one budgeted adversary. |
| `hidingSecureAgainst_sealScheme` | Generic bound uniformly over an admissible class if the reduction preserves admissibility and PRF advantage in the target class is bounded by ε. Both classes are parameters: ε must bound every distinguisher in the target class, so the bound says something only for a resource-bounded class. |
| `cappedHidingAdvantage_sealScheme_le_paper` | Paper-size bound with the distinguisher run on the challenge-capped adversary. |

**Byte encoding.** SHA-256 is modeled as one random oracle on byte strings. HMAC-SHA256 is the multi-key PRF computed outside it. The byte encoding requires *b* ≤ 32, 0 < *n* < 2³². The bound uses the paper-size terms above with `byteHidingDistinguisher`. [Byte theorem and idealization](../../VCVio/Schemes/PointerChainPuzzle/LeanSealHiding.lean) · [Exact statements and concrete client](../../VCVioTest/PointerChainPuzzle/LeanSealHiding.lean)

| Statement | Guarantee |
| --- | --- |
| `hidingAdvantage_byteScheme_eq` | The adapted typed adversary has exactly the byte adversary's hiding advantage, before imposing any query budget. |
| `hidingAdvantage_byteScheme_le`, `hidingAdvantage_byteScheme_le_of_valid` | Ordinary byte hiding under both query and challenge caps. The second takes a valid leanSeal profile. |
| `hidingSecureAgainst_byteScheme`, `hidingSecureAgainst_byteScheme_of_valid` | The same bound with ε in the PRF term, assuming reduction closure and a uniform PRF bound on the target class, with the same caveat on the class as `hidingSecureAgainst_sealScheme`. |
| `cappedHidingAdvantage_byteScheme_le`, `cappedHidingAdvantage_byteScheme_le_of_valid` | The byte challenger enforces the challenge cap. The distinguisher receives the capped adversary. |

The concrete client fixes (*b*, *n*, *m*) = (24, 3, 2), which gives 12 online rounds, *P* = 16 and 192-bit links. It writes out the resulting inequality and reduction.

**Asymptotic families.** Both results lift the typed game with parameter-dependent carriers and budgets. They assume uniform PRF keys, injective context encodings, closure under `hidingReduction`, and multi-key PRF security against the indicated target class. The source and target classes are parameters; PRF security against a class without a resource bound is false, so the conclusion is meaningful only for a resource-bounded target class. The conclusion is negligible hiding advantage throughout the budgeted source class. [Asymptotic theorems](../../VCVio/Schemes/PointerChainPuzzle/AsymptoticHiding.lean) · [Exact statements and satisfiable parameter family](../../VCVioTest/PointerChainPuzzle/AsymptoticHiding.lean)

| Statement | Additional hypotheses |
| --- | --- |
| `hidingSecurityGame_secureAgainst` | The combined statistical term is negligible. |
| `hidingSecurityGame_secureAgainst_of_card` | The inverse hash, link and nonce cardinalities are negligible. The preprocessing, online and challenge budgets and the solve-point count are polynomially bounded. |
