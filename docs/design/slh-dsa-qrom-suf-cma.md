# Quantum strong unforgeability of SLH-DSA-SHAKE-128s

Lean proves a strong-forgery probability below $2^{-27}$ for deterministic pure-mode
SLH-DSA-SHAKE-128s in the quantum random-oracle model (QROM). The benchmark assumes
syntactic caps of $2^{48}$ direct hash calls and $2^{64}$ classical signing requests.
The bound is uniform in the finite limit on direct hash input length.
[Public theorems](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeability.lean)

The Forest of Random Subsets (FORS) is a signature component. In SHAKE-128s it selects one
leaf in each of fourteen trees. A digest is covered when signing has disclosed all the leaves
it selects in its FORS instance.

| Theorem in `SLHDSA.SHAKE128s` | Bound |
|---|---|
| `slhDsa_qrom_sufCma_le` | The main bound for any direct cap and a signing cap of at most $2^{64}$. Its `forsCoverageBound` term uses the mean coverage for the signing cap. |
| `slhDsa_qrom_sufCma_le_closed` | The numerical form. It bounds the FORS mean by the uniform moment estimate. |
| `slhDsa_qrom_sufCma_le_closed_kappa` | The numerical form with the FORS term scored by the concave score $(1+\kappa)u-\kappa u^2$, $\kappa\in(0,1]$. The leading FORS coefficient is $6(1+\kappa)^2$; at $\kappa=1$ it is the closed form above. |
| `slhDsa_qrom_sufCma_27` | The strict $2^{-27}$ benchmark. |
| `slhDsa_qrom_sufCma_serial_lt_two_pow_neg_27` | The same $2^{-27}$ threshold through 639,366,002,172,023 direct calls. [Finite budgets](slh-dsa-serial-survival.md#finite-budgets-at-the-full-signing-lifetime) |
| `slhDsa_qrom_sufCma_serial_touchard_lt_half` | Advantage below $1/2$ through 5,710,422,276,499,121,504 direct calls. |
| `slhDsa_qrom_sufCma_serial_le` | A bound for any direct cap, proved by one comparison over the run against a projected reference. Its coefficient on $q^2/2^{128}$ is about $6.13$ at $\kappa=2^{-10}$. In [Serial quantum theorems](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeabilitySerial.lean). |
| `slhDsa_qrom_sufCma_serial_lt_half` | Advantage below $1/2$ for at most `serialHalfSuccessQueryCap` $\approx 2^{62.17}$ direct calls; `slhDsa_qrom_sufCma_serial_lt_half_of_gate_budget` states the cap as a gate budget. |

The numerical value of the closed formula at the benchmark is about $2^{-27.92}$.
At the same signing cap, it stays below $1/2$ through about $2^{61.46}$ direct calls.
For direct caps $q$ from about $2^{36}$ through that threshold,
$17q^2/2^{128}$ closely approximates the formula. At small budgets the fixed $2^{-59}$ allowance
for the FORS load guard dominates. With zero direct queries the formula evaluates to
about $2^{-58.96}$.
[Closed-form theorem](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeability.lean)

FIPS 205 lists SHAKE-128s in Category 1. The theorem measures work in oracle calls.
Deriving that classification from the theorem would also require comparing concrete
computational costs with AES-128 key search.
[FIPS 205, §11 and Table 2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53)

## QROM review checklist

The advantage is the probability of submitting a verifying request–signature pair
that the signer never returned. The request includes the context. A different
verifying signature on a previously signed request can win.
[Winning event](../../HashSig/SLHDSA/SHAKE128s/Statement/Game/Data.lean)

- **Signing.** The scheme samples independent uniform key seeds. The adversary makes
  classical signing requests and keeps its quantum workspace between replies. A
  framed request encodes the message with its context in the FIPS 205 pure-mode
  format. A rejected request consumes signing budget and appears in the log.
- **Oracle.** One random oracle stands in for SHAKE256 across key generation, signing,
  the adversary and verification. The message hash uses the full 30-byte answer. Each
  16-byte function uses its first 16 bytes. A coherent query XORs all 30 bytes into
  the response register.
- **Input lengths.** Coherent addresses use the type of byte strings of length at most
  the game parameter $B$. Each classical block has a `Fits` proof covering its direct
  hash inputs at every possible reply. Honest key generation, signing and verification
  can hash longer inputs.
- **Budgets.** The theorem requires `Program.Within` for each public key's program.
  The predicate checks every continuation, including those with zero probability.
  The caps count classical and coherent direct hash calls together and signing
  requests separately. For a classical block, the predicate reserves the block's
  worst-case costs before checking every
  continuation against the same remaining budgets. For example, a coin flip can
  select a classical hash on one branch and a coherent hash in the other branch's
  continuation. One block reserves one hash before either continuation. Splitting
  off the coin flip permits a cap of one. The experiment records actual calls.
- **Local operations.** The adversary starts in an oracle-independent substate and
  chooses its program after receiving the public key. It can apply arbitrary local
  operations to its finite workspace. Lost probability mass contributes zero to
  the winning event.

[Game and caps](../../HashSig/SLHDSA/SHAKE128s/Quantum/Game.lean) ·
[Coherent gate equality](../../HashSig/SLHDSA/SHAKE128s/Quantum/XorGate.lean) ·
[Oracle prefixes](../../HashSig/SLHDSA/Security/ByteModel.lean#L218-L236) ·
[Shared-table regression](../../HashSigTest/SLHDSA/QuantumBasisRead.lean) ·
[Strong-freshness regressions](../../HashSigTest/SLHDSA/QuantumGameWins.lean)

## Classical embedding and the direct-query window

[`advantage_ofClassical`](../../HashSig/SLHDSA/SHAKE128s/Quantum/Game.lean) equates a classical adversary's winning probability with that of its
embedding when its direct hash inputs satisfy `Fits` for every public key. The downstream
2⁻²⁷ theorem requires this finite-window condition in addition to the two query caps.

For example, a classical program can request one signature, hash the reply on success, and
finish. Its caps are one signing attempt and one direct hash query. For any proposed byte limit
`B`, the type `Option Bytes` also allows a successful reply of length `B + 1`. The continuation
hashes that reply, so the program fails `Fits B`.

An honest successful SHAKE-128s reply has 7,856 bytes. A guarded version preserves the rejection
continuation and hashes a successful reply only after checking its length. It terminates on
other replies, which the honest signer never returns. This preserves the honest execution and
gives a 7,856-byte window for this example. If the program concatenates the reply with other
data before hashing, the length condition applies to the complete hash input.

## Proof route

The proof write-up gives the argument and bound for each game transition.
[Proof of the bound](slh-dsa-qrom-proof.md)

The proof starts with the original FIPS 205 experiment and represents the same oracle
using a finite table. Lean identifiers use `stock` for the original scheme or its execution
and `wire` for the byte-level request and signature interface.

The source counts track direct hash calls and signing requests, plus hash calls by key
generation, signing and verification. The proof compares the table containing all honest
values with one that reveals those values as signing makes them available. The comparison
leaves two forgery events to bound.
[Quantum glossary](../quantum/reference/glossary.md)

| Step | Result | Lean entry points |
|---|---|---|
| Finite shared table | Restrict the table to a domain containing all addresses needed to evaluate the experiment. The fixed-table law preserves every weighted observation of the outcome and the five source counts. | [Finite domain](../../HashSig/SLHDSA/SHAKE128s/Quantum/FiniteDomain.lean) · [Weighted evaluation](../../HashSig/SLHDSA/SHAKE128s/Quantum/WeightedRun.lean) · [Runtime observation](../../HashSig/SLHDSA/SHAKE128s/Quantum/Runtime/Observer.lean) |
| Canonical representation | Pre-sample the honest hash graph and its responses. The resulting table has the original oracle law. In particular, the weighted winning event preserves the byte-level forgery, signing log and verification decision. | [Canonical sampling](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Tables/Sampling.lean) · [Canonical experiment equality](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Comparison/GameLaw.lean) · [Winning-probability equality](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Comparison/WireObservation.lean) |
| Oracle comparison | Hide canonical values until they become available. Give the signer independent randomizers, one for each distinct framed request. A single comparison accounts for both changes on the direct queries. | [Canonical table variants](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Tables/Overlay.lean) · [Joint comparison](../../HashSig/SLHDSA/SHAKE128s/Quantum/Memo/JointAdvantage.lean) |
| Forgery classification | Assume the separation, signing-log and no-hit conditions below. A strongly fresh output of the reference run that the full-table verifier accepts either hits a structural target or has a fresh covered digest. | [Terminal classification](../../HashSig/SLHDSA/SHAKE128s/Quantum/Classification/FreshForgery.lean) · [Averaged event bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/Structural/ForgeryEvents.lean) |
| Structural target bound | Each address has at most one relevant short target. The proof charges its matching probability over the direct queries and the actual verifier trace. | [Addressed search](../../HashSig/SLHDSA/SHAKE128s/Quantum/Structural/TargetSearch.lean) |
| Adaptive FORS and final bound | An exact transport to a compressed oracle preserves the fresh covered-digest event. The stopped-run estimate bounds that event and supplies its contribution to the public theorem. | [Deferred signing](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Deferred/Wire.lean) · [FORS and advantage bounds](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/Security.lean) · [FORS calculation](slh-dsa-quantum-fors-coverage.md) |

The finite analysis domain is fixed before sampling the table. It includes all
coherent addresses and the honest calls that can reach beyond the direct window.
A larger domain accommodates graph addresses and all digest addresses of valid
signing and forgery frames. The fixed-table probability law still holds on
any such superset. The law counts a coherent call once, although its evaluator
reads every cell in the window to supply the gate.
[Finite forgery domain](../../HashSig/SLHDSA/SHAKE128s/Quantum/Structural/ForgeryFrameDomain.lean) ·
[Fixed-table law](../../HashSig/SLHDSA/SHAKE128s/Quantum/WeightedRun.lean)

## Canonical table and oracle comparison

A **canonical input** is an input obtained by computing an honest node of the
sampled hash graph. The full table returns the pre-sampled response at each
canonical input and the base random table elsewhere. A canonical response
has a 128-bit node value and a tail that completes the 30-byte response.
The graph includes the secret derivation seed and determines the public root.
[Canonical setup](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Tables/Setup.lean) ·
[Full-table sampler](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Tables/Sampling.lean)

The **open table** returns a canonical response at a canonical input whose
required graph values are available. It uses the base table at other inputs.
The canonical graph and the list of digests disclosed by signing determine
which values are available.
The **randomizer table** stores one independently sampled nonce per framed request.
Lean identifiers call this table a `memo`. Repeating a frame reuses its nonce.
[Availability](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Tables/Availability.lean) ·
[Open table](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Tables/Overlay.lean) ·
[Randomizer sampling](../../HashSig/SLHDSA/SHAKE128s/Quantum/Memo/JointStock.lean)

**Public-prefix separation** excludes overlap between message-digest inputs
and structural inputs for the chosen public key. The comparison also
requires distinct public and randomizer seeds. The proof bounds the mass
of setups that violate either condition by $2^{-165}+2^{-128}$.
[Separation predicate](../../HashSig/SLHDSA/SHAKE128s/Proof/HashSeparation.lean) ·
[Setup charges](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Tables/SetupCharge.lean)

For each direct query the comparison charges guesses of hidden canonical values
and of the randomizer seed. It uses the same reference state for both. The
first guess lies in the public-seed prefix block. The second lies outside that
block. These two parts share the state's total query weight. The resulting
charge in the square root of the success probability is $2q/2^{64}$.
At most $s$ signing requests and the terminal forgery can cause nonce aliases,
where a nonce equals the randomizer seed. The bound adds $(s+1)/2^{128}$ for
these cases, for signing cap $s$.
[Direct-query comparison](../../HashSig/SLHDSA/SHAKE128s/Quantum/Memo/JointDisagreement.lean) ·
[Alias charge](../../HashSig/SLHDSA/SHAKE128s/Quantum/Memo/JointStock.lean)

## Forgery events and charges

An **unopened match** occurs when a verifier input carries a correct guess
of a canonical value that the signing history has yet to disclose. The proof
charges up to $v/2^{128}$ for this event, where $v=3{,}824$ bounds the number
of final verification calls. This charge also applies at zero direct calls.
[Verifier trace and first hit](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Replay/HiddenVerifier.lean) ·
[Terminal bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/Canonical/Comparison/Terminal.lean)

The residual counts winning outputs in the open reference run under
public-prefix separation. It applies full-table verification and excludes
unopened matches. On each nonzero terminal branch, the signing log tracks
the replies and the digests they disclosed. Under these conditions the
classifier gives either event below. The probability bound adds their
probabilities and permits overlap.
[Terminal classifier and hypotheses](../../HashSig/SLHDSA/SHAKE128s/Quantum/Classification/FreshForgery.lean) ·
[Residual event bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/Structural/ForgeryEvents.lean)

- **Structural target hit.** The verifier reads a deviating structural
  input and gets its canonical 128-bit target. The bound is
  $(2q+\sqrt v)^2/2^{128}$. The proof measures hits along the final verifier's
  query log. [Structural target bound](../../HashSig/SLHDSA/SHAKE128s/Quantum/Structural/TargetSearch.lean)
- **Fresh covered digest.** The submitted signature names a digest address
  absent from the signing log. The digest selects only previously disclosed
  leaves in its FORS instance. The signing-log proof excludes reuse of a
  logged address because its canonical signature bytes would be an exact replay.
  [Signing-log freshness](../../HashSig/SLHDSA/SHAKE128s/Quantum/Classification/SigningLog.lean) ·
  [Adaptive FORS coverage](slh-dsa-quantum-fors-coverage.md)

Let $F(q,s)$ be the FORS load-guard envelope. The parameterized bound on the
original winning probability is

$$
  \left(
    \sqrt{F(q,s) + (2q+\sqrt v)^2/2^{128} + v/2^{128} + (s+1)/2^{128}}
      + 2q/2^{64}
  \right)^2
  + 2^{-128}+2^{-165}.
$$

Lean proves $F(q,s)<2^{-33}$ at the benchmark caps and uses
exact inequalities to obtain the strict $2^{-27}$ result.
[FORS load-guard envelope](slh-dsa-quantum-fors-coverage.md#load-guard-envelope) ·
[Bound composition](../../HashSig/SLHDSA/SHAKE128s/Quantum/Fors/Run/Security.lean) ·
[Benchmark proof](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/QuantumStrongUnforgeability.lean)

## Related results

The classical SHAKE-128s theorem uses a separate work budget and experiment.
[Classical theorem](../../HashSig/SLHDSA/SHAKE128s/Statement/Theorems/StrongUnforgeability.lean) ·
[SLH-DSA guide](../agents/slh-dsa.md)

Related component reductions use multi-target challenge interfaces. The QROM
proof above classifies verifier inputs directly in the canonical table.
[Repaired SPHINCS+ proof](https://eprint.iacr.org/2022/346) ·
[EasyCrypt development](https://eprint.iacr.org/2024/910)

[Public game API regressions](../../HashSigTest/SLHDSA/QuantumGameAPI.lean)
