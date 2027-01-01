# VCVioFrontier

## Start with the one-time pad

The pad’s polynomial interface `coinSpec` has one request, `()`, with response type `Bool`.
The CSLib free tree `encryptWord msg` asks once for each message bit and returns the
coordinatewise XOR of the answers with the message. Choose how to answer those requests
by installing a PolyFun handler. VCVio spells that fold `simulateQ`.

From a separate checkout for the nested package, run the worked example from the repository root.

```sh
cd VCVioFrontier && lake exe cache get && lake build VCVioFrontierTest.Examples.OneTimePad
```

To print the first result, save the snippet below to a scratch file and run
`lake env lean /path/to/PadReview.lean` from the nested package.
[Open the Lean example](VCVioFrontierTest/Examples/OneTimePad.lean)

```lean
import VCVioFrontierExamples.OneTimePad.Machine
open VCVioFrontier.OneTimePad

#eval (simulateQ tapeBits (encryptWord [false, true, false])).run [true, false, false, true]
-- some ([true, true, false], [true])
```

The tape supplies the key `[true, false, false]`. The ciphertext is `[true, true, false]` and
the final `true` is still on the tape. Try changing the first key bit to `false` and updating the
expected ciphertext in the example. The general law `encryptWord_tapeBits` states the result
for every equal-width key and message and every unused suffix.
[Word program and tape law](VCVioFrontierExamples/OneTimePad/Words.lean)

Install `fairBits` to interpret **the same** `encryptWord` probabilistically.
`WordMachine.agrees` identifies the output distribution of `encryptMachine` with the law of `simulateQ fairBits (encryptWord msg)`.
Then `encryptMachine_rows` proves that any two messages of the same width give identical
ciphertext distributions, including at width zero.

1. Handled by `fairBits`, the key draw is cslib-frontier’s fair-word program
   `Cslib.BitString.sampleList` at the message’s length (`liftM_keyWords`). Encryption returns
   `key xor msg` and the full round trip `key xor (key xor msg)`, so each handled program is a
   draw followed by a word operation. Samuel Schlesinger’s `ppt` tactic from cslib-frontier
   certifies both programs. From each certificate, PolyFunFrontier noncomputably chooses a
   finite-control probabilistic multi-tape machine whose output law agrees with the handler on
   encoded inputs (`MachineRealization.ofIsPPTOn`). Its polynomial clock bounds every supported
   run on every input word. The explicit key sampler has the required output law at clock
   `n + 1` on unary input `n`. The encryption machine has its own polynomial clock.
   [Pad machines and correctness](VCVioFrontierExamples/OneTimePad/Machine.lean)
2. `xorMachine` takes the key as part of its input and draws nothing. PolyFun models its local
   function as the scoped term `key xor msg`. In PolyFunFrontier, Samuel Schlesinger’s
   `polytime` tactic from cslib-frontier proves the primitive word-operation bound, and
   `wordTerm_polyTime` gives the bound for the entire term. [Scoped word terms](https://github.com/Verified-zkEVM/PolyFun/blob/8ef3843842a6131f411511b93ec180edb935dcfb/PolyFunFrontier/PolyFunFrontier/IPFunctor/Scoped/PolyTime.lean)
3. `encryptWord_eq` identifies the tree with VCVio’s encryption experiment. The pad’s
   perfect-secrecy theorem, `oneTimePad.denote_coinOneTimePad_cipherGivenMsg_eq_uniform`,
   proves its ciphertext is uniform for every message. `encryptWord_law` transports this
   distribution to words. `WordMachine.output_law` identifies it with the output measure
   of the same machine that has the halting proof.
   [Original uniform-ciphertext proof](../Examples/OneTimePad/ComputationalComplexity.lean) ·
   [Machine and handler measure](VCVioFrontier/OracleComp/Realization.lean)

## Follow the ElGamal reduction

In VCVio’s one-time IND-CPA game, the adversary chooses two messages and saves state, then
guesses which message was encrypted. The reduction runs that adversary on a Diffie–Hellman
challenge. Its result is whether the guess matched the challenge bit.
[Native game](../VCVio/CryptoFoundations/AsymmEncAlg/INDCPA/OneTime.lean) ·
[Original algebraic reduction](../Examples/ElGamal/Basic.lean)

From the nested package, run `lake build VCVioFrontierTest.Examples.ElGamal.Branches VCVioFrontierTest.Examples.ElGamal.State`.
To inspect the result and its security bound, put the following in the same kind of scratch file
as the pad example and run `lake env lean /path/to/ElGamalReview.lean`.

```lean
import VCVioFrontierTest.Examples.ElGamal.Branches
import VCVioFrontierExamples.ElGamal.Bound

#check VCVioFrontierTest.ElGamal.incorrectGuessLoses
#check VCVioFrontier.ElGamal.AdversaryRealization.implemented_advantage_le
```

1. **Install the adversary and coin handlers.** The typed open reduction and the encoded request
   tree `reductionSource` share the choose, coin and guess steps. `oneTimeChoice` translates
   VCVio’s first message on a true bit to Frontier’s `msg₁`. In `incorrectGuessLoses` the
   handler offers zero and the generator, supplies a false bit, receives the saved state and
   the ciphertext of zero, and guesses true. The reduction therefore returns false.
   [Original open reduction](../Examples/ElGamal/ComputationalComplexity.lean) ·
   [Encoded requests and handlers](VCVioFrontierExamples/ElGamal/Reduction.lean) ·
   [Losing encoded run](VCVioFrontierTest/Examples/ElGamal/Branches.lean)
2. **Identify the machine.** A realization `R` supplies uniform polynomial-time word procedures
   for the two adversary stages. Its choose law preserves both messages and their saved state
   jointly. Its guess law agrees on encoded states and ciphertexts. `machine_output_openOracle`
   identifies the output of `R.machine` at its certified clock with the encoded result of the
   original handled reduction. The clock bounds supported runs on every input word.
   Handled by `runRequest`, the source is the do-block of `ddhReduction_eq`, and
   cslib-frontier’s `ppt` certifies that block from the adversary’s certificates
   (`ddhReduction_isPPT`). The machine and its clock are chosen from this certificate.
   `eval_ddhReduction_fixedBits` also identifies the reducer’s law with the fair mixture of
   Frontier’s two fixed-bit distinguishers after scoring their guesses.
   [Machine correspondence](VCVioFrontierExamples/ElGamal/Security.lean) ·
   [Certificate and fixed-bit comparison](VCVioFrontierExamples/ElGamal/Reduction.lean) ·
   [Frontier’s distinguisher](https://github.com/cslib-community/cslib-frontier/blob/893a69d8cdc05fcec624b9c42eed0331ecb6175b/CslibFrontier/Crypto/Computational/ElGamal.lean#L332)
3. **Install the exponent handler in the honest algorithms.** Fixed exponents recover every
   encoded group-element message for every secret and nonce. A stateful tape handler feeds these
   exponents to key generation and encryption. Decryption draws nothing from the remaining tape. Installing Frontier’s bounded fair-coin
   sampler gives the three fields of the implemented word scheme. If selecting the group
   description from the security parameter is polynomial time, `wordScheme_efficient`
   certifies all three fields, including the option-valued plaintext returned by decryption.
   Handled by the sampler, key generation and encryption are cslib-frontier’s bounded programs,
   and decryption returns `some` of its deterministic decryption, so cslib-frontier’s
   certificates give the three fields.
   [Honest programs and sampler equations](VCVioFrontierExamples/ElGamal/HonestPrograms.lean) ·
   [Implemented algorithms](VCVioFrontierExamples/ElGamal/Honest.lean) ·
   [Tape-handler round trip](VCVioFrontierTest/Examples/ElGamal/State.lean) ·
   [Frontier’s bounded algorithms](https://github.com/cslib-community/cslib-frontier/blob/893a69d8cdc05fcec624b9c42eed0331ecb6175b/CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean)
4. **Read the bound at a single parameter.** With exact exponents, `R.advantage_eq` gives
   exactly twice the DDH advantage of this adversary’s named distinguisher. Each bounded
   fixed-bit game incurs error at most `2 / 2^n`. Together these give
   `R.implemented_advantage_le`, bounding the original VCVio game by `2 * AdvDDH + 4 / 2^n`.
   Both statements hold before assuming DDH.
   [Original factor-of-two proof](../Examples/ElGamal/Basic.lean) ·
   [Exact-exponent machine games](VCVioFrontierExamples/ElGamal/Security.lean) ·
   [Implemented advantage](VCVioFrontierExamples/ElGamal/Bound.lean)

For asymptotic security, assume uniform machine DDH for a prime-order group family with a fixed
public description at each security parameter. For bit messages, `bitAdversary_secure` covers
every uniform strict-PPT two-stage bit-message adversary. For guarded word messages,
`wordGame_measure_negligible` covers every uniform strict-PPT word adversary when the
polynomial-time guard accepts only group-element encodings. For the unguarded group-message
game, `implemented_secureAgainst` covers word adversaries realizing a typed adversary as in
step 2. [Bit and guarded-word theorems](VCVioFrontierExamples/ElGamal/Honest.lean) ·
[Unguarded security theorem](VCVioFrontierExamples/ElGamal/Bound.lean) ·
[Uniform DDH assumption](https://github.com/cslib-community/cslib-frontier/blob/893a69d8cdc05fcec624b9c42eed0331ecb6175b/CslibFrontier/Crypto/Computational/DiffieHellman.lean#L366)

## Run an extractor as one machine

The Merkle transcript extractor `treeAt` rebuilds a partial tree from a claimed root, the
random-oracle log and a skeleton whose internal vertices carry the oracle keys to look up. The root
package writes it as the priced program `treeAtProg`, whose requests are inspections of logged
entries and builds of output vertices. By `MerkleTreeExtractor.treeAtProg_isPPTOn`, for each
implementation that answers both kinds of request in strict PPT, one strict PPT machine computes
`treeAtProg` simulated by it, whenever the key and the two child labels of a query are read in
polynomial time. `MerkleTreeExtractor.treeAt_isPPTOn` is its instance at the implementation that
answers inspections by the actual comparisons (`treeAtImpl`), under which the program returns
`treeAt`. `treeAtProg_erasure_runningTime_and_isPPTOn` states the erasure, the running-time bound
and the machine together. The skeleton, its keys, the log and the root are all input, so the same
machine serves every tree shape. The skeleton travels as the preorder stream of its vertices
(`encKeyedSkeleton`), and the machine scans that stream once with a stack of labels
(`treeAtStepProg`), making the requests of `treeAtProg` in the same order
(`foldlM_treeAtStepProg_eq`). The certificate comes from PolyFun's rules for handled calls, list
search and loops, with no machine built by hand. [Encodings, scan and
certificate](VCVioFrontier/CryptoFoundations/MerkleTree/Extractor.lean) · [Input-size and instance
checks](VCVioFrontierTest/CryptoFoundations/MerkleTree.lean) · [Original
extractor](../VCVio/CryptoFoundations/MerkleTree/Extractor.lean)

Fischlin's online extractor `onlineExtract` searches the random-oracle log for a second accepting
transcript of one repetition and runs the Σ-extractor on the pair it finds.
`Fischlin.onlineExtract_isPPTOn` gives one strict PPT machine for it when the Σ-verifier runs in
polynomial time and the Σ-extractor is strict PPT. The number of repetitions and the hash length
are input beside the statement, the proof and the log, so the same machine serves every choice of
them. At fixed parameters the input is a flat record (`flatView`), and the search on it,
`flatFindWitness`, is the extractor's own (`flatFindWitness_flatView`). The certificate nests two
list-search rules and makes one call of the Σ-extractor. It certifies the extractor as a
function. A machine for the priced program `onlineExtractProg` under any implementation, as for
the Merkle extractor, is out of scope. Its interface of requests (`OnlineExtractOp`) compares
repetition indices in `Fin ρ`, so it depends on `ρ`, which the machine takes as input.
[Encodings, search and certificate](VCVioFrontier/CryptoFoundations/Fischlin/Extraction.lean) ·
[Search and instance checks](VCVioFrontierTest/CryptoFoundations/Fischlin.lean) ·
[Original extractor](../VCVio/CryptoFoundations/Fischlin/KnowledgeSoundness/Extraction.lean)

## Run a verifier relative to its hash

The root package's `PerfectMerkleTree.verifyM` checks an opening of a natural-number-indexed
Merkle tree. It climbs from the leaf digest along the authentication path, making one call of the
node hash per level, and compares the result with the root. The monad is a parameter. Here it is
the free program over a typed hash interface (`verifyProg n`), so the hash stays an oracle. A query
of that interface is a node's height and index with its two child digests, and its reply is an
`n`-bit digest. The leaf index, the leaf digest, the path and the root are all input, so one
program serves every tree height.

A codec presents the typed interface to cslib-frontier's word oracle (`nodeCodec`). A query is sent
as its encoding, and the first `n` bits of the word reply are read as the digest. By
`verifyProg_isOraclePPTOn`, the verifier lowered along the codec's lens is strict oracle PPT. The
certificate is a derivation over the typed interface under every answer, with no machine built by
hand. The climb is a fold over the path with one call per level (`climbM_eq_foldlM`), and
PolyFunFrontier's adequacy theorem for codecs turns the derivation into the certificate. Against
the codec's word oracle for any typed hash oracle, the lowered program runs as the typed one
(`runWith_wordOracle_verifyProg`). Against a deterministic hash, the typed verifier returns the
pure comparison of `climb` with the root (`runWith_verifyProg_pure`). The digest width is a fixed
parameter. [Verifier, codec and
certificate](VCVioFrontier/CryptoFoundations/MerkleTree/Verify.lean) · [Monadic verifier and its
fold](../VCVio/CryptoFoundations/MerkleTree/Addressed/NatIndexed/Verify.lean)

## Cache a word oracle as the random oracle

VCVio's lazy random oracle `romImpl` answers a fresh query with a uniform reply and caches it.
cslib-frontier's `cachedSamplerOracle` does the same for word requests, drawing a fresh reply from
a given sampler and keeping a list of word entries. Lower a random-oracle program to words along
`probOracleLens`, which relabels VCVio's interface as cslib-frontier's, and a codec's lens. Run
against the cached sampler from the empty cache, it has the output law that
`ProbCompRuntime.rom` gives the typed program (`rom_evalDist_eq_runState_cachedSamplerOracle`).
Every request word must be valid for the sampler, and the decoded fresh reply must be uniform. The
joint law, with the word cache read as a typed cache (`decodeCache`), is
`evalDistEq_runState_cachedSamplerOracle`. A program that asks the same query twice gets equal
answers from the cached sampler and, with positive probability, unequal ones from a sampler that
draws afresh for every request. [Lowering and law](VCVioFrontier/OracleComp/RandomOracle.lean) ·
[Repeated queries](VCVioFrontierTest/OracleComp/RandomOracle.lean)

## Build a salted Merkle tree under the cached random oracle

VCVio's `SaltedMerkle.commitTree` builds the tree of the salted Merkle commitment for given
messages and salts with the monad-generic builder `buildMerkleTreeAddressedM`, one random-oracle
query per vertex. `SaltedMerkle.buildProg` runs the same builder over the typed random-oracle
interface with `n`-bit digests. A codec sends each query as its encoding and reads the first `n`
bits of a word reply as the digest. Lowered along it, the builder is strict oracle PPT on the
messages and salts (`buildProg_isOraclePPTOn`), derived by PolyFun's call and bind rules down the
skeleton. Run against the cached sampler from the empty cache, it is strict PPT
(`buildProg_isPPTOn_cachedSampler`). With the law of the previous section, the output of that
machine, read as a commitment, has the law that `ProbCompRuntime.rom` gives `commitTree`
(`rom_evalDist_commitTree`). The depth and the digest width are fixed, so there is one machine for
each depth and width. The query encoding must compute leaf and node queries in polynomial time,
and the reply sampler must be strict PPT. The salts are input: the salt sampling of the scheme's
`commit` is not covered. [Builder, certificates and
law](VCVioFrontier/CryptoFoundations/MerkleTree/SaltedCommit.lean) · [An honest instance and the
output size](VCVioFrontierTest/CryptoFoundations/MerkleSaltedCommit.lean) · [Original
commitment](../VCVio/CryptoFoundations/MerkleTree/Salted/Defs.lean)

## Build

Import `VCVioFrontier` for the probability, machine and security bridges and the extractor,
verifier and salted-tree certificates.
Import `VCVioFrontierExamples` for the worked OTP and ElGamal proofs. The stable root and
Aeneas use root PolyFun on Lean 4.37.0. Frontier selects PolyFun and PolyFunFrontier together
on cslib-frontier’s Lean 4.37.0-rc2, CSLib and Mathlib pins. Use a separate worktree for the nested
build, since the path dependency on VCVio writes into the parent directory's `.lake/build`.

```sh
cd VCVioFrontier
lake exe cache get
python3 ./scripts/check-pins.py
lake build VCVioFrontier VCVioFrontierExamples
lake test
lake exe mk_all --lib VCVioFrontier --module --check
lake exe mk_all --lib VCVioFrontierExamples --module --check
lake exe axiomsweep --root VCVioFrontier --root VCVioFrontierExamples --check
```

To replay the production root and its imports in a fresh kernel after the build, run
`lake env leanchecker --fresh VCVioFrontier` from this directory. The
[VCVioFrontier workflow](../.github/workflows/frontier.yml) runs this check when you select
`replay_frontier` on a manual run. Its summary reports elapsed seconds, peak resident
memory in KiB and the exit status. Regular PR builds skip replay.

The pin check requires Python 3.11 or newer. After publishing a new PolyFun revision, run
`python3 ./scripts/check-pins.py --sync-from /path/to/PolyFun <commit>` here to update the
two PolyFun dependencies, Frontier, CSLib, Mathlib and the toolchain together.
