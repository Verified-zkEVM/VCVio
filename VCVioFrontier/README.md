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
   certifies both programs. From each certificate, `MachineRealization.ofIsPPTOn` noncomputably
   chooses a finite-control probabilistic multi-tape machine whose output law agrees with the
   handler on encoded inputs. Its polynomial clock bounds every supported run on every input
   word. The explicit key sampler has the required output law at clock `n + 1` on unary input
   `n`. The encryption machine has its own polynomial clock.
   [Pad machines and correctness](VCVioFrontierExamples/OneTimePad/Machine.lean) ·
   [Machines from certificates](VCVioFrontier/OracleComp/Realization.lean)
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
   [Fixed-bit comparison](VCVioFrontierExamples/ElGamal/Reduction.lean) ·
   [Frontier’s distinguisher](https://github.com/cslib-community/cslib-frontier/blob/87063d8acdd04168e47c55701c7497de584af566/CslibFrontier/Crypto/Computational/ElGamal.lean#L606)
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
   [Frontier’s bounded algorithms](https://github.com/cslib-community/cslib-frontier/blob/87063d8acdd04168e47c55701c7497de584af566/CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean)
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
[Uniform DDH assumption](https://github.com/cslib-community/cslib-frontier/blob/87063d8acdd04168e47c55701c7497de584af566/CslibFrontier/Crypto/Computational/DiffieHellman.lean#L338)

## Build

Import `VCVioFrontier` for the probability, machine and security bridges.
Import `VCVioFrontierExamples` for the worked OTP and ElGamal proofs. The stable root and
Aeneas use root PolyFun on Lean 4.36.0. Frontier selects PolyFun and PolyFunFrontier together
on cslib-frontier’s Lean 4.36.0-rc2, CSLib and Mathlib pins. Use a separate worktree for the nested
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

The pin check requires Python 3.11 or newer. After publishing a new PolyFun revision, run
`python3 ./scripts/check-pins.py --sync-from /path/to/PolyFun <commit>` here to update the
two PolyFun dependencies, Frontier, CSLib, Mathlib and the toolchain together.
