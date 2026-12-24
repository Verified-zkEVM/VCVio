# Computational complexity in VCVio

VCVio uses one definition of probabilistic polynomial time and one way to prove it.

- **Definition.** `PPT` means strict uniform probabilistic polynomial time on a machine:
  cslib-frontier's `IsPPTOn`, and `IsOraclePPTOn` for a machine with an oracle. One probabilistic
  multi-tape Turing machine and one polynomial clock serve every input, and the clock bounds every
  run, whatever the coins.
- **Proof.** A program over an oracle interface gets a *polynomial run* in PolyFun: one machine whose
  steps are admissible in a step class, with polynomially many rounds and polynomially bounded state.
  PolyFun derives polynomial runs along the binds, calls, branches and loops of the program. An
  adequacy theorem turns a polynomial run into the definition above.

VCVio defines no cost model and no machine of its own. It states games, reductions and programs, and
applies PolyFun's rules to them. [VCVio#906](https://github.com/Verified-zkEVM/VCVio/issues/906)
tracks the connection.

## Where each part lives

| Layer | Holds | Names a machine? |
| --- | --- | --- |
| PolyFun | Polynomial runs (`PolyRun`, `IsPolyRealizableOn`, `IsPolyRealizableWithSilentOn`), their rules, charge bounds. All are generic in the step class. | no |
| `PolyFunFrontier` | The step class of multi-tape polynomial time, and the adequacy theorems `PolyRun.isPPTOn`, `PolyRun.isOraclePPTOn`, `IsPolyRealizableWithSilentOn.isPPTOn` | yes |
| VCVio | [`SecurityFamily.IsPolyRealizableWithSilentOn`](../../VCVio/CryptoFoundations/Asymptotics/ComputationalComplexity.lean), which applies PolyFun's predicate to a family indexed by a security parameter; games and reductions | no |
| [`VCVioFrontier`](../../VCVioFrontier/README.md) | Adequacy for programs run by `simulateQ`, and the machine-level examples | yes |

The boundary follows the dependencies. CSLib has no probabilistic machine, so anything that names one
depends on cslib-frontier and lives in a Frontier package. Core VCVio and core PolyFun import neither
Frontier package. A module can move into a core library once CSLib has what it uses.

## From a program to a machine

1. Write the algorithm as a program `α → OracleComp spec β`, or as a family
   `(n : ℕ) → α n → OracleComp (spec n) (β n)`.
2. Fix a *boundary*: an encoding of the inputs, outputs, queries and answers.
3. Derive a polynomial run with PolyFun's rules. The pure parts need a proof that they are admissible
   in the step class. In the Frontier packages that is a proof of polynomial-time computability, which
   cslib-frontier's `polytime` tactic often finds.
4. Apply adequacy against an implementation of the oracles that is itself strict PPT
   (`IsPolyRealizableWithSilentOn.isPPTOn_simulateQ`). The conclusion is `IsPPTOn` for the simulated
   program.

The [parity of `n` coin
flips](../../VCVioFrontier/VCVioFrontierTest/CryptoFoundations/ComputationalComplexity.lean) is a small
family that goes through all four steps.

A program with no loops has a shorter route: unfold it under the implementation and close the goal
with cslib-frontier's `ppt` tactic. The one-time pad and ElGamal examples do this.

`VCVioFrontier` proves strict PPT for one-time-pad encryption, the one-time ElGamal reduction, the
Merkle transcript extractor and Fischlin's online extractor. Merkle path verification and building a
salted Merkle tree are strict oracle PPT relative to their hash, lowered to cslib-frontier's word
oracle through a codec, and the tree builder is strict PPT under the cached random oracle. Its README
walks through them.

## What the statement has to rule out

Each item is a way to call an inefficient computation efficient. The right column says what excludes it.

| Problem | What excludes it |
| --- | --- |
| **Arbitrary functions.** A Lean function does unbounded work inside `pure`, a continuation or a state update. | Every step of the machine is admissible in the step class. |
| **Cached encodings.** An encoding stores the answer to a hard problem beside its input. | The boundary's encodings are part of the statement, where a reader sees them. The machine chooses the encoding of its hidden state, and reaches a state only through admissible maps from the input. |
| **Advice.** A separate machine for each parameter stores a table. | `SecurityFamily.packProgram` makes a family one program that receives the parameter as input, and one machine implements it. |
| **Query-count substitution.** A program makes few queries and does unbounded work between them. | A bound on queries is a consequence of a polynomial run and does not give one. `SecurityFamily.IsPolyRealizableWithSilentOn.exists_isTotalQueryBound` states the direction that holds. |
| **State growth.** Polynomially many cheap steps double the state each time. | The run bounds the size of every reachable state. |
| **Unlikely branches.** A long branch has probability zero or a small probability. | The bounds hold on every run along the allowed answers. Probability does not enter them. |
| **Free sampling.** A distribution counts as efficient with no implementation from bits. | Sampling is a query. Adequacy needs a strict PPT implementation of it. |

Two conditions are left to the author of a statement:

- **The encoding of the security parameter.** Bounds are polynomial in the encoded size of the packed
  input `⟨n, x⟩`. They are polynomial in `n` when that size is, as for a unary encoding of `n` and an
  input of polynomial size.
- **The allowed answers.** The bounds say nothing after a query with no allowed answer. The relation
  `allows` should admit every answer that the intended implementation can give. Adequacy asks for
  exactly those answers.

## Scope

- **Length of replies.** `allows` fixes one bound on the replies, such as a polynomial in the length of
  the query. A statement that quantifies over reply lengths after the machine is chosen, as in [Kapron
  and Cook's type-2 feasibility](https://doi.org/10.1137/S0097539794263452), has no counterpart here.
  cslib-frontier's `IsOraclePPTOn` covers every oracle in another way: its clock depends only on the
  input, and the machine reads a bounded prefix of each reply. The case it leaves out is a running time
  that grows with replies of unknown length.
- **Expected time.** The definitions are worst case. [Katz and
  Lindell](https://www.cs.umd.edu/~jkatz/papers/expected-full.pdf) show that expected polynomial time
  does not compose freely with oracle access, so it would need its own definition and rules. A rejection
  sampler whose loop has no bound is not strict PPT.
- **Nonuniform computation.** cslib-frontier has P/poly. VCVio has no nonuniform notion for
  interactive programs.
- **Reactive systems.** A family here is a set of finite programs. In a network, components that are each
  polynomial per activation can still activate one another superpolynomially often, so the UC layer
  needs a bound on the whole system. See the [IITM model](https://doi.org/10.1007/s00145-020-09352-1)
  and [VCVio#633](https://github.com/Verified-zkEVM/VCVio/issues/633).
- **Fixed parameters.** A polynomial-time class says nothing about one parameter set. Concrete bounds
  count queries or operations; see the [query-tracking guide](../agents/query-tracking.md).

## Sources

- [Goldreich, *Foundations of Cryptography*](https://www.wisdom.weizmann.ac.il/~oded/foc-book.html), and
  [Arora and Barak, *Computational Complexity*](https://theory.cs.princeton.edu/complexity/book.pdf):
  strict polynomial time, with a bound independent of the coins, on one fixed machine.
- [Boneh and Shoup, *A Graduate Course in Applied Cryptography*](https://toc.cryptobook.us/): running time,
  oracle queries and advantage as separate quantities of a reduction. `SecurityGame.ReductionWithCost`
  keeps them separate.
- [FCF](https://www.cs.cornell.edu/~jgm/papers/FCF.pdf), [CertiCrypt](https://doi.org/10.1145/1480881.1480894),
  [EasyCrypt's cost system](https://adrienkoutsos.fr/papers/journal-ec-cost.pdf),
  [SSProve](https://doi.org/10.1145/3594735) and [CryptHOL](https://eprint.iacr.org/2017/753.pdf): security
  definitions parameterized by a class of adversaries, and cost kept apart from game reasoning.
