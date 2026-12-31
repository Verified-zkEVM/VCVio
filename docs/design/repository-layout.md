# Repository ownership and consolidation

Status: current placement policy; the migration table distinguishes planned moves.

## Source and build boundaries

| Area | Responsibility | Build and dependency boundary |
|---|---|---|
| `ToMathlib/` | General mathematical utilities intended for Mathlib | Below the cryptographic framework |
| `VCVio/` | Oracle computations, probability, program logic, crypto interfaces and reusable constructions | Main public library |
| `VCVio/Quantum/Foundations/` | Generic quantum lemmas that can move to QuantumFoundations | Imports only QuantumFoundations and Mathlib |
| `VCVio/Algorithms/` | Pure implementations, encodings and functional-correctness results | May use Mathlib, ToMathlib, generic PolyFun/CSLib and sibling algorithms |
| `VCVio/CryptoFoundations/` | Cryptographic interfaces, assumptions, games and generic reduction theory | Uses the framework; does not import concrete schemes |
| `VCVio/Schemes/` | Named constructions with their correctness and security proofs | Uses algorithms and foundations, never Examples or widgets |
| `LatticeCrypto/`, `HashSig/` | Existing lattice and hash-signature libraries | Peers above VCVio; migrate only in dependency-complete slices |
| `Examples/` | Pedagogical consumers and proof walkthroughs | Above reusable libraries |
| `Examples/Widgets/` | Interactive proof visualizations used by the examples | Presentation dependency, never a scheme dependency |
| `VCVioTest/`, `LatticeCryptoTest/`, `HashSigTest/` | Tests, vectors and executable regressions | Mirror the owning implementation; fixtures do not enter proof libraries |
| `Extern/`, `csrc/`, `third_party/` | FFI bindings, native shims and vendored backends | Proof libraries never import Extern; downstream links work without submodules |
| `Interop/` | Sub-projects connecting VCVio to outside code and tools: source-language models, imported references and conformance | One Lake package per sub-project (`Interop/<Sub>/`), each with its own trusted base; core never imports it, and a sub-project imports another only through a listed `require` |
| `VCVioFrontier/` | Uniform machine realizations and security of probabilistic programs | Nested package on PolyFunFrontier's Lean, CSLib and Mathlib pins |
| `VCVioFoxglove/` | `OracleComp` programs in the Foxglove probabilistic separation logic | Nested package on Foxglove and iris-lean, at VCVio's Lean and Mathlib pins |
| `docs/`, `scripts/`, `.github/` | Guides, validation tools and CI | Commands and references follow the same ownership boundaries |

Root Lean files are public umbrellas; root Lake files define package and target boundaries.
Keep a separate library or package when dependency, trust or build isolation requires it.
A topic directory alone does not require another top-level library. In particular, shared
hash implementations belong in VCVio rather than in a new peer Algorithms library.

Keep one implementation and update its consumers when moving it. Preserve declaration names,
proof statements and attribution where a move changes only module ownership. Examples should
contain instructional uses, not forwarding aliases for library definitions. Test support may
be shared by other test libraries without pulling a scheme into pure implementation imports.

## Optional backends and external bridges

External bridges live in `Interop/`, one Lake package per sub-project, each with its own trusted
base, assumptions and coverage; [`Interop/README.md`](../../Interop/README.md) indexes them and
states the rules they share.

PolyFun owns the generic realizability theory. The optional VCVioFrontier package uses
PolyFunFrontier's interpretation of polynomial free programs as multi-tape Turing machines.
The VCVio package connects their output laws to its measure semantics and uses them in security
experiments. See the [package guide](../../VCVioFrontier/README.md).

The optional VCVioFoxglove package interprets `OracleComp` into Foxglove's programs of coin
flips, so that Foxglove's weakest precondition and its rules apply to VCVio programs. It proves
rules and probability bounds for the lazily sampled random oracle, and that the interpretation
agrees with VCVio's probability semantics. Foxglove depends on iris-lean,
which the core libraries do not require. See the [package guide](../../VCVioFoxglove/README.md).

The `VCVioCslib` library, a one-file non-uniform P/poly facade over PolyFun's
`ComplexityBackends.CslibSingleTape`, was removed. cslib-frontier has its own P/poly, so the
crypto-facing non-uniform facade belongs in `VCVioFrontier`. The `VCVioComplexity` nested
package, which pinned complexitylib at `b6738219`, was also removed: cslib-frontier is the
renamed complexitylib, and its machines give the definition of polynomial time in the
[complexity design](computational-complexity.md)
([#906](https://github.com/Verified-zkEVM/VCVio/issues/906)). The removed sources remain in git
history.

## Upstream comparison

[CSLib's algorithm policy](https://github.com/leanprover/cslib/blob/main/Cslib/Algorithms/README.md)
groups implementations and their correctness/complexity results, with language-specific
subdirectories and shared semantics elsewhere. VCVio currently has one native implementation
language, so an extra Lean directory would not distinguish implementations. Foreign source
models and conformance remain under Interop.

[PolyFun's ownership guide](https://github.com/Verified-zkEVM/PolyFun/blob/main/README.md)
places generic computation models, handlers and program logic below cryptographic applications.
Reusable semantic machinery belongs there; VCVio owns cryptographic interpretations and proofs.
Mathlib-facing additions remain in ToMathlib. Directory similarity to an upstream project does
not imply interchangeable semantics or justify copying its implementation.

Mathlib enforces directory independence with its
[`directoryDependency` linter](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Tactic/Linter/DirectoryDependency.lean),
including transitive imports. Its configuration is partly specific to Mathlib, and the v4.34
version keeps its rules in Lean. [importGraph](https://github.com/leanprover-community/import-graph)
provides reusable graph analysis; both projects use Lean's import parser.

VCVio uses `Lean.parseImports'` for its existing interop and FFI guards, the boundaries between
`Interop/` sub-projects and the pure-algorithm boundary. These are a few coarse independence
requirements. The other placement rules above are review guidance; the guard does not encode a
total directory order or the whole framework DAG. The source check needs the pinned Lean
toolchain but no built modules or Lake dependencies.

## Migration slices

| Slice | Current location | Planned destination and prerequisites |
|---|---|---|
| Shared hashes | `VCVio/Algorithms/` | Extracted; pure tests and vector provenance in VCVioTest; SLH-DSA profile tests remain with HashSigTest |
| Schnorr and Pedersen | `VCVio/Schemes/` | Extracted with the complete proof and test groups; instructional consumers remain in Examples |
| KEM–DEM and MAC-from-PRF | `VCVio/Schemes/` | Extracted with the measure component, security reductions and regression tests; generic KEM, DEM, PRF and MAC interfaces remain in CryptoFoundations |
| One-time pad | Examples | Separate its widget presentation before moving the reusable implementation |
| ElGamal | Examples | Move definitions, proofs, cost certificates and handler execution together after their dependency audit |
| GPV hash-and-sign | CryptoFoundations | Separate the generic preimage-sampling interface from the named construction, then update Falcon's consumer |
| HashSig and LatticeCrypto | Existing peer libraries | Later scheme-by-scheme moves with tests, FFI consumers and import updates; no wholesale relocation in this pass |

The first three slices complete the current consolidation. Later rows record prerequisites
for future moves.

## Shared hash API

Import `VCVio.Algorithms.Sha2` or `VCVio.Algorithms.Keccak` for the shared implementations;
`VCVio.Algorithms.Encoding` owns the fixed-width big-endian natural encoding. The SHA-256
implementation exposes its round state, schedule expansion and feed-forward operations for
functional-correctness proofs. These modules have no oracle, scheme or interop imports.

The former SLH-DSA hash namespaces move to `VCVio.Algorithms.Sha2` and
`VCVio.Algorithms.Keccak`. Names carry no underscores (the lint baseline accepts no new
`defsWithUnderscore` entries): `sha512Trunc224`, `sha512Trunc256` and their initial values
`iv512Trunc224`, `iv512Trunc256`; `sha3Digest224` through `sha3Digest512`; and the SHA-512 word
functions `bsig0Sha512`, `bsig1Sha512`, `ssig0Sha512`, `ssig1Sha512`, `hmacKey0Sha512`.
SLH-DSA adapters remain in HashSig and consume these implementations directly.

`lake exe algorithm_tests` runs the pure regressions and checks the pinned shared corpus in
`VCVioTest/Algorithms/HashVectors/`. It also runs the leanSeal known-answer tests against the
vendored vectors in `VCVioTest/PointerChainPuzzle/LeanSealVectors/`, and the ideal K-PKE
decryption round trip at ML-KEM-512 in `LatticeCryptoTest/MLKEM/SecurityINDCPA.lean`.
`slhdsa_primitive_tests` checks the scheme's address boundary and twelve profile fingerprints.
The corpus split preserves the input/output bytes, source hashes and evidence classifications; it
does not regenerate expected answers.

## Documentation checks

See [Python tooling](../../CONTRIBUTING.md#python-tooling) for uv setup and the
commands used by the Agent Docs workflow.

`scripts/check-agent-docs.py` inventories every tracked or non-ignored first-party Markdown
and Lean file. It checks local Markdown links and anchors, and repository-root file paths in
Markdown and Lean comments. Dependency URLs and explicitly historical or planned bare paths
are distinguished from live local references. Vendored submodules and ignored build artifacts
are outside that inventory; the CLAUDE symlink is checked through its canonical AGENTS source.

`scripts/check-doc-names.py --resolve` checks the agent guides and the docstrings and comments
of the proof libraries against compiled declarations. A docstring name that did not resolve
when the Lean check began is listed in `scripts/doc_names_lean_baseline.txt`, and any other
fails. Its retired-name pass also checks design notes, reading notes and source comments. Optional
backend names must be resolved in their owning environment. The reference audit also includes
build commands, dependency versions, upstream citations and script/CI consumers of moved files.
Generated guide fragments remain checked by `scripts/extract-doc-fragments.py --check`.

## Archived inputs

The trees from before the consolidation are preserved:

- Main: `afa6593f15e1e79ecb3cf22fc56191cecb452bb0`.
- PR #821: `53e93b7679cc222c26ad1027779e4840a4262a93`.
- PR #840: `2e26289cb94d2a287ae3a8a4f380304dd4b3cb99`.
- Remote archive branches: `archive/main-before-consolidation-20261015`,
  `archive/measure-before-consolidation-20261015`, and
  `archive/cryptol-before-consolidation-20261015`.
