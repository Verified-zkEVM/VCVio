# Contributing to VCVio

Thanks for contributing.

Start with:

- [`README.md`](README.md) for the project overview
- [`AGENTS.md`](AGENTS.md) for repo workflow, module layering, and proof guidance
- the relevant guides under [`docs/agents/`](docs/agents/)

Before sending work for review:

- Run `lake exe cache get && lake build`.
- After adding new `.lean` files, run `./scripts/update-lib.sh`.
- Do not merge `sorry`: `lake exe axiomsweep --check` fails on any `sorryAx` dependency. Keep
  partial work on its branch.
- State security reductions for a named reduction, simulator, or extractor, not for one that merely
  exists. Adversary types carry no resource bound and Lean can choose witnesses classically, so
  `∃ B, bound ≤ advantage B` holds for every scheme. See
  [Name the reduction in the theorem statement](docs/agents/crypto.md#name-the-reduction-in-the-theorem-statement).
- Keep repo-wide Lean options in `lakefile.lean`. Do not restate `autoImplicit = false` with per-file `set_option` lines.
- Do not disable linters locally or globally to make warnings disappear. Fix the underlying issue instead of adding `set_option linter.* false`, `set_option weak.linter.* false`, or repo-level linter suppressions.

## Check For Overlap

Before you start a formalization, search the open pull requests (PRs) and issues for the same
target:

```bash
gh pr list -R Verified-zkEVM/VCVio --state open --search "<topic or declaration>"
gh issue list -R Verified-zkEVM/VCVio --state open --search "<topic or declaration>"
```

These commands show at most 30 results by default. If a search may match more, raise `--limit` or
narrow the query.

If an open PR covers the same declarations, ask its author whether the work is active. If you open
a PR for the same target, link the earlier PR and explain how your work relates to it. If the
earlier work appears abandoned, you may ask a maintainer whether to proceed. A maintainer may waive
the author-contact step. The waiver has no waiting period, and no maintainer is obliged to give one.

## Python tooling

Install [uv](https://docs.astral.sh/uv/getting-started/installation/) for all repository Python
entry points, including validation scripts, `lake lint`, `lake test` and CI. CI uses uv 0.13.6.
The commands select Python 3.12; uv downloads it if needed. Run them from the repository root.
These checks use only the standard library, and `--no-project` runs them without installing a
package or creating a project environment.

The Agent Docs workflow runs these commands:

```bash
uv run --no-project --python 3.12 python scripts/test-agent-docs.py
uv run --no-project --python 3.12 python scripts/check-agent-docs.py
uv run --no-project --python 3.12 python scripts/extract-doc-fragments.py --check
uv run --no-project --python 3.12 python scripts/test-module-docstrings.py
uv run --no-project --python 3.12 python scripts/check-module-docstrings.py
uv run --no-project --python 3.12 python scripts/check-doc-names.py
```

## Pull Requests

### Title

Use this format for the PR title:

```text
<type>(<optional scope>): <subject>
```

Use one of these types:

- `feat`: a definition, a formalized result, or a feature
- `fix`: a correction of a defect
- `docs`: documentation
- `refactor`: a change to the organization or the interfaces
- `perf`: a performance improvement
- `test`: tests, test vectors, and examples that act as tests
- `chore`: maintenance
- `ci`: CI workflows and checks

Write a short subject that names the change. Use an imperative phrase, such as "add the CMA-to-NMA
reduction". A noun phrase for the result, such as "the hiding theorem for commitments", is also
correct. Do not write "added" or "adds".

Keep ordinary words lowercase, and keep the capitalization of names such as ML-KEM. Do not end the
subject with a period. Use the scope when it identifies the affected component, such as a library,
a namespace, or a scheme. Without a scope, omit the parentheses. For a breaking change, put `!`
before the colon. For example:

```text
feat(FiatShamir): add the CMA-to-NMA reduction for signatures with aborts
docs(design): describe the generic and algebraic group models
refactor(OracleComp)!: rename the query constructors
docs: clarify contribution rules
```

For a public declaration or import that moves, changes incompatibly or disappears, add a short
Markdown entry in `docs/upgrades/pending/`. Choose a filename identifying the change. Give the old
name, the replacement or removal, and a concrete caller edit. The PR check pairs a new entry with
the breaking-change title marker. During review, inspect the module diff and declaration report
for unmarked changes, including namespace moves that keep the same short name.

At a toolchain bump, collect the pending entries into the new tag's upgrade notes, add the tag to
the index, and remove the collected files in the same PR.

### Description

Complete the [PR template](.github/PULL_REQUEST_TEMPLATE.md). Keep the description proportional to
the change, and omit a section that does not apply rather than invent claims for it. Give reviewers
what they need to assess the contribution:

- State the problem, the change, and its purpose.
- Identify the headline declarations. For a security theorem, give the notion, the model, the
  assumptions, and the bound.
- Compare each headline statement with its source, and explain the differences in hypotheses,
  conclusions, and scope.
- When registering a headline in the [results registry](docs/agents/headline-results.md), link
  its source and checked statement. Record its model, assumptions, budgets, bound and named
  reduction when the proof uses one. Update the entry and its test together when the claim changes.
- Give the validation commands, their results, and the commit that they cover.
- List renamed or removed declarations and the callers that the PR updates.
- Link related issues, the base of a stack, and overlapping work.

Keep the claims in the title and the description consistent with the code and the evidence. A
successful build does not show that a statement matches its source.

### Size And Stacking

Give each PR one topic. Separate mechanical changes from mathematical changes when a reviewer can
check each one independently.

Use a stack of PRs when a contribution needs several dependent changes. Each PR in the stack must
build and pass its validation against its base, and its description names that base. To merge a
PR that GitHub marks as stacked, use the asynchronous merge API that the next section describes.

### Tool-Assisted Contributions

You are responsible for content that an AI agent or another tool produces for your contribution:

- Read the headline statements and the full description before you request review.
- Keep temporary plans, handoff notes, and session logs out of the contribution.
- Replace planning codes that a reader cannot find with the maintained source or an
  explanation.
- Describe the current library in reference documentation. Explain the change in the commit or PR
  description.
- Coordinate concurrent tool runs so that they do not open competing PRs for the same target.

## Pull Request Checks And Merge Queue

Before enqueuing a reviewed PR, inspect every check on its current head, including lint and
downstream builds beyond the required-check subset. Resolve failed and cancelled runs; a
successful duplicate does not clear a cancelled run. Use `gh run rerun RUN_ID` for a cancelled
workflow and `gh run rerun RUN_ID --failed` after diagnosing retryable failures. Wait for the
reruns to finish before enqueuing.

The hosted Linux build, lint and downstream jobs run `scripts/free-ci-disk-space.sh` before
restoring caches. It removes unused .NET and Android SDKs and reports disk usage; it does not
change repository sources or Lean/build caches. It requires GitHub-hosted Linux environment flags;
the guard is an operational safeguard, not runner authentication.
`uv run --no-project --python 3.12 python scripts/test-ci-disk-space.py` tests its guards and command boundaries using stubs.

VCVio's `main` uses the merge queue. GitHub-marked stacked PRs require the
[asynchronous merge API](https://docs.github.com/en/rest/pulls/pulls#merge-a-pull-request-asynchronously):
`PUT /repos/Verified-zkEVM/VCVio/pulls/NUMBER/merge-async` with `sha` set to the reviewed head
and `merge_action` set to `merge_queue`. Omit custom merge-method and commit-message parameters;
the queue controls them. The ordinary CLI auto-merge path and GraphQL enqueue operation reject
these stacked PRs. Check the returned request UUID and queue entry, then wait for the queue's
checks and actual merge result before reporting a merge.

An asynchronous merge request for a stacked PR also enqueues the open PRs below it in the stack.
Before you send the request, inspect the checks of every PR that it enqueues, as the first
paragraph of this section describes.

## Attribution And File Headers

This repo uses explicit Lean file headers. Every new Lean file should start with the standard header:

```lean
/-
Copyright (c) CURRENT_YEAR Author Name. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Author Name
-/
```

Replace `CURRENT_YEAR` with the calendar year when the file is created.

Use the following attribution policy:

1. **New files**: Add the standard header with the current year and the author name(s) that should be credited for the new file.
2. **Routine edits to existing files**: Preserve the existing header. Do not rewrite attribution just because you touched the file.
3. **Substantial rewrites or replacements**: If a file is effectively replaced with new content, or an old file is renamed/recreated as a genuinely new file, update the header to reflect the new authorship.
4. **Copied or ported material**: If a new file is derived from an existing file or external source and substantial original structure/content remains, preserve any required upstream attribution and add current credited authors as appropriate.
5. **AI assistance**: Do not add a separate AI-attribution line. Use the repo's normal header format and list only the credited author name(s).

When in doubt, prefer:

- preserving attribution on incremental edits
- updating attribution only when the file is genuinely new or materially replaced

## Documentation Expectations

See the [repository ownership map](docs/design/repository-layout.md) for placement rules,
build boundaries and the staged consolidation.

- Every ordinary Lean source file should have a module docstring near the top using `/-! ... -/`.
- Import-only umbrella modules such as `VCVio.lean`, `LatticeCrypto.lean`, and `Examples.lean`, along with `lakefile.lean`, should stay bare.
- Public definitions and major theorems should have declaration docstrings using `/-- ... -/`.
- Module docstrings should give a concise title and summary, and include notation or references when that context materially helps a reader.
- Declaration docstrings should describe what a definition is or what a theorem states, not how it evolved.
- Docstrings must be intrinsic and descriptive. Cross-reference live definitions when helpful, but do not mention removed or renamed declarations, change history, or reactive phrases such as "replaces" or "renamed from".
- If a file cites papers, include a references section in the module docstring or cite the source clearly in the surrounding docs.
- The [docstring guide](docs/agents/docstrings.md) gives the layout of module docstrings and what a declaration docstring says.
- For ordinary Lean source files, use this prologue layout:
  1. copyright / license / authors header
  2. one blank line
  3. `module`
  4. public and private imports
  5. one blank line
  6. module docstring
  Keep exactly one blank line between these blocks.

## Tests

A test earns its place by a change that makes it fail, when neither the build nor a caller inside
the library reports that change:

- a definition that computes a wrong value while its theorems still hold;
- a definition that a tactic stops handling: a `simp` or `grind` set that loses a lemma, or
  `decide` and `rfl` that stop computing after a switch to well-founded recursion or
  `@[irreducible]`;
- an instance path that diverges or loops (gotcha 12);
- a law that ties universes together or gains a hypothesis;
- an interface that stops elaborating through an ordinary import.

An `example` closed by the lemma it restates, `rfl` against a definition's own body, a bare
`inferInstance` or `#check`, and a claim about the test's own fixture fail only when a name or a
statement changes. The build reports such a change only when a caller depends on the old
statement. Keep such a test when it is the only check of a contract that the library advertises
and no caller exercises:

- a public declaration used at the generality its docstring states, such as an abstract monad, a
  continuous output, a parameter set outside the approved ones, or no measurability premise;
- an instance that must be found through an ordinary import, or a sampler that must compile;
- a specification equation that no theorem's statement depends on, such as the distribution that
  a key generator or a signer samples from.

Delete it otherwise, and say in the group's comment which contract a kept test checks.

A test that is one tactic call is different: `by decide` or `rfl` on a concrete input, or `by simp`
on a goal a user would write, checks that the tactic still works with the definition. Keep one for
each definition and tactic that users rely on, unless a library proof already runs that tactic on
it.

Give a bound or law a negative or boundary case where one exists, and put the evidence in the file
where you can. The probability gates are the model: `fail_if_success grind` before `grind [L]`, and
dated `gap(…)` guards, under the
[tactic-test conventions](docs/agents/probability.md#normal-forms-and-the-tactic-contract). Start
each group of tests with a comment or docstring that says what the tests check and which change
they fail under, so a reader can see why they exist. One per section or group is enough.

A test is not a consumer. A public declaration does not need a test to justify it, and a
declaration that no test names is not unused.

## Writing

The [writing guide](docs/agents/writing.md) offers advice for documentation, docstrings, comments,
commit messages, PR and issue text, and review comments. Use it to improve clarity and precision.
Leave clear, correct text alone, even if it does not follow a rule or the checker reports it.
The requirements elsewhere in this document keep their force.

The [writing workflow](docs/agents/write-technical-prose.md) describes how to draft and revise
that text. During a style edit, keep claims, hypotheses, uncertainty and requirement strength
unchanged. The [vocabulary](docs/agents/writing-vocabulary.md) records technical meanings. It
does not prohibit other meanings when the context makes them clear.

`scripts/check-writing.py` offers optional wording suggestions. It runs PolyFun's writing checker
at the pinned PolyFun revision. It does not establish clarity, accuracy or STE conformance. The Writing workflow runs it on the changed prose and the description
of a pull request, and reports its suggestions as warnings only. GitHub does not run the workflow
while the pull request has merge conflicts.

## Module Scopes

All active Lean libraries and tests use the module system. Put ordinary declarations in a
`public section` and tactic/elaborator declarations in a `public meta section`. Existing source
files generally use `@[expose] public section` to preserve pre-migration definitional equality;
new files use plain `public section` and expose individual definitions with `@[expose]` when
unfolding is part of their intended public API. CI limits broad exposure per library; see the
[module-system guide](docs/agents/module-system.md#validation-and-coordinated-rollout) for the
exposure check and baseline workflow.
Executable and runtime implementation modules should use opaque `public section` when callers do
not need to unfold their definitions.

Use `public import` for a dependency that downstream importers should receive transitively,
`public meta import` for exported compile-time dependencies, and plain `import` for a private
implementation dependency. `import all` is appropriate in a proof module that deliberately needs
an imported module's private implementation. Do not use the transitional
`backward.privateInPublic` or `backward.proofsInPublic` options.

Cross-package `import all PolyFun.…` is forbidden: add a public PolyFun law or API instead. See
[`docs/agents/module-system.md`](docs/agents/module-system.md) for the visibility decision tree and
the long-term VCVio/PolyFun boundary.

`LatticeCryptoTest.lean` is intentionally curated rather than generated because its executable
modules define colliding root-level `main` declarations. For the same reason, `HashSigTest` has no
generated root umbrella; build its named executables and modules directly.

### Section Headers Within A File

Use Mathlib-style doc-comment section headers, **not** ASCII banners.

For an inline section break inside a Lean file, use a one-line docstring header that doc-gen will render in the generated documentation:

```lean
/-! ## Section title -/
```

Or, for a section with its own paragraph of explanation:

```lean
/-!
## Section title

Optional paragraph describing what the section contains.
-/
```

Do **not** use ASCII banners such as:

```lean
-- ============================================================================
-- § Section title
-- ============================================================================
```

ASCII banners are visually loud, do not appear in the generated documentation, and make the file feel partitioned in a way that the type system does not enforce. Prefer the `/-!` form, which both reads as natural prose and surfaces in `doc-gen4` output. If a section is large enough to warrant its own banner, it is usually large enough to warrant its own `namespace` or its own file.

## Toolchain And Dependency Bumps

The toolchain and Mathlib move together, and the other pins follow them. The order that keeps
`lake update` idempotent (see the comment above the PolyFun `require` in `lakefile.lean`):

1. `lean-toolchain`, then the Mathlib tag in `lakefile.lean`.
2. The `cslib` and `PolyFun` revisions, each to a commit built against that Mathlib. Program
   logic uses the pinned Lean core WP interface through PolyFun.
3. `lake update --keep-toolchain`, then `lake exe cache get`.
4. `./scripts/validate.sh --lint --test --axioms`; fix what the new toolchain flags rather than
   silencing it (`docs/agents/gotchas.md` §23). The axiom sweep stays at zero debt, so a new
   `sorry` or non-standard axiom is a breakage to fix, not a baseline change.
5. Re-verify the upstream-alignment ledger (`docs/reading/upstream-alignment.md`): every row is
   checked against the newly pinned trees, never diffed against the previous ledger.
6. Update the version mentions in `AGENTS.md` (*Building*) and `docs/agents/gotchas.md` §26.
7. Set the toolchain and the Lean commit at the end of
   `docs/design/slh-dsa-reuse-evidence/r0b/bindings.json`. `lake test` re-checks the SLH-DSA
   contracts and compares the running compiler with these two fields. Leave every other field as
   it is: they record reviewed sources and expected data.
8. Bring the VCVioFoxglove lockfile into agreement with the new pins (see
   *Nested Package Lockfiles* below).

Two places depend on core internals that carry no stability promise. Program logic uses
`Lean.Meta.Sym` (see the *SymM Stability Note* in `docs/agents/program-logic.md`).
`LatticeCrypto/Ring/NTTLoop.lean` imports `Init.Internal.Order.While` for
`Lean.Loop.forIn_eq_of_monadTail`, and the private `rfl` lemmas `butterflyNTT_loops` /
`butterflyInvNTT_loops` (`LatticeCrypto/Falcon/Concrete/NTT.lean`) and `loopNTT_loops` /
`loopInvNTT_loops` (`LatticeCrypto/MLDSA/Concrete/NTT.lean`) match the current `while`
desugaring against its loop bodies. The private lemmas `nttLayer_eq` / `invNttLayer_eq` /
`loopNTT_layers` / `loopInvNTT_layers` (`LatticeCrypto/MLKEM/Concrete/NTT.lean`) likewise match the
current `for`-over-range desugaring through `forIn_range_pure`, as do `fpolyFFT_eq` /
`fpolyIFFT_eq` / `fpolySetSmall_eq` (`Extern/Falcon/FFTLoops.lean`). A change to either fails the
build in those files rather than weakening a statement; repair the loop lemmas there.

### Nested Package Lockfiles

`VCVioFrontier/` and `VCVioFoxglove/` are optional nested packages with their own lockfiles. The
root package must not depend on them. `VCVioFrontier/scripts/check-pins.py --root-only` fails if
the root `lakefile.lean` names a Frontier package, Foxglove or iris-lean. It also fails if the
root `lake-manifest.json` resolves one of them. The source import check cannot detect such a
dependency, so this guard runs on every PR.

VCVioFrontier follows PolyFunFrontier's toolchain and pins, not the root's; its
`VCVioFrontier/scripts/check-pins.py` checks them, and `--sync-from` updates them from a PolyFun
commit.

VCVioFoxglove requires VCVio by path, so it uses the root toolchain and resolves every package in
the root lockfile. `VCVioFoxglove/scripts/check-pins.py` requires three agreements:

- `VCVioFoxglove/lean-toolchain` equals the root `lean-toolchain`.
- Each package in the root `lake-manifest.json` has the same source and revision in
  `VCVioFoxglove/lake-manifest.json`.
- The `foxglove` requirement in `VCVioFoxglove/lakefile.toml` is a full 40-character revision,
  and the nested lockfile records the same one.

To update, from `VCVioFoxglove/`:

1. To move Foxglove, edit the `foxglove` revision in `lakefile.toml` and run
   `lake update --keep-toolchain foxglove`. The revision must build on the root toolchain and
   Mathlib.
2. After a root pin changes, copy the root `lean-toolchain` if it changed and run
   `lake update --keep-toolchain <package>` for each changed package, for example
   `lake update --keep-toolchain PolyFun`. Name the packages: a bare `lake update` resolves
   every requirement again.
3. Run `uv run --no-project --python 3.12 python VCVioFoxglove/scripts/check-pins.py` (the path
   is from the repository root), then
   `lake exe cache get && lake build VCVioFoxglove VCVioFoxgloveExamples VCVioFoxgloveTest`.

The VCVioFoxglove workflow runs on every PR that changes the root `lakefile.lean`,
`lake-manifest.json` or `lean-toolchain`. No exemption applies to it. As *Pull Request Checks And
Merge Queue* says for every check, a failed run blocks enqueuing even if GitHub does not require
the check. A PR that changes core pins therefore updates the nested lockfile in the same PR. If
Foxglove does not build on the new pins, that PR also moves `foxglove` to a revision that does.
If no such Foxglove revision exists, do not merge the pin change without a maintainer's decision
recorded on the PR.

## Style Notes

- Keep imports at the top of the file.
- Follow Mathlib naming conventions where possible. See the [Mathlib naming guide](https://leanprover-community.github.io/contribute/naming.html) for the full set of rules. The capitalization rules in particular:
  - Terms of `Prop`s (e.g. proofs, theorem names) use `snake_case`.
  - `Prop`s and `Type`s (or `Sort`) (inductive types, structures, classes) are in `UpperCamelCase`.
  - Functions are named the same way as their return values (e.g. a function of type `A → B → C` is named as though it is a term of type `C`).
  - All other terms of `Type`s (basically anything else) are in `lowerCamelCase`.
- Respect the module layering documented in [`AGENTS.md`](AGENTS.md).
- Use `/-! ## Title -/` doc-headers, not ASCII banners, for inline section breaks (see *Documentation Expectations* above).

### Section Variables

Lean includes an instance-implicit section variable in every theorem whose statement mentions
the variables its type refers to, whether or not the proof uses it, and the `unusedSectionVars`
linter then demands an `omit [...] in` line. Definitions are unaffected: their unused variables are
pruned after elaboration. So a `variable` line carries an instance assumption only when the
theorems in its scope genuinely share it. An assumption a few declarations need goes on those
declarations; an assumption a contiguous block of declarations shares gets a `section` around that
block with its own `variable` line, reordering declarations when that keeps the file readable. An
assumption derivable from another in scope (`[Finite X]` beside `[SampleableType X]`, `[Fintype X]`
beside `[FinEnum X]`, `[Nonempty X]` beside `[Inhabited X]`) is not declared at all; the proof
derives it (`Fintype.ofFinite`, `SampleableType.finite`). `omit` is for the genuine exception in a
section, not for choreography: a file with more `omit` lines than `variable` binders needs its
sections rethought. Beyond the noise, omitted variables still take part in instance search while
a statement elaborates, and hypothesis changes to a definition ripple into the omit lists of every
file that mentions its types; see gotcha 31 in [`docs/agents/gotchas.md`](docs/agents/gotchas.md).

## Licensing

This project is licensed under Apache 2.0. By contributing, you agree that your contributions are licensed under the same terms.

### Copyright notices

Contributors keep the copyright in their contributions. VCVio does not ask for a copyright
assignment or a contributor license agreement. Each contribution is licensed to everyone under the
Apache License 2.0 (section 5 of the license). If your employer owns the copyright in your work,
make sure you may contribute it under these terms.

New files name their authors on the copyright line, as
[Attribution And File Headers](#attribution-and-file-headers) describes. Some files say
`Copyright (c) YEAR VCVio Contributors.` instead. "VCVio Contributors" means the people and
organizations who have contributed to VCVio, as recorded in the Git history of this repository
(commit authors and `Co-authored-by:` trailers). The phrase is a collective name for them, not a
legal entity. Keep such a header on routine edits.
