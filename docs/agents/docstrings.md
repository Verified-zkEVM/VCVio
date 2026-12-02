# Docstring Guide

This guide says what a module docstring and a declaration docstring in VCVio contain, and how to
keep them true as the code changes.
[CONTRIBUTING.md](../../CONTRIBUTING.md#documentation-expectations) gives the requirements. The [writing guide](writing.md) gives advice on the prose itself.

## Module docstrings

Follow the Mathlib layout. Each item after the title is present only when it has content:

1. `# Title`: a noun phrase for the topic.
2. An opening of a few sentences: what the file defines, what each main object means, and what a
   user needs it for. Say what things mean before saying how they are built.
3. `## Main definitions` and `## Main statements`: one bullet per main declaration, with its full
   namespaced name in backticks and a few words on what it is or says. List the declarations a
   reader of a security proof looks for, not every lemma.
4. `## Implementation notes`: design choices a reader needs, such as why a definition is
   `@[reducible]` or why a lemma is not `@[simp]`.
5. `## References`: the papers or standards the file follows, with title and venue or ePrint
   number.

Use these heading names and no others for these roles. Tactic files use `## Tactics`, with one
bullet per tactic and the goals it handles.

Choose the amount by the kind of file:

| Kind | Example | Module docstring |
|---|---|---|
| API file: defines a concept, handler, game, primitive or headline theorem | `VCVio/OracleComp/OracleComp.lean` | The full layout |
| Lemma file: lemmas about definitions made elsewhere | `VCVio/OracleComp/Support.lean` | Title, an opening that names the definitions, and a short `## Main statements` when a few results stand out |
| Umbrella file: imports only | `VCVio.lean` | Bare, as CONTRIBUTING.md requires |

A module docstring describes its own file. To mention a definition in another file, name it and
link to it in words ("`simulateQ`, defined in `VCVio/OracleComp/SimSemantics/SimulateQ.lean`");
do not describe it as if it were here.

For a law that PolyFun proves and VCVio uses, state the general law and its hypotheses at the
PolyFun declaration, and give the concrete use in the VCVio docstring.

## Declaration docstrings

Give every main definition a docstring of one to six lines. It says:

- what the definition computes or represents;
- what state or data it carries, for a handler, a structure or a game;
- how to run or use it;
- what it is for in a proof, when that is not clear from the above;
- why a caller would choose it over the obvious alternative, when there is a reason. For example,
  a redirecting handler exists for a fixed-table game hop, and a sampler enumerates embeddings
  itself because Mathlib's `Function.Embedding.fintype` is noncomputable.

For a main theorem, state in words what the statement means, with its hypotheses. Do not
restate the Lean term symbol by symbol.

Some kinds of declaration need specific content:

- **Handler.** Say what one query does and what state or log it adds. A transformer such as
  `QueryImpl.withCaching` acts on any handler `so`. An oracle such as
  `OracleSpec.cachingOracle` is the transformer applied to `QueryImpl.id'`. Say which of the two
  the declaration is.
- **Security game or assumption.** Say what the game samples, what the adversary receives, what
  it must output, and when it wins. Give the advantage as the code computes it. For example,
  `MeasureTheory.Measure.boolBias` is `|Pr[true] - Pr[false]|`, which is twice the textbook
  `|Pr[b' = b] - 1/2|` for a guessing game.
- **Bound or budget.** Say what is counted: every query, distinct queries, or queries of one
  kind. "At most `q` queries" is not the same claim as "at most `q` fresh queries".
- **Distribution.** Say which semantics gives the probabilities: a handler run with `simulateQ`,
  or an answer distribution such as `OracleSpec.UniformAnswerMeasure.coinSpec`.

## Keep docstrings true

A docstring usually becomes wrong when the code changes and the text does not. These rules
prevent the common cases:

1. **Change the text with the code.** When you rename a declaration, change a statement, add a
   hypothesis or change an attribute, update the docstrings and Main lists that mention it in
   the same commit. Search the comments as well as the code for the old name.
2. **Name only declarations that exist.** Write the full namespaced name in backticks, so that a
   reader can search for it and a checker can resolve it. A Main-list entry names a declaration
   in the same file.
3. **Write only what the code shows.** State an attribute, a typeclass or an instance only if the
   code has it. If you are not sure that a sentence is true, check the code or leave the sentence
   out. When two readings of a sentence both sound plausible, write the smallest Lean example that
   separates them, and state the result in one sentence. For example, in `WriterT ω Option` a
   failing call discards the charges logged before it, while `OptionT (WriterT ω Id)` keeps them.
   A name check does not catch errors of this kind.
4. **Describe the library as it is.** Do not write history or plans in a docstring: "now",
   "new", "legacy", "previously", "currently", "replaces", "planned". Do not list the callers of
   a declaration ("used by", "downstream"): the list goes stale and a search finds the callers.
   History belongs in commit messages and PR descriptions. The reason a caller would choose a
   definition is not history: keep it when you remove the history around it.
5. **Define project terms.** A word that a definition in the file introduces can appear after
   that definition. Replace any other project term with the plain statement it stands for.

## Examples

| Before | After | Reason |
|---|---|---|
| "Returns `true` for computations that don't query any oracles or fail, else `false`." (`OracleComp.isPure`) | "Returns `true` when the computation is `pure x`, and `false` when it starts with a query." | `OracleComp` has no failure. Rule 3. |
| "Any lawful lift of `OracleQuery spec` into `m` gives query capability in `m`." | "Any lift of `OracleQuery spec` into `m` gives query capability in `m`." | The instance assumes no lawfulness. Rule 3. |
| "This is the explicit abstraction boundary for generic PolyFun constructions; downstream semantics should use this function." | "Generic PolyFun constructions enter `OracleComp` through this function." | Plain statement, no reference to callers. Rules 4 and 5. |
