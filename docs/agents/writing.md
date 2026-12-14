# Writing Guide

This guide helps you write clear, precise, correct technical text. Its rules are advice. If a
passage is clear and correct, leave it alone, even if it does not follow a rule or the checker
reports it. Accuracy comes first, then clarity. An existing repository convention is not a reason
to keep unclear writing.

The [vocabulary](writing-vocabulary.md) records technical meanings and wording to avoid.
[CONTRIBUTING.md](../../CONTRIBUTING.md#writing) gives the contribution requirements.
The [writing workflow](write-technical-prose.md) describes how to draft and revise text.

## Scope

Apply this guide when you add or revise documentation, Lean comments and docstrings, commit
messages, pull request (PR) and issue descriptions, and review comments. Read the surrounding text
for context. Correct related defects that affect the passage, but keep unrelated rewrites in a
separate change.

Keep formulas, identifiers, notation, commands, source quotations, official titles, generated
output, and license terms accurate. Do not rewrite them to satisfy a prose rule. These exclusions
do not cover explanations that an author puts in quotation marks. Headings and table labels can be
fragments, but they must use clear and consistent terms.

The checker cannot tell a source quotation from an author's text in quotation marks. It skips all
text in straight or curly double quotation marks and checks block quotes. Ignore its suggestions
on a source quotation, and review quoted explanations yourself.

## How to use STE

The guide draws on ASD-STE100 Simplified Technical English (STE), Issue 9, and adapts it freely
for VCVio. It claims no STE conformance and does not reproduce or check the official dictionary.
Consult [ASD's official Issue 9](https://www.asd-ste100.org/assets/files/ASD-STE100_ISSUE9.pdf)
when a source rule or dictionary entry matters. Use the project vocabulary to clarify technical
meanings, not to decide which English words are permitted.

Technical accuracy takes priority. A stylistic rule can conflict with a term or language pattern
that is standard in cryptography research and engineering, computer science, or mathematics.
In that case, keep the standard form and apply the rest of the advice to the sentence.
A wording that is only a habit in this repository is not a standard form.

## Text types

Choose a text type from its purpose, not from its Markdown marker:

| Type | Purpose | Examples | Suggested sentence length |
|---|---|---|---|
| Procedural | Tell a reader how to do a task | Build instructions, validation steps, contributor tasks | 20 words |
| Descriptive | Explain a result, concept, or observation | Proof explanations, docstrings, PR explanations | 30 words |

A numbered list can describe results. A paragraph can contain an instruction. Use these lengths as
prompts to review a sentence, not targets that require a rewrite. STE suggests 25 words for
descriptive text. VCVio uses 30, so that the checker reports fewer sentences that are only
slightly long. Keep commands distinct from explanations and warnings.

## Rules

The identifiers below are VCVio labels. STE references identify a source principle, not exact
equivalence to a source rule. All the rules below are advice. A checker suggestion alone does
not require an edit. Contribution requirements remain in CONTRIBUTING.md.

### Words

- **W1.** Prefer a common, simple word with the intended meaning.
  Use an established technical term when the subject requires it. Rephrase if a replacement would
  change the meaning. (STE 1.1 to 1.4, 9.1, 9.2)
- **W2.** Use technical terms with their stated meanings and grammatical roles. Qualify a term
  when the passage could support more than one meaning. (STE 1.5 to 1.13)
- **W3.** Use one term for one concept within a passage. Do not rotate synonyms for variety.
  Introduce a different technical meaning before you use it. (STE 1.11, 9.4)
- **W4.** Limit a multi-word noun to three words. Split a dense noun group with
  words such as "of", "for", or "on". Preserve established terms under W5. (STE 2.1, 2.2)
- **W5.** Introduce a longer technical noun in full. Then use a clear shorter name, a defined
  abbreviation, or suitable hyphenation. Do not invent an abbreviation only to shorten the text.
  (STE 2.2)
- **W6.** Replace phrasal verbs with a direct verb when the replacement preserves the meaning.
  For example, write "find" rather than "figure out". (STE 9.3)
- **W7.** Write English words instead of Latin abbreviations in prose. For example, write
  "for example" instead of "e.g.". Preserve official titles and source quotations. (STE GR-6)
- **W8.** Prefer Oxford spelling in prose: British spelling with "-ize" endings, such as "behaviour",
  "optimization", and "analyse". American spelling is also correct. Keep one spelling within a
  file. Preserve official names, identifiers, and quotations with a different spelling. Lean
  declaration names follow the American spelling of Mathlib. (STE 1.14, 9.4)
- **W9.** Use gender-neutral language when gender is not relevant. Use "they" for a person whose
  pronouns you do not know. (STE GR-7)

### Verbs

- **V1.** Prefer simple tenses, the imperative, and the infinitive. Avoid complex verb forms
  when a simpler construction gives the same information. Preserve time and uncertainty:
  "the build may have failed" does not mean "the build failed". (STE 3.1 to 3.4, VCVio
  adaptation)
- **V2.** Use the active voice. Name the person, tool, protocol participant, adversary, oracle, or
  mathematical object that does the action. Make clear who or what does each action.
  Do not invent an actor. (STE 3.6)
- **V3.** Use the passive voice in descriptive text only when the actor is unknown. A participle
  can describe a state without forming a passive construction: "the query count is bounded".
  (STE 3.3, 3.6)
- **V4.** Express an action with a verb rather than an abstract noun phrase. Write
  "the reduction queries the oracle", not "the reduction performs a query to the oracle".
  (STE 3.7)
- **V5.** Use "that" after "prove", "show", "assume", or "make sure" when it separates a claim
  from the preceding verb. Do not add it before an object: "prove the theorem". (STE GR-1)

### Sentences

- **S1.** Review sentences longer than the suggested length for their text type. If a split makes
  the sentence clearer, split at a logical boundary and keep its conditions and qualifications.
  The [word-count conventions](#word-count) explain the checker's estimates. (STE 5.1, 6.3)
- **S2.** Give a sentence one topic. Give a work step one instruction, except for actions that
  must occur together. (STE 4.1, 5.2)
- **S3.** Put a condition before an instruction when the reader needs it before acting.
  For example, "If the build fails, read the log." (STE 5.4)
- **S4.** Use the imperative for work steps. Distinguish an instruction from a requirement or a
  description. Preserve the force of "must", "may", and "can" when you revise a requirement.
  (STE 5.3, VCVio adaptation)
- **S5.** Keep the articles, subjects, and verbs that a sentence needs. Do not use contractions
  to shorten prose. (STE 4.2, 4.5)
- **S6.** Connect related sentences so the reader can follow the argument. State the connection
  rather than expecting punctuation alone to express it. (STE 4.4)
- **S7.** Give each pronoun a clear antecedent. After "this" or "these", name the object when
  the reference could be ambiguous. (STE GR-3, GR-4)
- **S8.** Put instructions in the procedure, not inside a note. Readers can skip notes. Use them
  for supporting information. (STE 5.5)

### Paragraphs and lists

- **P1.** Give each paragraph one topic. Introduce that topic before its details. (STE 6.4, 6.5)
- **P2.** Keep a paragraph to six sentences or fewer. Split it where the subject or purpose
  changes. (STE 6.6)
- **P3.** Introduce information gradually. Define unfamiliar terms and notation before using
  them in an explanation. (STE 6.1)
- **L1.** Use a vertical list when it makes steps, cases, or conditions easier to distinguish.
  A short series does not always need a list. (STE 4.3)
- **L2.** Introduce a list with a clear purpose and a colon. Each item must connect to that
  introduction. Items can complete the introductory sentence or be complete sentences. (STE 4.3)
- **L3.** Keep the grammatical form and punctuation consistent within a list. Start prose items
  with a capital letter. Preserve the case of identifiers. (STE 4.3, VCVio formatting convention)
- **L4.** Number work steps when their order matters. Do not imply an order for independent
  facts. (STE 5.2)

### Punctuation and emphasis

- **U1.** Replace a prose semicolon with an appropriate sentence boundary or conjunction.
  Do not change code punctuation. (STE 8.1)
- **U2.** Avoid a dash between clauses. State the relationship in words or use two sentences.
  A dash can separate a term from its description. This convention does not restrict mathematical
  notation. (VCVio)
- **U3.** Use hyphens to group related words when that grouping makes the term clearer.
  Preserve the conventional spelling of an established technical term. (STE 8.2)
- **U4.** Use parentheses for references, identifiers, abbreviations, explanations, or alternatives.
  (STE 8.3) Keep information needed for an instruction in the instruction itself.
  The instruction-placement requirement is a VCVio adaptation.
- **U5.** Use emphasis for a term, label, warning, or specific requirement. Avoid emphasis across
  an entire paragraph. (VCVio)

### Word count

STE 8.4 to 8.7 defines word counting. Each of these elements counts as one word:

- A number, or a number with its unit.
- An abbreviation or an alphanumeric identifier.
- Quoted text, a title, or a label.
- A formula, which STE treats as quoted text.
- A proper name.
- A hyphenated group.

Do not add hyphens or quotation marks to hide a long sentence.

Text in parentheses counts as one word in the enclosing sentence. Check the parenthetical text
separately for sentence length. A list introduction ends at its colon for word counting. Each list
item counts separately.

STE counts formulas as quoted text. VCVio treats a code span as quoted text in code font.
Thus a Lean expression, command or citation key in a code span counts as one word.

VCVio also counts a URL or a citation key outside a code span as one word.
This last convention is a technical-text adaptation. Ordinary link text keeps its words.
The checker approximates these conventions. Review the actual sentence when its count is doubtful.

### Claims and source evidence

This advice helps you write claims that agree with their sources and evidence. Contribution
requirements remain in CONTRIBUTING.md:

- **C1.** State only what the code or recorded evidence establishes. Identify admissions,
  conditional results, and checks that you did not run.
- **C2.** Preserve the strength of a claim. Keep hypotheses, quantifiers, negations, error bounds,
  and qualifications. Do not turn a possible result into an established one.
- **C3.** Describe the present library in its reference documentation and docstrings. Change
  history belongs in commit messages, PR descriptions, and records such as the design notes in
  `docs/design/` and `docs/reading/`.
- **C4.** Replace internal session notes and temporary planning codes with accessible explanations
  or maintained references. A reader of the merged tree must be able to find the cited source.
- **C5.** Replace unsupported quality claims with a fact or evidence. Words such as "robust" or
  "comprehensive" do not supply that evidence.
- **C6.** Give an argument or a precise reference instead of calling a result "obvious" or
  "trivial". Established technical names such as "trivial group" remain permitted.
- **C7.** Remove repetition that adds no useful context. Repeat a condition when the reader
  needs it at the point of use.
- **C8.** Make the source of each mathematical or cryptographic claim traceable. Use the
  [documentation conventions](../../CONTRIBUTING.md#documentation-expectations) rather than
  inventing a second citation policy here.
- **C9.** Give the scope of a security claim: the security notion, the model, the assumptions,
  the resource budgets, and the bound. Name the reduction, simulator, or extractor that the
  theorem uses. "The scheme is EUF-CMA secure" alone does not say which bound holds in which model.
  The [reduction rule](crypto.md#name-the-reduction-in-the-theorem-statement) explains why an
  existential statement is not sufficient.

### Mathematical and cryptographic conventions

"Let", "fix", "suppose" and conventional forms such as "Assuming P, ..." or "Writing f = ..." can
introduce mathematical notation or assumptions. They do not issue a work step. Keep these forms
when they are clear. "We" can refer to the author and reader in an argument. A state such as
"the scheme is perfectly hiding" is not an instruction or a passive action.

STE permits one word as a technical noun and a technical verb when each use meets the rules for
its category (STE 1.5, 1.7, 1.12, 1.13). Examples are "a query" and "query an oracle", and "a
sample" and "sample a key". Record the noun and the verb uses separately in the vocabulary. Qualify
words such as "instance", "kernel", "module", and "proof" when their meaning changes between
mathematics, cryptography, and Lean.

Security proofs use standard patterns that this guide keeps. Examples are "the adversary wins",
"the reduction runs the adversary", "game hop", "up to a negligible term", and "with probability
at most". A hybrid can be named "Game 1" or `game1`. Keep a security notion such as IND-CPA in its
standard spelling.

## Examples

These examples quote or adapt VCVio prose, and some illustrate a rule with new text.
Some are parts of longer sentences. They show when to revise a passage and when to keep it:

| Before | After | Reason |
|---|---|---|
| "Thanks for contributing." | Contribute a definition, proof, test, example, or documentation change. | State the useful action (C5). |
| "Resolve failed and cancelled runs; a successful duplicate does not clear a cancelled run." | Resolve each failed or cancelled run. A successful duplicate run does not clear a cancelled run. | Replace the semicolon with a sentence boundary (U1). |
| "Commented-out code is legacy — follow only uncommented code." | Follow only uncommented code. Commented-out code is legacy. | Remove the dash between clauses and put the instruction first (U2). |
| "Terms of `Prop`s (e.g. proofs, theorem names) use `snake_case`." | Terms of a `Prop`, for example proofs and theorem names, use `snake_case`. | Write the English words (W7). |
| "Hash queries are answered by the lazily sampled random oracle." | The lazily sampled random oracle answers hash queries. | The actor is known, so use the active voice (V2). |
| "Every `OracleComp spec` computation is lossless under `[OracleSpec.AnswerMeasure spec]`." | Keep as written. | The sentence is short, active, and uses technical terms with their stated meanings. |
| "The Pedersen commitment scheme is perfectly hiding." | Keep as written. | "Hiding" names a security property. It is not a progressive verb form. |

Use the [writing workflow](write-technical-prose.md) to compare a mathematical rewrite with
its source. A shorter sentence is not an improvement if it changes the statement.
