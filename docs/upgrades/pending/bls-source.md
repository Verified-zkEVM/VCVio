# BLS source-group adversary interface

BLS adversaries use `BLS.AGM.Group`, `BLS.AGM.Query`, and `BLS.AGM.Reply` in their
signatures. These specialize the source-group interface in `GroupModel.LinearFunctional`.

## Renamed declarations

For `BLS.AGM.groupInputs`, use `GroupModel.LinearFunctional.sourceInputs`.
In the same namespace, use `weightedInterfaceSpec M M G₁` for `BLS.AGM.rawSpec M G₁`,
`sourceOracle` for `BLS.AGM.oracle`, and `sourceForgery` for `BLS.AGM.forgery`.
Write `@GroupModel.LinearFunctional.sourceOracle M M G₁ G₂` for `@BLS.AGM.oracle M G₁ G₂`.
`BLS.AGM.Reply` is `SourceReply` with both of its type arguments set to `M`.

## Rewrite lemmas

Cite the shared lemmas in place of these:

| Old | New |
|---|---|
| `BLS.AGM.oracle_apply` | `sourceOracle_apply` |
| `BLS.AGM.groupInputs.eq_1`, `eq_2` | `sourceInputs.eq_1`, `eq_2` |
| `BLS.AGM.Group.eq_1`, `eq_2` | `SourceGroup.eq_1`, `eq_2` |
| `BLS.AGM.Reply.eq_1`, `eq_2` | `SourceReply.eq_1`, `eq_2` |

`BLS.AGM.Group` and `BLS.AGM.Reply` are now abbreviations, so they keep their names but not
their old equations. `BLS.AGM.Group.eq_1` now states `Group G₁ G₂ = SourceGroup G₁ G₂` and
`BLS.AGM.Reply.eq_1` states `Reply = SourceReply`. Neither has an `eq_2`. To compute with
`Group G₁ G₂ false` or `Reply (.inl (.inl n))`, unfold the abbreviation and use the `SourceGroup`
or `SourceReply` lemma.

## Instances

The shared family provides the algebraic instances, all in `GroupModel.LinearFunctional`:

| Old | New |
|---|---|
| `BLS.AGM.instAddMonoidGroup` | `instAddMonoidSourceGroup` |
| `BLS.AGM.instSMulGroup` | `instSMulSourceGroup` |
| `BLS.Generic.sourceAddCommMonoid` | `instAddCommMonoidSourceGroup` |
| `BLS.Generic.sourceModule` | `instModuleSourceGroup` |

Instance search finds them for `BLS.AGM.Group G₁ G₂ b`, so code that does not name the old
instances needs no change.
