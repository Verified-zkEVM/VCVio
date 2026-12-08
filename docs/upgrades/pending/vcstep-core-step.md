# `vcstep` as one step of core `vcgen`

`vcstep` applies one core `@[spec]` rule. A goal that one `vcstep` closed may take several: a bind
decomposes in one step and each half takes its own, and `modify`, `throw` and `tryCatch` unfold to
their primitive before its rule applies. `pvcgen` closes most such goals in one call.

Tag unary triples with `@[spec]` instead of `@[vcspec]`, which now accepts relational rules only.
A rule stated for the lower reading goes under `scoped[OracleComp.Lower]`.

Write the invariant of `vcstep inv I` in core's form, `fun pref suff s => …`.

The `as ⟨…⟩` clause now follows `vcstep rw` and its variants only. After `vcstep`,
`vcstep with thm`, `vcstep using cut` or `vcstep inv I`, name the introduced variables with
`intro` or `rename_i`. `vcstep?` plans probability equalities only.

The modules `VCVio.ProgramLogic.Tactics.Unary.Internals` (with `.Driver`, `.Steps` and `.Rules`)
and `VCVio.ProgramLogic.Tactics.Common.WpStepDispatch` are removed, with `wpStepRules` and
`runWpStepRules`. The probability-equality planner is in
`VCVio.ProgramLogic.Tactics.Unary.ProbEq`.
