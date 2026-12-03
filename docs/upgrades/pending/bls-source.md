BLS algebraic adversaries now use the names in `GroupModel.LinearFunctional`.
Replace `BLS.AGM.Group`, `groupInputs`, `Query M`, and `Reply` with
`SourceGroup`, `sourceInputs`, `SourceQuery M M`, and `SourceReply`.
Use `weightedInterfaceSpec M M G₁` for `BLS.AGM.rawSpec M G₁`,
`sourceOracle` for `BLS.AGM.oracle`, and `sourceForgery` for `BLS.AGM.forgery`.
The shared family provides the additive and module instances formerly supplied by BLS,
including `BLS.Generic.sourceAddCommMonoid` and `BLS.Generic.sourceModule`.
