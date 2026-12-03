BLS adversaries use `BLS.AGM.Group`, `BLS.AGM.Query`, and `BLS.AGM.Reply` in their
signatures. These specialize the source-group interface in `GroupModel.LinearFunctional`.

For `BLS.AGM.groupInputs`, use `GroupModel.LinearFunctional.sourceInputs`.
In the same shared namespace, use `weightedInterfaceSpec M M G₁` for `BLS.AGM.rawSpec M G₁`,
`sourceOracle` for `BLS.AGM.oracle`, and `sourceForgery` for `BLS.AGM.forgery`.
The shared family provides the algebraic instances, including the former
`BLS.Generic.sourceAddCommMonoid` and `BLS.Generic.sourceModule` instances.
