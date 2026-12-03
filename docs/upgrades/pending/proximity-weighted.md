Import `VCVio.CryptoFoundations.GroupModel.LinearFunctional.WeightedLabels` for chronological
weighted execution. In `GroupModel.LinearFunctional`, use `weightedLabelOracle`,
`weightedLabelTargetProgram`, `weightedValue`, and their table and linearity lemmas in place
of the corresponding Proximity-specific definitions. The reply log has type `List (I ⊕ M)`.
Use `Proximity.AGM.rawSpec F Slot G₁ dimension` in Proximity programs. In a scheme-independent
lemma, use `weightedInterfaceSpec I M G`. The cover and scalar-table lemmas for the public
handler and final target are now named after `weightedLabelOracle` and
`weightedLabelTargetProgram` in `GroupModel.LinearFunctional`. Its
`indexedWeightedExtractionProgram_evalDistEq_labelTable` gives the joint extraction law.

For a representation that ignores the label, use `indexedWeightedExtractionProgram` with
`fun _ => sign`, `fun _ => hashRep`, and `fun _ => signRep`. The indexed oracle, table and
cover lemmas take the same callbacks. Import `IndexedWeightedExecution` in the same module
namespace for the indexed API. Use `Proximity.Admissible` for the slot-use predicate. Omit
the final bijectivity argument from `Proximity.affineCollisionProbability_eq`.
