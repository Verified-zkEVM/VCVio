# SHAKE-128s structural collisions record an available parent

The structural-collision bridges of the SHAKE-128s quantum classification now conclude
`CollisionToDeviating.AvailableDeviatingCollision publicSeed cells result`: a
`StructuralTerm.DeviatingCollision` whose parent is available at the empty signing ledger.
`AvailableDeviatingCollision.deviatingCollision` forgets the availability and recovers the
previous conclusion.

In the namespaces `SLHDSA.SHAKE128s.CollisionToDeviating`, `ForsCharge`, `ForsLeafCharge`,
`MerkleCharge`, `WotsCharge` and `ForsDispatch`, rename `deviatingCollision_of_<case>` to
`availableDeviatingCollision_of_<case>` for these cases:

- `CollisionToDeviating`: `pair`, `pathCollision`, `single_child`, `array`;
- `ForsCharge`: `compressionCollision`, `compressionCollision_canonical`;
- `ForsLeafCharge`: `leafCollision`, `leafCollision_canonical`;
- `MerkleCharge`: `pathCollision_canonical`, `pathBranch`;
- `WotsCharge`: `chainCollision`, `compressionCollision`, `chainCollision_canonical_at`,
  `chainBranch`, `compressionCollision_canonical`;
- `ForsDispatch`: `pathCollision_canonical`, `pathBranch`, `forsCollision`.

The premises change as follows:

- `CollisionToDeviating.availableDeviatingCollision_of_{pair,pathCollision,single_child,array}`,
  `ForsCharge.availableDeviatingCollision_of_compressionCollision`,
  `ForsLeafCharge.availableDeviatingCollision_of_leafCollision` and
  `WotsCharge.availableDeviatingCollision_of_{chainCollision,compressionCollision}` take a last
  argument `havailable : CanonicalAvailability.available cells [] (.structural parent)`. For a
  Merkle, FORS or WOTS public-key node, `CollisionToDeviating.available_nil_of_alwaysAvailable`
  supplies it.
- `WotsCharge.availableDeviatingCollision_of_chainCollision_canonical_at` and
  `WotsCharge.availableDeviatingCollision_of_chainBranch` take a last argument `hreleased`: the
  position the key's signature releases (`CanonicalAvailability.revealedOf`) is at most one past
  the collision position.
- The other `_canonical`, `pathBranch` and `forsCollision` cases keep their premises.

In `SLHDSA.SHAKE128s.FaultCharge`, a collision below the released WOTS digit is a read of an
undisclosed chain value, `FaultCharge.EarlyChainRead reach publicSeed cells`. Each fault lemma
takes a predicate `reach : Bytes → Prop` on the inputs the verifier reads and gains that
disjunct:

- `deviatingCollision_of_layerCollision` becomes
  `availableDeviatingCollision_or_earlyChainRead_of_layerCollision`. It takes `reach` after
  `xsig` and a premise `hreach` that every probe of the layer's public-key recomputation
  satisfies `reach`.
- `deviatingCollision_or_residue_of_fault` becomes
  `availableDeviatingCollision_or_earlyChainRead_or_residue_of_fault`, and
  `deviatingCollision_or_residue_of_top_fault` becomes
  `availableDeviatingCollision_or_earlyChainRead_or_residue_of_top_fault`. Each takes `reach`
  after `cache`, and the cached-probe premise `cache probe ≠ none` becomes
  `cache probe ≠ none ∧ reach probe`.

`SLHDSA.SHAKE128s.CanonicalSplit.cases_of_accepted` keeps its name and premises. Its first
disjunct is `CollisionToDeviating.AvailableDeviatingCollision pk.seed (value H seed pk.seed)
result`, and it gains a second disjunct
`FaultCharge.EarlyChainRead (QueriesUnder cache (Scheme.verify (m := OracleComp HashSpec) pk
request wire)) pk.seed (value H seed pk.seed)`. A caller that handles the old first disjunct `h` writes
`h.deviatingCollision` and adds a case for the early chain read.

For example, replace `deviatingCollision_of_pair publicSeed cells parent left right a b hchildren
hdistinct hne result output hentry hvalue` with

```lean
(availableDeviatingCollision_of_pair publicSeed cells parent left right a b hchildren hdistinct
  hne result output hentry hvalue havailable).deviatingCollision
```
