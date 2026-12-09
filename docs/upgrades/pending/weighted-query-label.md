In `GroupModel.LinearFunctional`, `indexedWeightedOracle`, the extraction program, the table
handler, and their cover and interpretation lemmas now take `hashRep : I → R → V`.
Pass `fun _ => hashRep` to preserve a representation that ignores the query label.

Use `OOPS.polynomialHash` for `OOPS.hash` and `OOPS.Admissible` for `OOPS.admissible`.
