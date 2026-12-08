# Synchronized-signature experiment result

`SyncSignatureAlg.ExperimentResult PK E M S` is now an abbreviation of
`PK × Forgery E M S × History E M S`. Its name and type are unchanged, and `simp`, `rw` and
instance search see through it. They unfold `ExperimentResult` but not `Forgery` or `History`.
An instance declared on `ExperimentResult PK E M S` now also applies to the product type. If it
conflicts with an instance on the product, bind it locally with `letI`. A proof that closed a goal
with `rfl` after `simp only` can now fail with "No goals to be solved": delete the `rfl`.
