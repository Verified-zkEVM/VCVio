# Synchronized-signature experiment result

`SyncSignatureAlg.ExperimentResult PK E M S` is now an abbreviation of
`PK × Forgery E M S × History E M S`. Its name and type are unchanged, and `simp`, `rw` and
instance search see through it, so an instance for `ExperimentResult PK E M S` also applies to that
product type. A proof that closed a goal with `rfl` after `simp only` can now fail with "No goals
to be solved": delete the `rfl`.
