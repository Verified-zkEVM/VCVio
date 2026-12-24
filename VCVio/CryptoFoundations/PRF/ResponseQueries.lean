/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.PRF.QuerySimulation

/-!
# Querying a PRF for a list of projected responses

A PRF here returns a full response at each input: a value of some type `S`, often a tuple, from
which a caller reads only the part it needs through a projection `project : S → R`.
`responseQueries project n input` queries the function at `input 0, …, input (n - 1)` and returns
the list of projected responses.

The ideal PRF handler caches the full response, not the projected one. If two calls read different
parts of the response at the same input, the second call reuses the cached response, so both parts
come from the same random value, as they would under a real PRF. A cache that stored only one
projected part could not answer the second call consistently.

The lemmas give the query count of `responseQueries` (`isTotalQueryBound_responseQueries`), its
result under a real key (`simulateQ_prfRealQueryImpl_responseQueries`), its distribution at distinct
inputs that are not yet cached (`run'_simulateQ_prfIdealQueryImpl_responseQueries_of_fresh`), and
the inputs it never queries (`allQueriesSatisfy_responseQueries`).

`responseQueriesOfEquiv e project input` takes an equivalence `e : ι ≃ Fin n`, queries the function
at `input i` for every index `i` of `ι` in the order of `e.symm`, and returns the projected
responses as a function of the index. It is `responseQueries` up to the reindexing `e`
(`responseQueries_eq_map_responseQueriesOfEquiv`), and its four lemmas, with the suffix
`responseQueriesOfEquiv`, follow from the four lemmas of `responseQueries` through that equation.
For a finite `ι`, the fresh ideal value is also stated as equality in distribution with
`Fintype.mPi` (`run'_simulateQ_prfIdealQueryImpl_responseQueriesOfEquiv_evalDistEq_mPi_of_fresh`),
through `Fin.mOfFn_evalDistEq_map_mPi`.

## References

- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055).
-/

public section
namespace PRFScheme
open OracleComp OracleSpec

/-- Query the function at `input 0, …, input (n - 1)` and project each response with `project`. -/
@[expose] def responseQueries {D S R : Type} (project : S → R) (n : ℕ) (input : Fin n → D) :
    OracleComp (PRFScheme.PRFOracleSpec D S) (List R) :=
  List.ofFn <$> Fin.mOfFn n (fun i => project <$> PRFScheme.functionQuery (input i))

/-- `responseQueries` makes at most `n` oracle queries. The bound counts one query per input,
including inputs whose responses a caller later ignores. -/
theorem isTotalQueryBound_responseQueries {D S R : Type} (project : S → R)
    (n : ℕ) (input : Fin n → D) :
    IsTotalQueryBound (responseQueries project n input) n := by
  unfold responseQueries
  apply (isQueryBound_map_iff _ _ _ _ _).mpr
  simpa only [Nat.mul_one, IsTotalQueryBound] using
    OracleComp.isTotalQueryBound_fin_mOfFn (fun i => project <$> PRFScheme.functionQuery (input i))
      (fun i => (isQueryBound_map_iff _ _ _ _ _).mpr (isTotalQueryBound_functionQuery (input i)))

/-- Under a real key, `responseQueries` returns the projected PRF values in input order. -/
theorem simulateQ_prfRealQueryImpl_responseQueries {D S R Key : Type}
    (prf : PRFScheme Key D S) (project : S → R) (n : ℕ)
    (input : Fin n → D) (key : Key) :
    simulateQ (prf.prfRealQueryImpl key) (responseQueries project n input) =
      pure (List.ofFn fun i => project (prf.eval key (input i))) := by
  unfold responseQueries
  rw [simulateQ_map]
  rw [simulateQ_fin_mOfFn_pure (g := fun i => project (prf.eval key (input i)))
    (hfg := fun i => by simp)]
  rfl

/-- At distinct inputs that are not yet cached, the ideal handler returns `n` independent
projections of uniform responses. -/
theorem run'_simulateQ_prfIdealQueryImpl_responseQueries_of_fresh {D S R : Type} [DecidableEq D]
    [SampleableType S] (project : S → R) (n : ℕ) (input : Fin n → D)
    (hinj : Function.Injective input) (cache : (D →ₒ S).QueryCache)
    (hfresh : ∀ i, cache (input i) = none) :
    (simulateQ (PRFScheme.prfIdealQueryImpl (D := D) (R := S))
      (responseQueries project n input)).run' cache =
      List.ofFn <$> Fin.mOfFn n (fun _ => project <$> ($ᵗ S)) := by
  unfold responseQueries
  simp only [← Fin.mOfFn_map]
  rw [simulateQ_map, simulateQ_map, StateT.run'_map', StateT.run'_map',
    run'_simulateQ_prfIdealQueryImpl_fin_mOfFn_of_fresh n input hinj cache hfresh]

/-- If no input equals `target`, then `responseQueries` never queries the function at `target`.
The predicate is the one `OracleComp.snd_apply_eq_of_mem_support_run_romImpl` takes, so under the
ideal handler a run leaves the cache entry at `target` unchanged. -/
theorem allQueriesSatisfy_responseQueries {D S R : Type} (project : S → R)
    (n : ℕ) (input : Fin n → D) (target : D) (hneq : ∀ i, input i ≠ target) :
    AllQueriesSatisfy (responseQueries project n input)
      (Sum.elim (fun _ => True) (· ≠ target)) := by
  unfold responseQueries
  rw [allQueriesSatisfy_def]
  apply (isQueryBound_map_iff _ _ _ _ _).mpr
  rw [← allQueriesSatisfy_def]
  apply OracleComp.allQueriesSatisfy_fin_mOfFn
  intro i
  rw [allQueriesSatisfy_def]
  apply (isQueryBound_map_iff _ _ _ _ _).mpr
  rw [← allQueriesSatisfy_def]
  unfold PRFScheme.functionQuery
  rw [allQueriesSatisfy_query_iff]
  exact hneq i

/-- Query the function at `input i` for every index `i` of `ι`, project each response with
`project`, and return the projected responses as a function of the index. The queries run in the
order `e.symm 0, …, e.symm (n - 1)` of the reindexing equivalence `e : ι ≃ Fin n`. -/
@[expose] def responseQueriesOfEquiv {ι D S R : Type} {n : ℕ} (e : ι ≃ Fin n) (project : S → R)
    (input : ι → D) : OracleComp (PRFScheme.PRFOracleSpec D S) (ι → R) :=
  (fun f i => f (e i)) <$>
    Fin.mOfFn n (fun k => project <$> PRFScheme.functionQuery (input (e.symm k)))

/-- `responseQueries` at the inputs `input (e.symm 0), …, input (e.symm (n - 1))` is
`responseQueriesOfEquiv e project input` with its result read back in that order as a list. -/
theorem responseQueries_eq_map_responseQueriesOfEquiv {ι D S R : Type} {n : ℕ} (e : ι ≃ Fin n)
    (project : S → R) (input : ι → D) :
    responseQueries project n (input ∘ e.symm) =
      (fun f => List.ofFn (f ∘ e.symm)) <$> responseQueriesOfEquiv e project input := by
  have hcomp : ((fun f : ι → R => List.ofFn (f ∘ e.symm)) ∘
      fun (f : Fin n → R) (i : ι) => f (e i)) = List.ofFn := by
    funext f
    simp only [Function.comp_def, Equiv.apply_symm_apply]
  unfold responseQueriesOfEquiv responseQueries
  rw [← comp_map, hcomp]
  rfl

/-- Reading a function on `ι` as the list of its values in the order of `e.symm` loses nothing:
two computations whose results give the same lists are equal. -/
private theorem eq_of_map_ofFn_comp_symm_eq {m : Type → Type*} [Functor m] [LawfulFunctor m]
    {ι R : Type} {n : ℕ} (e : ι ≃ Fin n) (c : ι → R) {x y : m (ι → R)}
    (hxy : (fun f => List.ofFn (f ∘ e.symm)) <$> x = (fun f => List.ofFn (f ∘ e.symm)) <$> y) :
    x = y := by
  have hcomp : ((fun (l : List R) (i : ι) => l.getD (e i) (c i)) ∘
      fun f : ι → R => List.ofFn (f ∘ e.symm)) = id := by
    funext f i
    simp [List.getD_eq_getElem?_getD]
  have h := congrArg (fun z => (fun (l : List R) (i : ι) => l.getD (e i) (c i)) <$> z) hxy
  rw [← comp_map, ← comp_map, hcomp, id_map, id_map] at h
  exact h

/-- `responseQueriesOfEquiv e` makes at most `n` oracle queries, one per index, including indices
whose responses a caller later ignores. -/
theorem isTotalQueryBound_responseQueriesOfEquiv {ι D S R : Type} {n : ℕ} (e : ι ≃ Fin n)
    (project : S → R) (input : ι → D) :
    IsTotalQueryBound (responseQueriesOfEquiv e project input) n := by
  have h := isTotalQueryBound_responseQueries project n (input ∘ e.symm)
  rw [responseQueries_eq_map_responseQueriesOfEquiv] at h
  unfold IsTotalQueryBound at h ⊢
  exact (isQueryBound_map_iff _ _ _ _ _).mp h

/-- Under a real key, `responseQueriesOfEquiv` returns the projected PRF value at every index. -/
theorem simulateQ_prfRealQueryImpl_responseQueriesOfEquiv {ι D S R Key : Type} {n : ℕ}
    (e : ι ≃ Fin n) (prf : PRFScheme Key D S) (project : S → R) (input : ι → D) (key : Key) :
    simulateQ (prf.prfRealQueryImpl key) (responseQueriesOfEquiv e project input) =
      pure fun i => project (prf.eval key (input i)) := by
  have h := simulateQ_prfRealQueryImpl_responseQueries prf project n (input ∘ e.symm) key
  rw [responseQueries_eq_map_responseQueriesOfEquiv, simulateQ_map] at h
  refine eq_of_map_ofFn_comp_symm_eq e (fun i => project (prf.eval key (input i))) ?_
  rw [h, map_pure]
  rfl

/-- At distinct inputs that are not yet cached, the ideal handler returns `n` independent
projections of uniform responses, read as a function on `ι`: the value at index `i` is the
projection of the `e i`-th uniform response. -/
theorem run'_simulateQ_prfIdealQueryImpl_responseQueriesOfEquiv_of_fresh {ι D S R : Type} {n : ℕ}
    [DecidableEq D] [SampleableType S] (e : ι ≃ Fin n) (project : S → R) (input : ι → D)
    (hinj : Function.Injective input) (cache : (D →ₒ S).QueryCache)
    (hfresh : ∀ i, cache (input i) = none) :
    (simulateQ (PRFScheme.prfIdealQueryImpl (D := D) (R := S))
      (responseQueriesOfEquiv e project input)).run' cache =
      (fun f i => f (e i)) <$> Fin.mOfFn n (fun _ => project <$> ($ᵗ S)) := by
  have h := run'_simulateQ_prfIdealQueryImpl_responseQueries_of_fresh project n (input ∘ e.symm)
    (hinj.comp e.symm.injective) cache (fun k => hfresh (e.symm k))
  rw [responseQueries_eq_map_responseQueriesOfEquiv, simulateQ_map, StateT.run'_map'] at h
  refine eq_of_map_ofFn_comp_symm_eq e (fun _ => project (Classical.arbitrary S)) ?_
  rw [h, Functor.map_map]
  congr 1
  funext f
  simp only [Function.comp_def, Equiv.apply_symm_apply]

/-- At distinct inputs that are not yet cached, the ideal handler's run of `responseQueriesOfEquiv`
is equal in distribution to `Fintype.mPi` of the projection of one uniform response per index of
`ι`: the values at the indices are independent. -/
theorem run'_simulateQ_prfIdealQueryImpl_responseQueriesOfEquiv_evalDistEq_mPi_of_fresh
    {ι D S R : Type} {n : ℕ} [Fintype ι] [Countable R] [DecidableEq D] [SampleableType S]
    (e : ι ≃ Fin n) (project : S → R) (input : ι → D) (hinj : Function.Injective input)
    (cache : (D →ₒ S).QueryCache) (hfresh : ∀ i, cache (input i) = none) :
    (simulateQ (PRFScheme.prfIdealQueryImpl (D := D) (R := S))
      (responseQueriesOfEquiv e project input)).run' cache =ᵈ
      Fintype.mPi (fun _ : ι => project <$> ($ᵗ S)) := by
  rw [run'_simulateQ_prfIdealQueryImpl_responseQueriesOfEquiv_of_fresh e project input hinj cache
    hfresh]
  have h := (Fin.mOfFn_evalDistEq_map_mPi e.symm (fun _ : ι => project <$> ($ᵗ S))).map
    (fun (f : Fin n → R) (i : ι) => f (e i))
  have hid : ((fun (f : Fin n → R) (i : ι) => f (e i)) ∘
      fun (g : ι → R) (k : Fin n) => g (e.symm k)) = id := by
    funext g i
    simp only [Function.comp_apply, Equiv.symm_apply_apply, id_eq]
  rw [← comp_map, hid, id_map] at h
  exact h

/-- If no input equals `target`, then `responseQueriesOfEquiv` never queries the function at
`target`. The predicate is the one `OracleComp.snd_apply_eq_of_mem_support_run_romImpl` takes, so
under the ideal handler a run leaves the cache entry at `target` unchanged. -/
theorem allQueriesSatisfy_responseQueriesOfEquiv {ι D S R : Type} {n : ℕ} (e : ι ≃ Fin n)
    (project : S → R) (input : ι → D) (target : D) (hneq : ∀ i, input i ≠ target) :
    AllQueriesSatisfy (responseQueriesOfEquiv e project input)
      (Sum.elim (fun _ => True) (· ≠ target)) := by
  have h := allQueriesSatisfy_responseQueries project n (input ∘ e.symm) target
    (fun k => hneq (e.symm k))
  rw [responseQueries_eq_map_responseQueriesOfEquiv, allQueriesSatisfy_def] at h
  rw [allQueriesSatisfy_def]
  exact (isQueryBound_map_iff _ _ _ _ _).mp h

end PRFScheme
