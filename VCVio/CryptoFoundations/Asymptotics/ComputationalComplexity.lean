/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.Coinductive.SecurityFamily
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import PolyFun.Realizability.Silent

/-!
# Polynomial runs of security families

PolyFun's `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn` says that one machine
implements a family of programs, that its steps are admissible in a step class `C`, and that its
allowed runs take polynomially many rounds in polynomially bounded state. The machine may also make
silent calls, which have one trivial answer and are erased from the program. PolyFun's rules for
loops use them. `OracleComp spec` is the free monad on `spec.toPFunctor`, so the predicate and its
rules apply to a family `α → OracleComp spec β` as they stand.

A cryptographic family is indexed by a security parameter, and its oracles, inputs and outputs may
change with the parameter. `SecurityFamily.IsPolyRealizableWithSilentOn` is the same predicate for
such a family, packed by `SecurityFamily.packProgram` into one program that receives the parameter
as input. One machine and one pair of polynomials then serve every parameter, so the notion is
uniform. Separate machines for the members do not give it.

## Reading the predicate

* **The step class.** `C` says which maps a machine may use as its steps, and the predicate refers
  to no machine model until `C` does. The optional package `VCVioFrontier/` takes `C` to be the maps
  that a deterministic multi-tape Turing machine computes in polynomial time. There an adequacy
  theorem turns the predicate, against a strict polynomial-time handler, into strict probabilistic
  polynomial time of the handled program.
* **The encoding of the parameter.** The bounds are polynomial in the encoded size of the packed
  input `⟨n, x⟩`. They are polynomial in `n` only when the boundary `bd` gives that input a size
  polynomial in `n`, as a unary encoding of `n` does for inputs of polynomial size.
* **The allowed answers.** The bounds hold on every run whose answers satisfy `allows`, whatever
  probability a later semantics gives those answers. They say nothing after a query with no allowed
  answer, so `allows` should admit every answer that the intended handler can give. `allows` is
  fixed in the statement, so a bound on the length of replies is one explicit bound, chosen before
  the machine.

## Main definitions

* `OracleComp.SecurityFamily.IsPolyRealizableWithSilentOn`: polynomial realizability of a family
  indexed by a security parameter, with the allowed answers and the inputs given for each parameter.

## Main statements

* `OracleComp.SecurityFamily.isTotalQueryBound_packComp_iff`: packing a computation at its
  parameter keeps its total query bounds.
* `OracleComp.SecurityFamily.IsPolyRealizableWithSilentOn.exists_isTotalQueryBound`: when every
  answer is allowed, the members of a polynomially realizable family have a total query bound
  polynomial in the encoded size of the packed input.
-/

public section

universe u v

namespace OracleComp.SecurityFamily

open PFunctor PFunctor.DynSystem

variable {ι : ℕ → Type u} {spec : (n : ℕ) → OracleSpec.{u, u} (ι n)} {α β : ℕ → Type u}

/-- Packing a computation at its parameter tags its queries and its result, so the packed
computation has the same total query bounds. -/
@[simp]
theorem isTotalQueryBound_packComp_iff {n : ℕ} {oa : OracleComp (spec n) (β n)} {k : ℕ} :
    IsTotalQueryBound (packComp n oa) k ↔ IsTotalQueryBound oa k := by
  simp only [isTotalQueryBound_def]
  induction oa using OracleComp.inductionOn generalizing k with
  | pure x => exact Iff.rfl
  | query_bind t next ih => exact and_congr_right fun _ => forall_congr' fun answer => ih answer

variable [DecidableEq (Spec spec).Domain] {C : StepClass.{u, v}}
  [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize]

variable (C) in
/-- The family `program`, packed into one program that receives the security parameter as input,
has a polynomial run with silent calls in the step class `C`: one machine implements every member,
and one pair of polynomials bounds its rounds and its state at every parameter `n`, from the inputs
in `dom n`, along the answers that `allows n` admits. -/
abbrev IsPolyRealizableWithSilentOn
    (bd : DynComputation.Boundary C ((Spec spec).toPFunctor + y.{u, u}) (Input α) (Output β))
    (allows : ∀ n (t : (spec n).Domain), (spec n).Range t → Prop) (dom : ∀ n, Set (α n))
    (program : (n : ℕ) → α n → OracleComp (spec n) (β n)) : Prop :=
  DynComputation.IsPolyRealizableWithSilentOn C bd (fun t answer => allows t.1 t.2 answer)
    {input | input.2 ∈ dom input.1} (packProgram program)

/-- Let every answer be allowed. One function, polynomial in the encoded size of the packed input,
bounds the queries of every member of a polynomially realizable family, at every input in its
domain. -/
theorem IsPolyRealizableWithSilentOn.exists_isTotalQueryBound
    {bd : DynComputation.Boundary C ((Spec spec).toPFunctor + y.{u, u}) (Input α) (Output β)}
    {dom : ∀ n, Set (α n)} {program : (n : ℕ) → α n → OracleComp (spec n) (β n)}
    (h : IsPolyRealizableWithSilentOn C bd (fun _ _ _ => True) dom program) :
    ∃ bound : Input α → ℕ, StepClass.IsPolyBounded bd.input bound ∧
      ∀ n, ∀ x ∈ dom n, IsTotalQueryBound (program n x) (bound ⟨n, x⟩) := by
  obtain ⟨ticked, ⟨R, hR⟩, herase⟩ := h
  refine ⟨R.rounds, R.rounds_poly, fun n x hx => isTotalQueryBound_packComp_iff.mp ?_⟩
  have hresolves := (R.resolves ⟨n, x⟩ hx).mono_allows (allows' := fun _ _ => True)
    fun position _ _ => by cases position <;> trivial
  have hticked := (FreeM.isChargeBound_one_iff_isTotalRollBound _ _).mpr <|
    (R.machine.resolvesIn_iff_isTotalRollBound_of_behavior_eq _ _ _ (hR ⟨n, x⟩)).mp <|
      (R.machine.resolvesInUnder_true_iff _ _).mp hresolves
  rw [isTotalQueryBound_iff_isChargeBound, ← packProgram_apply, ← herase]
  refine hticked.liftM (Handler.eraseSilent (Spec spec).toPFunctor) fun position => ?_
  cases position with
  | inl t => exact (FreeM.isChargeBound_lift_iff (P := (Spec spec).toPFunctor) t).mpr (by simp)
  | inr _ => exact FreeM.isChargeBound_pure _

end OracleComp.SecurityFamily
