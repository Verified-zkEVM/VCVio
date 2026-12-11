/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics

/-!
# Support goals in `pvcgen`

A goal `∀ x ∈ support oa, p x` is the weakest precondition of `oa` for `p` in the necessary
reading (`OracleComp.Necessary.wp_iff_forall_support`), and so are `∀ x, CanReturn oa x → p x`,
`AllOutputs p oa` and `support oa ⊆ s`, by definition. `pvcgen` hands it to core `vcgen` under
that reading, and gives every program that `vcgen` has no rule for its support, as passing
`OracleComp.Necessary.Spec.ofSupport` for it would. The result of an `OptionT` or `ExceptT`
program is split by its constructors. The finish closes what verification conditions it can, and
`pvcgen` leaves the rest without trying its other routes, with the bound variables of the program
named as in the program and each support hypothesis introduced inaccessibly. A route named
explicitly still runs on a support goal.

The first examples use an opaque program with a lemma about its outputs. The second section
steps queries, draws and conditionals, and splits a conditional left in a condition. The third
follows the shapes of honest-execution proofs: an opaque challenge or prover step, a verifier that
may reject, and an output relation.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.PvcgenSupport

/-- A program that `pvcgen` cannot see through. -/
@[irreducible] noncomputable def small : ProbComp ℕ := (fun i : Fin 10 => i.val) <$> ($ᵗ Fin 10)

theorem small_lt (n : ℕ) (hn : n ∈ support small) : n < 10 := by
  unfold small at hn; simp at hn; omega

/- Uniform draws and pure steps only: `vcgen` has a rule for each. -/
example : ∀ x ∈ support (do let b ← $ᵗ Bool; let c ← $ᵗ Bool; pure (b, c)),
    x.1 = true ∨ x.1 = false := by
  pvcgen

/- A route named explicitly still runs on a support goal. -/
example : ∀ x ∈ support (do let b ← $ᵗ Bool; let c ← $ᵗ Bool; pure (b, c)),
    x.1 = true ∨ x.1 = false := by
  pvcgen compute

/- The opaque program gets its support, and the lemma about it closes the condition. The routes
that read the goal as a program for `simp` do not close it. -/
example : ∀ x ∈ support (do let n ← small; let b ← $ᵗ Bool; pure (n, b)), x.1 < 10 := by
  fail_if_success pvcgen programs [small_lt]
  fail_if_success pvcgen compute [small_lt]
  fail_if_success (pvcgen; done)
  pvcgen [small_lt]

example : ∀ x ∈ finSupport (do let n ← small; let b ← $ᵗ Bool; pure (n, b)), x.1 < 10 := by
  pvcgen [small_lt]

/- The same goal stated with `CanReturn`, with PolyFun's `AllOutputs` and as an inclusion of the
support: each is the necessary `wp` by definition, and the `support` route closes it. -/
example : ∀ x, MonadAttach.CanReturn (do let n ← small; let b ← $ᵗ Bool; pure (n, b)) x →
    x.1 < 10 := by
  pvcgen support [small_lt]

example : MonadAttach.AllOutputs (fun x : ℕ × Bool => x.1 < 10)
    (do let n ← small; let b ← $ᵗ Bool; pure (n, b)) := by
  pvcgen support [small_lt]

example : support (do let n ← small; let b ← $ᵗ Bool; pure (n, b)) ⊆ {x | x.1 < 10} := by
  pvcgen support [small_lt]

/- Without the lemma, `pvcgen` leaves the conditions, named as in the program. -/
example : ∀ x ∈ support (do let n ← small; let m ← small; pure (n, m)), x.1 < 10 ∧ x.2 < 10 := by
  pvcgen
  all_goals rename_i hn hm
  exacts [small_lt n hn, small_lt m hm]

/-- info: Try this:

  [apply] pvcgen support [small_lt] -/
#guard_msgs in
example : ∀ x ∈ support (do let n ← small; let b ← $ᵗ Bool; pure (n, b)), x.1 < 10 := by
  pvcgen? [small_lt]

/-! ## Queries, draws and conditionals

Core `vcgen` steps queries of an arbitrary specification, `$[0..n]`, replicated draws and the
conditionals of a program, and `pvcgen` closes the conditions, also for a support statement under
a binder. A conditional inside a returned value, as in `pure (if b then n else 0)`, is not a
conditional of the program: it stays in the condition, and the finish splits it. The last test
fails without that split. -/

section Conditionals

variable {ι : Type} {spec : OracleSpec ι}

theorem support_query_ite (t : spec.Domain) (f : spec.Range t → Bool) :
    ∀ r ∈ support (do
      let u ← (query t : OracleComp spec _)
      if f u then
        let v ← (query t : OracleComp spec _)
        pure (f u || f v)
      else pure true : OracleComp spec Bool), r = true := by
  pvcgen

theorem support_uniformFin_ite (n : ℕ) :
    ∀ r ∈ support (do
      let i ← $[0..n]
      let b ← $ᵗ Bool
      if b then pure i.val else pure 0 : ProbComp ℕ), r ≤ n := by
  pvcgen

theorem support_replicate : ∀ xs ∈ support (do
      let b ← $ᵗ Bool
      let xs ← ($ᵗ Bool).replicate 3
      pure (b :: xs) : ProbComp (List Bool)), xs.length = 4 := by
  pvcgen

/-- `pvcgen` introduces `k` and then hands the support statement to core. -/
theorem support_under_binder : ∀ k : ℕ, ∀ r ∈ support (do
      let b ← $ᵗ Bool
      pure (if b then k else k) : ProbComp ℕ), r = k := by
  pvcgen

/-- The opaque program gets its support, and the condition left for the returned value is split on
the coin. -/
theorem support_pure_ite (oa : ProbComp ℕ) (h : ∀ n ∈ support oa, n < 5) :
    ∀ r ∈ support (do
      let n ← oa
      let b ← $ᵗ Bool
      pure (if b then n else 0)), r < 5 := by
  pvcgen

end Conditionals

/-! ## Honest executions -/

section Protocol

variable {Tr Stmt Wit Chal Msg : Type} [SampleableType Chal]

/- A round that accepts when a check holds: an opaque challenge, then the verifier. The check
holds by hypothesis, so the rejecting branch contradicts it. -/
example (getChallenge : ProbComp Chal) (check : Bool) (out : Chal → Stmt) (hg : check = true) :
    ∀ x ∈ support (do
      let a ← getChallenge
      if check then pure (some (out a)) else pure none), ∃ a, x = some (out a) := by
  pvcgen

/- An opaque prover run whose output statement is determined by its transcript. `pvcgen` leaves
the condition about the run's output `pr`. -/
example (proverRun : ProbComp (Tr × Stmt)) (mapStmt : Tr → Stmt)
    (hout : ∀ pr ∈ support proverRun, pr.2 = mapStmt pr.1) :
    ∀ x ∈ support (do let pr ← proverRun; pure (some (pr.1, pr.2))),
      ∃ tr, x = some (tr, mapStmt tr) := by
  pvcgen
  rename_i hpr
  exact ⟨pr.1, by rw [← hout pr hpr]⟩

/- A verifier wrapped in `OptionT`, given its support explicitly as a specification of its run,
and split into acceptance and rejection when it is not. -/
example (prove : ProbComp Msg) (verify : Msg → OptionT ProbComp Stmt) (honest : Msg → Stmt)
    (hverify : ∀ m, verify m = pure (honest m)) :
    ∀ x ∈ support (do let m ← prove; (verify m).run), ∃ m, x = some (honest m) := by
  pvcgen [OracleComp.Necessary.Spec.ofSupport (verify _).run]

example (prove : ProbComp Msg) (verify : Msg → OptionT ProbComp Stmt) (honest : Msg → Stmt)
    (hverify : ∀ m, verify m = pure (honest m)) :
    ∀ x ∈ support (do let m ← prove; (verify m).run), ∃ m, x = some (honest m) := by
  pvcgen

/- An opaque prover, a uniform challenge and an opaque verifier, with an output relation that
holds whenever the verifier accepts. Rejection is closed; acceptance is left. -/
example (prove : Stmt → Wit → ProbComp Msg) (verify : Stmt → Msg → Chal → OptionT ProbComp Stmt)
    (rel : Stmt → Prop) (s : Stmt) (w : Wit)
    (hverify : ∀ m ∈ support (prove s w), ∀ c, ∀ out ∈ support (verify s m c).run,
      ∀ s', out = some s' → rel s') :
    ∀ x ∈ support (do
      let m ← prove s w
      let c ← $ᵗ Chal
      (verify s m c).run), ∀ s', x = some s' → rel s' := by
  pvcgen
  rename_i hm hout
  exact fun s' h => hverify m hm c _ hout s' h

/- The same for an `ExceptT` verifier. -/
example (prove : ProbComp Msg) (verify : Msg → ExceptT String ProbComp Stmt) (rel : Stmt → Prop)
    (hverify : ∀ m ∈ support prove, ∀ s, Except.ok s ∈ support (verify m).run → rel s) :
    ∀ x ∈ support (do let m ← prove; (verify m).run), ∀ s, x = .ok s → rel s := by
  pvcgen
  rename_i hm hout
  exact fun s' h => hverify m hm s' (h ▸ hout)

/- An `OptionT` run in the middle of the program. -/
example (prove : ProbComp Msg) (verify : Msg → OptionT ProbComp Stmt) (f : Stmt → ℕ) :
    ∀ x ∈ support (do
      let m ← prove
      let r ← (verify m).run
      pure (r.map f)), ∀ n, x = some n → ∃ s, f s = n := by
  pvcgen

end Protocol

end VCVioTest.ProgramLogic.PvcgenSupport
