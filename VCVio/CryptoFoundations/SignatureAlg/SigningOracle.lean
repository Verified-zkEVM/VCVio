/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush
-/

module

public import VCVio.CryptoFoundations.SignatureAlg
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Relabel

/-!
# Equations for runs against the signing oracle

This file gives the equations of `SignatureAlg.runWithSigningOracle` on program building blocks.
It covers `pure`, `bind`, `map`, single ambient and signing queries, and lifted ambient
computations. Each run returns the output of the
program and the log of the `(message, signature)` pairs the signing oracle returned.

## Main statements

* `SignatureAlg.runWithSigningOracle_pure`, `SignatureAlg.runWithSigningOracle_bind`: the log of
  `oa >>= ob` is the log of `oa` followed by the log of the continuation.
* `SignatureAlg.runWithSigningOracle_map`: mapping the output of a program leaves its log
  unchanged.
* `SignatureAlg.runWithSigningOracle_liftM`, `SignatureAlg.runWithSigningOracle_liftM_bind`: a
  computation of the ambient oracles, lifted into the interface with the signing oracle, runs
  unchanged and logs nothing.
* `SignatureAlg.runWithSigningOracle_ambientQuery_bind`: an ambient query is forwarded and logs
  nothing.
* `SignatureAlg.runWithSigningOracle_signingQuery_bind`: a signing query on `m` runs
  `sigAlg.sign pk sk m` and logs the returned pair first.
* `SignatureAlg.mem_support_sign_of_mem_log`: every pair in a possible log is a possible output
  of `sign`.
-/

public section

open OracleSpec OracleComp

namespace SignatureAlg

variable {ι : Type} {spec : OracleSpec ι} {M PK SK S : Type}
  (sigAlg : SignatureAlg (OracleComp spec) M PK SK S) (pk : PK) (sk : SK)

/-- A program that makes no query returns an empty log. -/
@[simp] theorem runWithSigningOracle_pure {α : Type} (a : α) :
    sigAlg.runWithSigningOracle pk sk (pure a) = pure (a, []) := rfl

/-- The log of `oa >>= ob` is the log of `oa` followed by the log of the continuation. -/
theorem runWithSigningOracle_bind {α β : Type} (oa : OracleComp (spec + (M →ₒ S)) α)
    (ob : α → OracleComp (spec + (M →ₒ S)) β) :
    sigAlg.runWithSigningOracle pk sk (oa >>= ob) =
      sigAlg.runWithSigningOracle pk sk oa >>= fun z =>
        Prod.map id (z.2 ++ ·) <$> sigAlg.runWithSigningOracle pk sk (ob z.1) := by
  simp only [runWithSigningOracle_def, simulateQ_bind, WriterT.run_bind']

/-- Mapping the output of a program leaves its log unchanged. -/
theorem runWithSigningOracle_map {α β : Type} (f : α → β)
    (oa : OracleComp (spec + (M →ₒ S)) α) :
    sigAlg.runWithSigningOracle pk sk (f <$> oa) =
      Prod.map f id <$> sigAlg.runWithSigningOracle pk sk oa := by
  simp only [runWithSigningOracle, simulateQ_map, WriterT.run_map]
  rfl

/-- A computation of the ambient oracles, lifted into the interface with the signing oracle, runs
unchanged and logs nothing. -/
theorem runWithSigningOracle_liftM {α : Type} (oa : OracleComp spec α) :
    sigAlg.runWithSigningOracle pk sk (liftM oa : OracleComp (spec + (M →ₒ S)) α) =
      (fun a => (a, [])) <$> oa := by
  rw [runWithSigningOracle_def]
  exact QueryImpl.run_simulateQ_passthrough_add_liftM (sigAlg.signingOracle pk sk) oa

/-- An ambient query is answered by the ambient oracles and logs nothing. -/
theorem runWithSigningOracle_ambientQuery (t : ι) :
    sigAlg.runWithSigningOracle pk sk (liftM ((spec + (M →ₒ S)).query (.inl t))) =
      (fun u => (u, [])) <$> (liftM (spec.query t) : OracleComp spec (spec.Range t)) := by
  simp only [runWithSigningOracle_def, simulateQ_spec_query, QueryImpl.passthrough_add,
    QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.id'_apply]
  rfl

/-- A signing query on `m` runs `sigAlg.sign pk sk m` and logs the returned pair. -/
theorem runWithSigningOracle_signingQuery (m : M) :
    sigAlg.runWithSigningOracle pk sk (liftM ((spec + (M →ₒ S)).query (.inr m))) = (do
      let σ ← sigAlg.sign pk sk m
      return (σ, [⟨m, σ⟩])) := by
  simp [runWithSigningOracle, signingOracle, QueryImpl.withLogging_apply]

/-- Prefixing the empty log changes nothing. -/
theorem map_prodMap_nil_append {α L : Type} (x : OracleComp spec (α × List L)) :
    Prod.map id (([] : List L) ++ ·) <$> x = x := by
  have h : (Prod.map id (([] : List L) ++ ·) : α × List L → α × List L) = id := by
    funext z
    rfl
  rw [h, id_map]

/-- A lifted computation of the ambient oracles followed by a program: the computation runs
unchanged and only the program's signing queries are logged. -/
theorem runWithSigningOracle_liftM_bind {α β : Type} (oa : OracleComp spec α)
    (ob : α → OracleComp (spec + (M →ₒ S)) β) :
    sigAlg.runWithSigningOracle pk sk ((liftM oa : OracleComp (spec + (M →ₒ S)) α) >>= ob) =
      oa >>= fun a => sigAlg.runWithSigningOracle pk sk (ob a) := by
  rw [runWithSigningOracle_bind, runWithSigningOracle_liftM, bind_map_left]
  exact bind_congr fun a => map_prodMap_nil_append _

/-- An ambient query followed by a program: the query is forwarded and only the program's
signing queries are logged. -/
theorem runWithSigningOracle_ambientQuery_bind {α : Type} (t : ι)
    (ob : (spec + (M →ₒ S)).Range (.inl t) → OracleComp (spec + (M →ₒ S)) α) :
    sigAlg.runWithSigningOracle pk sk (liftM ((spec + (M →ₒ S)).query (.inl t)) >>= ob) =
      (liftM (spec.query t) : OracleComp spec (spec.Range t)) >>= fun u =>
        sigAlg.runWithSigningOracle pk sk (ob u) := by
  rw [runWithSigningOracle_bind, runWithSigningOracle_ambientQuery, bind_map_left]
  exact bind_congr fun u => map_prodMap_nil_append _

/-- A signing query on `m` followed by a program: `sigAlg.sign pk sk m` answers it, and the
returned pair heads the log of the program's run. -/
theorem runWithSigningOracle_signingQuery_bind {α : Type} (m : M)
    (ob : (spec + (M →ₒ S)).Range (.inr m) → OracleComp (spec + (M →ₒ S)) α) :
    sigAlg.runWithSigningOracle pk sk (liftM ((spec + (M →ₒ S)).query (.inr m)) >>= ob) =
      sigAlg.sign pk sk m >>= fun σ =>
        (fun z => (z.1, (⟨m, σ⟩ : (_ : M) × S) :: z.2)) <$>
          sigAlg.runWithSigningOracle pk sk (ob σ) := by
  rw [runWithSigningOracle_bind, runWithSigningOracle_signingQuery, bind_assoc]
  exact bind_congr fun σ => (pure_bind _ _).trans rfl

/-- Every pair in a possible log is a possible output of `sign`. -/
theorem mem_support_sign_of_mem_log {α : Type} (oa : OracleComp (spec + (M →ₒ S)) α)
    {z : α × QueryLog (M →ₒ S)} (hz : z ∈ support (sigAlg.runWithSigningOracle pk sk oa))
    {entry : (_ : M) × S} (he : entry ∈ z.2) : entry.2 ∈ support (sigAlg.sign pk sk entry.1) := by
  induction oa using OracleComp.inductionOn generalizing z with
  | pure a =>
    simp only [runWithSigningOracle_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp at he
  | query_bind t k ih =>
    cases t with
    | inl t =>
      rw [runWithSigningOracle_ambientQuery_bind] at hz
      obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      exact ih u hz he
    | inr m =>
      rw [runWithSigningOracle_signingQuery_bind] at hz
      obtain ⟨σ, hσ, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
      rw [support_map] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      rcases List.mem_cons.1 he with rfl | he
      · exact hσ
      · exact ih σ hz' he

end SignatureAlg
