/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Handler.Stateful.CountMat
public import VCVio.CryptoFoundations.FiatShamir.Sigma
public import VCVio.CryptoFoundations.FiatShamir.Sigma.Fork
public import VCVio.CryptoFoundations.FiatShamir.QueryBounds

/-!
# CMA-to-NMA reduction for Fiat-Shamir on Σ-protocols

This file contains the managed-RO NMA adversary construction used by the
stateful Fiat-Shamir theorem chain and the public Sigma security theorem.

The construction is the standard "simulated CMA" adversary: run the CMA
adversary's main computation, replace signing queries with simulator
transcripts, program the managed random-oracle cache on each simulated
signature, and return the final forgery together with that cache. The query
bound below shows that live NMA random-oracle queries are exactly the source
adversary's live hash queries; simulator-programmed signing queries are
absorbed into the managed cache.

The quantitative CMA-to-NMA theorem itself lives in
`Sigma/Stateful/Chain.lean`, so the public proof path has a single stateful
source of truth.
-/

@[expose] public section

universe u v

open OracleComp OracleSpec

namespace FiatShamir

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
variable (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (M : Type)

/-! ### Simulator handler components -/

/-- The oracles of the Fiat-Shamir scheme in the random oracle model: uniform sampling and
the random oracle `M × Commit →ₒ Chal` that hashes a message and a commitment to a
challenge. -/
abbrev fsRoSpec (M Commit Chal : Type) : OracleSpec (ℕ ⊕ (M × Commit)) :=
  unifSpec + (M × Commit →ₒ Chal)

/-- The oracles of a chosen-message adversary against the Fiat-Shamir scheme: `fsRoSpec`
and a signing oracle that answers a message with a signature `(commitment, response)`. -/
abbrev cmaOracleSpec (M Commit Chal Resp : Type) :
    OracleSpec ((ℕ ⊕ (M × Commit)) ⊕ M) :=
  fsRoSpec M Commit Chal + (M →ₒ (Commit × Resp))

/-- The handler that forwards every `fsRoSpec` query to the ambient oracles unchanged,
leaving the random-oracle cache as it is. -/
def simulatedNmaFwd :
    QueryImpl (fsRoSpec M Commit Chal)
      (StateT (fsRoSpec M Commit Chal).QueryCache
        (OracleComp (fsRoSpec M Commit Chal))) :=
  (fsRoSpec M Commit Chal).passthrough

/-- The uniform-sampling handler: each query is forwarded to the ambient `unifSpec` oracle
by `simulatedNmaFwd`. -/
@[simps]
def simulatedNmaUnifSim :
    QueryImpl unifSpec
      (StateT (fsRoSpec M Commit Chal).QueryCache
        (OracleComp (fsRoSpec M Commit Chal))) where
  toFun n := simulatedNmaFwd (M := M) (Commit := Commit) (Chal := Chal) (.inl n)

/-- The random-oracle handler: a query found in the cache is answered from it, and any
other query is forwarded to the ambient random oracle and its answer cached. -/
@[simps]
def simulatedNmaRoSim
    [DecidableEq M] [DecidableEq Commit] :
    QueryImpl (M × Commit →ₒ Chal)
      (StateT (fsRoSpec M Commit Chal).QueryCache
        (OracleComp (fsRoSpec M Commit Chal))) where
  toFun mc := do
    let cache ← get
    match cache (.inr mc) with
    | some v => pure v
    | none => do
        let v ← simulatedNmaFwd (M := M) (Commit := Commit) (Chal := Chal) (.inr mc)
        modifyGet fun cache => (v, cache.cacheQuery (.inr mc) v)

/-- The handler for `fsRoSpec`: uniform sampling by `simulatedNmaUnifSim` and random-oracle
queries by the caching `simulatedNmaRoSim`. -/
def simulatedNmaBaseSim
    [DecidableEq M] [DecidableEq Commit] :
    QueryImpl (fsRoSpec M Commit Chal)
      (StateT (fsRoSpec M Commit Chal).QueryCache
        (OracleComp (fsRoSpec M Commit Chal))) :=
  simulatedNmaUnifSim (M := M) (Commit := Commit) (Chal := Chal) +
    simulatedNmaRoSim (M := M) (Commit := Commit) (Chal := Chal)

/-- The signing handler: answers a message `msg` with `(c, s)` from a transcript
`(c, ω, s)` drawn from `simTranscript pk`, and programs the cache at `(msg, c)` with `ω`
unless that entry is already set. -/
@[simps]
def simulatedNmaSigSim
    [DecidableEq M] [DecidableEq Commit]
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp)) (pk : Stmt) :
    QueryImpl (M →ₒ (Commit × Resp))
      (StateT (fsRoSpec M Commit Chal).QueryCache
        (OracleComp (fsRoSpec M Commit Chal))) where
  toFun msg := do
    let (c, ω, s) ← simulateQ
      (simulatedNmaUnifSim (M := M) (Commit := Commit) (Chal := Chal))
      (simTranscript pk)
    modifyGet fun cache =>
      match cache (.inr (msg, c)) with
      | some _ => ((c, s), cache)
      | none => ((c, s), cache.cacheQuery (.inr (msg, c)) ω)

/-- The handler for all of a chosen-message adversary's oracles, using only the public key:
`simulatedNmaBaseSim` for `fsRoSpec` and `simulatedNmaSigSim` for signing queries. -/
def simulatedNmaImpl
    [DecidableEq M] [DecidableEq Commit]
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp)) (pk : Stmt) :
    QueryImpl (cmaOracleSpec M Commit Chal Resp)
      (StateT (fsRoSpec M Commit Chal).QueryCache
        (OracleComp (fsRoSpec M Commit Chal))) :=
  simulatedNmaBaseSim (M := M) (Commit := Commit) (Chal := Chal) +
    simulatedNmaSigSim (M := M) (Commit := Commit) (Chal := Chal)
      (Resp := Resp) simTranscript pk

/-- CMA-to-NMA reduction at the managed-RO interface.

Builds a `ManagedRoNmaAdversary` from a CMA adversary `adv` and an HVZK
simulator `simTranscript`: runs `adv.main pk` under a handler that
forwards live RO queries (with cache side-effects), handles signing
queries by sampling from `simTranscript` and programming the cache,
and returns the final cache together with the forgery.

This is the concrete-interface reduction entering the replay-forking lemma. -/
def simulatedNmaAdv
    [DecidableEq M] [DecidableEq Commit]
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp))
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM σ hr M)) :
    SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M) :=
  ⟨fun pk => (simulateQ
    (simulatedNmaImpl (M := M) (Commit := Commit) (Chal := Chal)
      (Resp := Resp) simTranscript pk)
    (adv.main pk)).run ∅⟩

theorem simulatedNmaFwd_run_hashQueryBound
    (t : (fsRoSpec M Commit Chal).Domain) (s : (fsRoSpec M Commit Chal).QueryCache) :
    nmaHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (oa := (simulatedNmaFwd (M := M) (Commit := Commit) (Chal := Chal) t).run s)
      (match t with | .inl _ => 0 | .inr _ => 1) := by
  cases t <;> simp [simulatedNmaFwd, nmaHashQueryBound, isQueryBoundP_map_iff]

theorem simulatedNmaRoSim_run_hashQueryBound
    [DecidableEq M] [DecidableEq Commit]
    (mc : M × Commit) (s : (fsRoSpec M Commit Chal).QueryCache) :
    nmaHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (oa := (simulatedNmaRoSim (M := M) (Commit := Commit) (Chal := Chal) mc).run s) 1 := by
  have h := simulatedNmaFwd_run_hashQueryBound (M := M) (.inr mc) s
  cases hs : s (.inr mc) <;> simp_all [nmaHashQueryBound, isQueryBoundP_map_iff]

theorem simulatedNmaSigSim_run_hashQueryBound
    [DecidableEq M] [DecidableEq Commit]
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp)) (pk : Stmt)
    (msg : M) (s : (fsRoSpec M Commit Chal).QueryCache) :
    nmaHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (oa := (simulatedNmaSigSim (M := M) (Commit := Commit) (Chal := Chal)
        (Resp := Resp) simTranscript pk msg).run s) 0 := by
  simp only [simulatedNmaSigSim_apply, nmaHashQueryBound, StateT.run_bind, StateT.run_modifyGet,
    bind_pure_comp, isQueryBoundP_map_iff]
  refine (isQueryBoundP_false _ _).simulateQ_run_of_step (fun _ h _ => h.elim) (fun n _ s' => ?_) s
  exact simulatedNmaFwd_run_hashQueryBound M (.inl n) s'

/-- The two CMA resources in order, signing (`false`) and hashing (`true`). -/
def signHashCharge (t : (ℕ ⊕ M × Commit) ⊕ M) (i : Bool) : ℕ :=
  if i then (if t matches .inl (.inr _) then 1 else 0)
  else (if t matches .inr _ then 1 else 0)

/-- The live random oracle is the only counted resource of the NMA game. -/
def liveHashCharge (t : ℕ ⊕ M × Commit) (_ : Unit) : ℕ :=
  if t matches .inr _ then 1 else 0

/-- A signing query programs the cache for free. Each hash query costs at most one live
call, even on a cache miss. The certificate applies from every initial cache. -/
def simulatedNmaCounted [DecidableEq M] [DecidableEq Commit]
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp)) (pk : Stmt) :
    PFunctor.Handler.Stateful.Counted (cmaOracleSpec M Commit Chal Resp).toPFunctor
      (fsRoSpec M Commit Chal).toPFunctor (fsRoSpec M Commit Chal).QueryCache
      (signHashCharge M) (liveHashCharge M) := by
  refine .ofNatDemand (simulatedNmaImpl M simTranscript pk).toHandler
    (fun i _ => if i then 1 else 0) ?_
  intro t s
  apply PFunctor.FreeM.isChargeBound_pi_iff.mpr
  intro j
  simp only [Fintype.sum_bool, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero]
  rcases t with (n | mc) | m
  · exact simulatedNmaFwd_run_hashQueryBound M (.inl n) s
  · exact simulatedNmaRoSim_run_hashQueryBound M mc s
  · exact simulatedNmaSigSim_run_hashQueryBound M simTranscript pk m s

/-- Vector transport for the managed simulator on any source program and initial cache. -/
theorem simulatedNmaImpl_hashQueryBound [DecidableEq M] [DecidableEq Commit]
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp)) (pk : Stmt)
    {α : Type} (oa : OracleComp (cmaOracleSpec M Commit Chal Resp) α)
    {qS qH : ℕ} (hQ : signHashQueryBound M oa qS qH) (s : (fsRoSpec M Commit Chal).QueryCache) :
    nmaHashQueryBound M ((simulateQ (simulatedNmaImpl M simTranscript pk) oa).run s) qH := by
  have h : PFunctor.FreeM.IsChargeBound oa (signHashCharge M)
      (fun i => if i then qH else qS) := by
    apply PFunctor.FreeM.isChargeBound_pi_iff.mpr
    rintro (_ | _)
    · exact hQ.1
    · exact hQ.2
  have hr := (simulatedNmaCounted M simTranscript pk).isChargeBound_run h s
  have hh := PFunctor.FreeM.isChargeBound_pi_iff.mp hr ()
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Fintype.sum_bool,
    simulatedNmaCounted, PFunctor.Handler.Stateful.Counted.ofNatDemand,
    PFunctor.Lens.demand, PFunctor.Lens.countMat_ofCountMat,
    Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero] at hh
  exact hh

/-- Hash-query bound for `simulatedNmaAdv`: if the CMA adversary makes at most
`qS` signing-oracle queries and `qH` random-oracle queries, the NMA reduction
makes at most `qH` live hash queries. The `qS` signing queries are absorbed
into the managed cache rather than issued live. -/
theorem simulatedNmaAdv_hashQueryBound
    [DecidableEq M] [DecidableEq Commit]
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp))
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM σ hr M))
    (qS qH : ℕ)
    (hQ : ∀ pk, signHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (S' := Commit × Resp) (oa := adv.main pk) qS qH) :
    ∀ pk, nmaHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (oa := (simulatedNmaAdv (σ := σ) (hr := hr) (M := M)
        (simTranscript := simTranscript) (adv := adv)).main pk) qH := by
  intro pk
  exact simulatedNmaImpl_hashQueryBound M simTranscript pk (adv.main pk) (hQ pk) ∅

end FiatShamir
