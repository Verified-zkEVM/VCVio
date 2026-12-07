/-
Copyright (c) 2026 Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oleksandr Vovkotrub
-/

module
public import LatticeCrypto.MLDSA.SecurityNMA

/-!
# ML-DSA EUF-NMA security with `ExpandA` a programmed random oracle

The short-model EUF-NMA analysis of `LatticeCrypto.MLDSA.SecurityNMA` states its Module-LWE
assumption over seeds: the public challenge is `ρ` and the matrix is `ExpandA(ρ)` for the fixed
deterministic `prims.expandA`. A seed-based distinguisher can recompute `ExpandA(ρ)` itself, so it
separates the matrix derived from `ρ` from an independent uniform one with advantage
`1 - 1/|TqMatrix|`, and no property of the fixed function carries the seed-based problem to the
literature's uniform-matrix Module-LWE `mldsaMatrixMLWE`. This file reaches the uniform matrix
instead by *modelling* `ExpandA` as a random oracle and programming it at `ρ`.

In this model `ExpandA` becomes a third oracle `Bytes 32 →ₒ TqMatrix p.k p.l`
alongside uniform sampling and the commitment hash `H`, and it is **shared**: the honest key
generator `keygenShortRO` obtains `Â = ExpandA(ρ)` by querying it, the honest verifier
`verifyRO` re-queries it at `pk.ρ`, and the forger queries it at will. The forger receives the
full public key `(ρ, t₁, t₀)`. Both reductions program `ExpandA` at a seed `ρ` they choose with
the uniform matrix `Â` from their hardness challenger, then answer other seeds lazily. The
MLWE distinguisher computes `(t₁, t₀)` by rounding its challenge `t`. The SelfTargetMSIS
extractor receives `t₁`, samples a uniform preimage under `Power2Round(·).1`, and rounds it
to obtain `t₀`. This preserves the joint law of `(t₁, t₀)` in the uniform-`t` game.

## Main results

* `romNmaAdvantage_eq_realExperiment`: the ROM EUF-NMA game **is** the real branch of the
  uniform-matrix Module-LWE game `mldsaMatrixMLWE` against `distinguisherBRom` — an exact
  identity, since a lazy oracle whose first query at `ρ` returns a fresh uniform matrix is the
  same as a cache pre-seeded at `ρ` with the challenger's uniform matrix.
* `randomExperiment_le_stmsis_rom`: the uniform branch is bounded by the SelfTargetMSIS advantage
  of `extractorCRom` against the uniform-matrix tailored problem `mldsaSTMSISMatrix`.
* `nma_security_rom`: for every ROM forger, the uniform-matrix MLWE reduction
  `B = distinguisherBRom` and the uniform-matrix SelfTargetMSIS reduction `C = extractorCRom`
  satisfy
  `Adv^{EUF-NMA}_{ROM}(A) ≤ Adv^{MLWE}(B) + Adv^{SelfTargetMSIS}(C)`, with no idealization slack
  and no hypothesis beyond the forger.
* `romNmaExperiment_evalDistEq_uniformMatrix`: a forger that queries `ExpandA` once, at the
  public seed, and then runs a two-oracle forger `forge Â fpk` plays a game equal in
  distribution to key generation at a uniform matrix `Â` followed by `forge Â` and
  verification at `Â`. This is how a forger against an explicit-matrix scheme becomes a ROM
  forger.

## How the oracle model is pinned to the scheme

The identification verifier and the short key generator are the scheme's own algorithms with the
`ExpandA` evaluation abstracted into a parameter: `verifyWithMatrix` is the verifier at an explicit
matrix and `identificationScheme.verify` is it at `ExpandA(pk.ρ)`
(`identificationScheme_verify_eq_verifyWithMatrix`, definitional); `keygenShortWith` is the short
key generator at an explicit expansion function and `keygenShort` is it at `prims.expandA`
(`keygenShort_eq_keygenShortWith`, definitional). Answering the ROM algorithms' `ExpandA` queries
from any fixed table `f` recovers those parametrized algorithms at `f`
(`simulateQ_tableImpl_keygenShortRO`, `simulateQ_tableImpl_verifyRO`); at the scheme's own table
`prims.expandA` they are exactly `keygenShort` and the signature's `verify`
(`simulateQ_tableImpl_expandA_keygenShortRO`, `simulateQ_tableImpl_expandA_verifyRO`). So the ROM
game is the full-key EUF-NMA game with a lazily sampled random function for `ExpandA`.

## What is *not* modelled

The forger's `ExpandA` queries are unbounded and the cost of either reduction is not accounted
for; both wait on the cost-model infrastructure. The SelfTargetMSIS leg lands on the *tailored*
verifier relation `mldsaSTMSISMatrix` (uniform matrix, ML-DSA verifier relation), not on the
standard `[I_m | A] · y` normal form; see *Tailored vs. standard SelfTargetMSIS* in
`LatticeCrypto.MLDSA.SecurityNMA`. The CMA-to-NMA engine of `FiatShamirWithAbort` runs its
adversaries over the two-oracle family `unifSpec + H`, so composing this ROM leg under an EUF-CMA
forger with `ExpandA` access needs that engine to forward a third oracle.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto TransformOps

namespace MLDSA

section VerifyWithMatrix

variable (p : Params) (prims : Primitives p) (nttOps : NTTRingOps) [DecidableEq prims.High]

/-- The ML-DSA identification verifier at an explicitly supplied public matrix `aHat`
(FIPS 204 Algorithm 8, lines 8–13): check `‖z‖∞ < γ₁ − β`, recover
`w'_Approx = Â·z − c·(t₁·2^d)` from `aHat`, and require `UseHint(h, w'_Approx) = w₁` and hint
weight `≤ ω`. `identificationScheme.verify` is this verifier at `aHat := ExpandA(pk.ρ)`
(`identificationScheme_verify_eq_verifyWithMatrix`); the `ExpandA` random-oracle verifier
`NMA.verifyRO` supplies `aHat` by an oracle query instead. -/
def verifyWithMatrix (aHat : TqMatrix p.k p.l) (pk : PublicKey p prims)
    (w1 : Commitment p prims) (cTilde : CommitHashBytes p) : Response p prims → Bool
  | (z, h) =>
    let c := prims.sampleInBall cTilde
    let wApprox := computeWApprox p prims nttOps aHat c z pk.t1
    let w1' := prims.useHintVec h wApprox
    decide (polyVecNorm z < p.gamma1 - p.beta) &&
    decide (w1' = w1) &&
    decide (prims.hintWeight h ≤ p.omega)

/-- The identification verifier evaluates `ExpandA` exactly once, at the public seed: it is
`verifyWithMatrix` at `ExpandA(pk.ρ)`. -/
theorem identificationScheme_verify_eq_verifyWithMatrix [NeZero p.gamma1] (pk : PublicKey p prims)
    (w1 : Commitment p prims) (cTilde : CommitHashBytes p) (zh : Response p prims) :
    (identificationScheme p prims nttOps).verify pk w1 cTilde zh =
      verifyWithMatrix p prims nttOps (prims.expandA pk.rho) pk w1 cTilde zh := by
  rcases zh with ⟨z, h⟩
  rfl

/-- The short-tagged scheme carries the same verifier (`identificationSchemeShort` re-uses the
operations of `identificationScheme`), so it too is `verifyWithMatrix` at `ExpandA(pk.ρ)`. -/
theorem identificationSchemeShort_verify_eq_verifyWithMatrix [NeZero p.gamma1]
    (pk : PublicKey p prims)
    (w1 : Commitment p prims) (cTilde : CommitHashBytes p) (zh : Response p prims) :
    (identificationSchemeShort p prims nttOps).verify pk w1 cTilde zh =
      verifyWithMatrix p prims nttOps (prims.expandA pk.rho) pk w1 cTilde zh :=
  identificationScheme_verify_eq_verifyWithMatrix p prims nttOps pk w1 cTilde zh

end VerifyWithMatrix

namespace NMA

variable (p : Params) (prims : Primitives p)

section ExpandAOracle

variable {M : Type}

/-- The commitment-hash oracle `H : (msg, w₁) ↦ c̃` of the Fiat-Shamir-with-aborts signature. -/
abbrev HashSpec (M : Type) : OracleSpec (M × Commitment p prims) :=
  M × Commitment p prims →ₒ CommitHashBytes p

/-- The `ExpandA` oracle `ρ ↦ Â`. -/
abbrev ExpandASpec : OracleSpec (Bytes 32) := Bytes 32 →ₒ TqMatrix p.k p.l

/-- The oracle family of the `ExpandA` random-oracle model: uniform sampling, the commitment
hash `H`, and `ExpandA`. The nesting `unifSpec + (H + ExpandA)` keeps the two random oracles
together as the right summand. -/
abbrev RomSpec (M : Type) : OracleSpec (ℕ ⊕ ((M × Commitment p prims) ⊕ Bytes 32)) :=
  unifSpec + (HashSpec p prims M + ExpandASpec p)

/-! ### The lazy, programmable `ExpandA` simulator -/

/-- Fresh uniform matrices as `ExpandA` answers, in the two-oracle world of the signature. -/
@[expose, simps]
def expandALazy :
    QueryImpl (ExpandASpec p) (OracleComp (unifSpec + HashSpec p prims M)) where
  toFun _ := liftM ($ᵗ (TqMatrix p.k p.l))

/-- The `ExpandA` random-oracle simulator: uniform and `H` queries are forwarded to the
two-oracle world of the signature, and `ExpandA` queries are answered lazily — a cached seed is
answered from the cache, a fresh seed receives a fresh uniform matrix that is then cached. The
cache is the simulator's state, so seeding it programs the oracle. -/
def expandARoImpl :
    QueryImpl (RomSpec p prims M)
      (StateT (ExpandASpec p).QueryCache (OracleComp (unifSpec + HashSpec p prims M))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + HashSpec p prims M))).liftTarget
      (StateT (ExpandASpec p).QueryCache (OracleComp (unifSpec + HashSpec p prims M))) +
  ((QueryImpl.ofLift (HashSpec p prims M) (OracleComp (unifSpec + HashSpec p prims M))).liftTarget
      (StateT (ExpandASpec p).QueryCache (OracleComp (unifSpec + HashSpec p prims M))) +
    (expandALazy p prims (M := M)).withCaching)

/-- Run a three-oracle computation with `ExpandA` simulated lazily from the cache `c`, discarding
the final cache. The result lives in the two-oracle world of the signature. -/
def withExpandACache {α : Type} (c : (ExpandASpec p).QueryCache)
    (mx : OracleComp (RomSpec p prims M) α) : OracleComp (unifSpec + HashSpec p prims M) α :=
  (simulateQ (expandARoImpl p prims (M := M)) mx).run' c

/-- The programmed cache `{ρ ↦ aHat}`: the state of the `ExpandA` simulator after the reduction
has embedded its challenge matrix at the seed it chose. -/
def programmedAt (rho : Bytes 32) (aHat : TqMatrix p.k p.l) : (ExpandASpec p).QueryCache :=
  (∅ : (ExpandASpec p).QueryCache).cacheQuery rho aHat

@[simp] lemma programmedAt_self (rho : Bytes 32) (aHat : TqMatrix p.k p.l) :
    programmedAt p rho aHat rho = some aHat :=
  QueryCache.cacheQuery_self (∅ : (ExpandASpec p).QueryCache) rho aHat

/-! #### Running the simulator, one step at a time -/

/-- A lifted `ProbComp` passes through the simulator untouched, leaving the cache unchanged. -/
private lemma expandARoImpl_run_liftM_bind {α β : Type} (oa : ProbComp α)
    (k : α → OracleComp (RomSpec p prims M) β) (c : (ExpandASpec p).QueryCache) :
    (simulateQ (expandARoImpl p prims (M := M)) (liftM oa >>= k)).run c =
      (liftM oa : OracleComp (unifSpec + HashSpec p prims M) α) >>= fun x =>
        (simulateQ (expandARoImpl p prims (M := M)) (k x)).run c := by
  simp only [simulateQ_bind, StateT.run_bind, expandARoImpl, QueryImpl.simulateQ_add_liftM_left,
    simulateQ_liftTarget, OracleComp.liftM_run_StateT, bind_assoc, pure_bind]
  rfl

/-- An `H` query is forwarded, leaving the cache unchanged. -/
private lemma expandARoImpl_run_queryHash_bind {β : Type} (q : M × Commitment p prims)
    (k : CommitHashBytes p → OracleComp (RomSpec p prims M) β) (c : (ExpandASpec p).QueryCache) :
    (simulateQ (expandARoImpl p prims (M := M))
      (HasQuery.query (spec := HashSpec p prims M) q >>= k)).run c =
      HasQuery.query (spec := HashSpec p prims M) q >>= fun u =>
        (simulateQ (expandARoImpl p prims (M := M)) (k u)).run c := by
  simp [simulateQ_bind, StateT.run_bind, expandARoImpl]

/-- An `ExpandA` query at a cached seed is answered from the cache. -/
private lemma expandARoImpl_run_queryExpandA_bind_some {β : Type} (rho : Bytes 32)
    (k : TqMatrix p.k p.l → OracleComp (RomSpec p prims M) β) {c : (ExpandASpec p).QueryCache}
    {aHat : TqMatrix p.k p.l} (hc : c rho = some aHat) :
    (simulateQ (expandARoImpl p prims (M := M))
      (HasQuery.query (spec := ExpandASpec p) rho >>= k)).run c =
      (simulateQ (expandARoImpl p prims (M := M)) (k aHat)).run c := by
  simp [simulateQ_bind, StateT.run_bind, expandARoImpl, hc]

/-- An `ExpandA` query at a fresh seed receives a fresh uniform matrix, which is cached. -/
private lemma expandARoImpl_run_queryExpandA_bind_none {β : Type} (rho : Bytes 32)
    (k : TqMatrix p.k p.l → OracleComp (RomSpec p prims M) β) {c : (ExpandASpec p).QueryCache}
    (hc : c rho = none) :
    (simulateQ (expandARoImpl p prims (M := M))
      (HasQuery.query (spec := ExpandASpec p) rho >>= k)).run c =
      (liftM ($ᵗ (TqMatrix p.k p.l)) : OracleComp (unifSpec + HashSpec p prims M) _) >>=
        fun aHat => (simulateQ (expandARoImpl p prims (M := M)) (k aHat)).run
          (c.cacheQuery rho aHat) := by
  simp [simulateQ_bind, StateT.run_bind, expandARoImpl, expandALazy, hc]

/-- A two-oracle computation lifted into the three-oracle family never queries `ExpandA`, so
the simulator forwards it unchanged and leaves the cache as it was. -/
theorem expandARoImpl_run_liftComp {α : Type} (oa : OracleComp (unifSpec + HashSpec p prims M) α)
    (c : (ExpandASpec p).QueryCache) :
    (simulateQ (expandARoImpl p prims (M := M)) (liftComp oa (RomSpec p prims M))).run c =
      (fun a => (a, c)) <$> oa := by
  refine QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun t s => ?_) oa c
  rw [liftComp_liftM_query]
  rcases t with n | q
  · change (simulateQ (expandARoImpl p prims (M := M))
      (liftM (OracleSpec.query (spec := RomSpec p prims M) (Sum.inl n)) :
        OracleComp (RomSpec p prims M) _)).run s = _
    simp only [simulateQ_spec_query, expandARoImpl, QueryImpl.add_apply_inl,
      QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, OracleComp.liftM_run_StateT]
    rfl
  · change (simulateQ (expandARoImpl p prims (M := M))
      (liftM (OracleSpec.query (spec := RomSpec p prims M) (Sum.inr (Sum.inl q))) :
        OracleComp (RomSpec p prims M) _)).run s = _
    simp only [simulateQ_spec_query, expandARoImpl, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
      OracleComp.liftM_run_StateT]
    rfl

/-- Running a lifted two-oracle computation under `withExpandACache` leaves the cache
unchanged for the continuation. -/
theorem withExpandACache_liftComp_bind {α β : Type} (c : (ExpandASpec p).QueryCache)
    (oa : OracleComp (unifSpec + HashSpec p prims M) α)
    (k : α → OracleComp (RomSpec p prims M) β) :
    withExpandACache p prims c (liftComp oa (RomSpec p prims M) >>= k) =
      oa >>= fun x => withExpandACache p prims c (k x) := by
  simp only [withExpandACache, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    expandARoImpl_run_liftComp, bind_map_left, map_bind]

/-- Under a cache that holds `ρ ↦ Â`, an `ExpandA` query at `ρ` returns `Â`. -/
theorem withExpandACache_queryExpandA_bind_of_cached {β : Type} (rho : Bytes 32)
    (k : TqMatrix p.k p.l → OracleComp (RomSpec p prims M) β) {c : (ExpandASpec p).QueryCache}
    {aHat : TqMatrix p.k p.l} (hc : c rho = some aHat) :
    withExpandACache p prims c (HasQuery.query (spec := ExpandASpec p) rho >>= k) =
      withExpandACache p prims c (k aHat) := by
  simp only [withExpandACache, StateT.run'_eq,
    expandARoImpl_run_queryExpandA_bind_some p prims _ _ hc]

/-- The simulator's cache only grows: every reachable final cache extends the initial one. -/
private lemma le_of_mem_support_expandARoImpl_run {α : Type} (mx : OracleComp (RomSpec p prims M) α)
    (c : (ExpandASpec p).QueryCache) :
    ∀ z ∈ support ((simulateQ (expandARoImpl p prims (M := M)) mx).run c), c ≤ z.2 := by
  induction mx using OracleComp.inductionOn generalizing c with
  | pure a =>
    intro z hz
    simp_all
  | query_bind t oa ih =>
    intro z hz
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    rcases (mem_support_bind_iff _ _ _).1 hz with ⟨us, hus, hzcont⟩
    refine le_trans ?_ (ih us.1 us.2 z hzcont)
    rcases t with n | q | rho
    · simp only [expandARoImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
        QueryImpl.ofLift_apply, OracleComp.liftM_run_StateT, support_bind, support_pure,
        Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hus
      obtain ⟨_, -, rfl⟩ := hus
      exact le_rfl
    · simp only [expandARoImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, OracleComp.liftM_run_StateT,
        support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hus
      obtain ⟨_, -, rfl⟩ := hus
      exact le_rfl
    · exact QueryImpl.withCaching_cache_le (expandALazy p prims (M := M)) rho c us hus

/-- `simulateToProbComp` runs a lifted `ProbComp` prefix as an ordinary `ProbComp` bind. -/
lemma simulateToProbComp_liftM_bind [DecidableEq prims.High] [DecidableEq M] {α β : Type}
    (oa : ProbComp α) (k : α → OracleComp (unifSpec + HashSpec p prims M) β) :
    simulateToProbComp p prims (M := M) (liftM oa >>= k) =
      oa >>= fun x => simulateToProbComp p prims (M := M) (k x) := by
  simp only [simulateToProbComp, roImpl, simulateQ_bind]
  exact roSim.run'_liftM_bind _ oa _ ∅

variable (nttOps : NTTRingOps)

/-! ### The honest algorithms at the oracle -/

/-- The idealized short key generator at an explicit matrix-expansion function `expandA`: sample
`ρ`, the signing key `K`, and the short secrets `(s₁, s₂)` independently — `(s₁, s₂)` uniform on
the `η`-bounded box — and form `t = expandA(ρ) · s₁ + s₂`. `keygenShort` is this generator at
`prims.expandA` (`keygenShort_eq_keygenShortWith`); the `ExpandA` random-oracle generator
`keygenShortRO` obtains the matrix by an oracle query instead. -/
@[expose] def keygenShortWith (expandA : Bytes 32 → TqMatrix p.k p.l) :
    ProbComp (PublicKey p prims × SecretKey p) := do
  let key ← $ᵗ (Bytes 32)
  let rho ← $ᵗ (Bytes 32)
  let s1 ← sampleShortVec p.l p.eta
  let s2 ← sampleShortVec p.k p.eta
  let t := expandA rho * s1 + s2
  return keyFromMaterial p prims rho key s1 s2 t

/-- The short key generator evaluates `ExpandA` exactly once, at the sampled seed: it is
`keygenShortWith` at `prims.expandA`. -/
theorem keygenShort_eq_keygenShortWith :
    keygenShort p prims nttOps = keygenShortWith p prims nttOps prims.expandA := rfl

/-- The idealized short key generator with `ExpandA` an oracle: `keygenShortWith` with the
matrix obtained by querying `ExpandA` at the sampled seed `ρ`. -/
def keygenShortRO :
    OracleComp (RomSpec p prims M) (PublicKey p prims × SecretKey p) := do
  let key ← (liftM ($ᵗ (Bytes 32)) : OracleComp (RomSpec p prims M) _)
  let rho ← (liftM ($ᵗ (Bytes 32)) : OracleComp (RomSpec p prims M) _)
  let s1 ← (liftM (sampleShortVec p.l p.eta) : OracleComp (RomSpec p prims M) _)
  let s2 ← (liftM (sampleShortVec p.k p.eta) : OracleComp (RomSpec p prims M) _)
  let aHat ← HasQuery.query (spec := ExpandASpec p) rho
  return keyFromMaterial p prims rho key s1 s2 (aHat * s1 + s2)

/-! ### Pinning the oracle algorithms to the scheme

Answering every `ExpandA` query from a fixed table `f` (and forwarding the other two oracles)
turns the oracle algorithms back into the scheme's algorithms at `f`. -/

/-- Answer `ExpandA` queries from the fixed table `f`; forward uniform and `H` queries. -/
def tableImpl (f : Bytes 32 → TqMatrix p.k p.l) :
    QueryImpl (RomSpec p prims M) (OracleComp (unifSpec + HashSpec p prims M)) :=
  QueryImpl.ofLift unifSpec (OracleComp (unifSpec + HashSpec p prims M)) +
    (QueryImpl.ofLift (HashSpec p prims M) (OracleComp (unifSpec + HashSpec p prims M)) +
      (⟨fun rho => (pure (f rho) : OracleComp (unifSpec + HashSpec p prims M) _)⟩ :
        QueryImpl (ExpandASpec p) (OracleComp (unifSpec + HashSpec p prims M))))

/-- With `ExpandA` answered by the table `f`, the oracle key generator is the short key
generator at `f`. -/
theorem simulateQ_tableImpl_keygenShortRO (f : Bytes 32 → TqMatrix p.k p.l) :
    simulateQ (tableImpl p prims (M := M) f) (keygenShortRO p prims nttOps (M := M)) =
      liftM (keygenShortWith p prims nttOps f) := by
  simp [keygenShortRO, keygenShortWith, tableImpl, QueryImpl.simulateQ_add_liftM_left]
  rfl

/-- **The oracle model degenerates to the scheme.** Answering `ExpandA` queries from the
scheme's own `prims.expandA` turns the oracle key generator into `keygenShort`, the key
generator of the short-model security statements. -/
theorem simulateQ_tableImpl_expandA_keygenShortRO :
    simulateQ (tableImpl p prims (M := M) prims.expandA) (keygenShortRO p prims nttOps (M := M)) =
      liftM (keygenShort p prims nttOps) := by
  rw [simulateQ_tableImpl_keygenShortRO, keygenShort_eq_keygenShortWith]

/-- Honest key generation from the empty cache: the four samplers pass through, and the single
`ExpandA` query at the fresh seed `ρ` draws a uniform matrix `Â`. The continuation then starts
from the cache `{ρ ↦ Â}`. -/
private theorem withExpandACache_keygenShortRO_bind {β : Type}
    (K : PublicKey p prims × SecretKey p → OracleComp (RomSpec p prims M) β) :
    withExpandACache p prims ∅ (keygenShortRO p prims nttOps (M := M) >>= K) = (do
      let key ← (liftM ($ᵗ (Bytes 32)) : OracleComp (unifSpec + HashSpec p prims M) _)
      let rho ← (liftM ($ᵗ (Bytes 32)) : OracleComp (unifSpec + HashSpec p prims M) _)
      let s1 ← (liftM (sampleShortVec p.l p.eta) : OracleComp (unifSpec + HashSpec p prims M) _)
      let s2 ← (liftM (sampleShortVec p.k p.eta) : OracleComp (unifSpec + HashSpec p prims M) _)
      let aHat ← (liftM ($ᵗ (TqMatrix p.k p.l)) : OracleComp (unifSpec + HashSpec p prims M) _)
      withExpandACache p prims (programmedAt p rho aHat)
        (K (keyFromMaterial p prims rho key s1 s2 (aHat * s1 + s2)))) := by
  simp only [withExpandACache, keygenShortRO, bind_assoc, StateT.run'_eq,
    expandARoImpl_run_liftM_bind, map_bind, programmedAt]
  simp only [expandARoImpl_run_queryExpandA_bind_none p prims _ _ (QueryCache.empty_apply _),
    pure_bind, map_bind]

variable [DecidableEq prims.High]

/-- Fiat-Shamir-with-aborts verification of the ML-DSA signature with `ExpandA` an oracle: an
absent signature is rejected; on `some (w', z)` the challenge `c̃ = H(msg, w')` and the matrix
`Â = ExpandA(pk.ρ)` are both obtained by oracle queries and `verifyWithMatrix` decides. -/
def verifyRO (pk : PublicKey p prims) (msg : M)
    (σ : Option (Commitment p prims × Response p prims)) :
    OracleComp (RomSpec p prims M) Bool :=
  match σ with
  | none => pure false
  | some (w', z) => do
    let c ← HasQuery.query (spec := HashSpec p prims M) (msg, w')
    let aHat ← HasQuery.query (spec := ExpandASpec p) pk.rho
    pure (verifyWithMatrix p prims nttOps aHat pk w' c z)

/-- Fiat-Shamir-with-aborts verification at an explicit matrix `aHat`, in the two-oracle world of
the signature: the challenge is queried from `H` and `verifyWithMatrix` decides. At
`aHat := ExpandA(pk.ρ)` this is the signature's own `verify` (`verifyAtMatrix_expandA`); the
reductions use it at the matrix they programmed. -/
def verifyAtMatrix (aHat : TqMatrix p.k p.l) (pk : PublicKey p prims) (msg : M)
    (σ : Option (Commitment p prims × Response p prims)) :
    OracleComp (unifSpec + HashSpec p prims M) Bool :=
  match σ with
  | none => pure false
  | some (w', z) => do
    let c ← HasQuery.query (spec := HashSpec p prims M) (msg, w')
    pure (verifyWithMatrix p prims nttOps aHat pk w' c z)

/-- At the honest matrix `ExpandA(pk.ρ)`, `verifyAtMatrix` is the verification algorithm of the
short-model ML-DSA signature `FiatShamirWithAbort (identificationSchemeShort …)`. -/
theorem verifyAtMatrix_expandA [NeZero p.gamma1]
    (hr : GenerableRelation (PublicKey p prims) (SecretKey p) (validKeyPairShort p prims nttOps))
    (maxAttempts : ℕ) (pk : PublicKey p prims) (msg : M)
    (σ : Option (Commitment p prims × Response p prims)) :
    verifyAtMatrix p prims nttOps (prims.expandA pk.rho) pk msg σ =
      (FiatShamirWithAbort (m := OracleComp (unifSpec + HashSpec p prims M))
        (identificationSchemeShort p prims nttOps) hr M maxAttempts).verify pk msg σ := by
  rcases σ with _ | ⟨w', z, h⟩ <;> rfl

/-- `verifyAtMatrix` at `aHat` is the verification algorithm of the Fiat-Shamir-with-aborts
signature of any identification scheme whose verifier at the statement `stmt` is
`verifyWithMatrix` at `aHat` and `pk`. -/
theorem verifyAtMatrix_eq_fiatShamirWithAbort_verify {Stmt Wit PrvState : Type}
    {rel : Stmt → Wit → Bool}
    (ids : IdenSchemeWithAbort Stmt Wit (Commitment p prims) PrvState (CommitHashBytes p)
      (Response p prims) rel)
    (hr : GenerableRelation Stmt Wit rel) (maxAttempts : ℕ) (stmt : Stmt)
    (aHat : TqMatrix p.k p.l) (pk : PublicKey p prims)
    (hverify : ids.verify stmt = verifyWithMatrix p prims nttOps aHat pk) (msg : M)
    (σ : Option (Commitment p prims × Response p prims)) :
    verifyAtMatrix p prims nttOps aHat pk msg σ =
      (FiatShamirWithAbort (m := OracleComp (unifSpec + HashSpec p prims M))
        ids hr M maxAttempts).verify stmt msg σ := by
  rcases σ with _ | ⟨w', z⟩
  · rfl
  · change _ = (do
      let c ← HasQuery.query (spec := HashSpec p prims M) (msg, w')
      pure (ids.verify stmt w' c z))
    rw [hverify]
    rfl

/-- With `ExpandA` answered by the table `f`, the oracle verifier is verification at the matrix
`f pk.ρ`. -/
theorem simulateQ_tableImpl_verifyRO (f : Bytes 32 → TqMatrix p.k p.l) (pk : PublicKey p prims)
    (msg : M) (σ : Option (Commitment p prims × Response p prims)) :
    simulateQ (tableImpl p prims (M := M) f) (verifyRO p prims nttOps pk msg σ) =
      verifyAtMatrix p prims nttOps (f pk.rho) pk msg σ := by
  rcases σ with _ | ⟨w', z⟩ <;> simp [verifyRO, verifyAtMatrix, tableImpl]

/-- **The oracle model degenerates to the scheme.** Answering `ExpandA` queries from the
scheme's own `prims.expandA` turns the oracle verifier into the verification algorithm of the
short-model ML-DSA signature. -/
theorem simulateQ_tableImpl_expandA_verifyRO [NeZero p.gamma1]
    (hr : GenerableRelation (PublicKey p prims) (SecretKey p) (validKeyPairShort p prims nttOps))
    (maxAttempts : ℕ) (pk : PublicKey p prims) (msg : M)
    (σ : Option (Commitment p prims × Response p prims)) :
    simulateQ (tableImpl p prims (M := M) prims.expandA) (verifyRO p prims nttOps pk msg σ) =
      (FiatShamirWithAbort (m := OracleComp (unifSpec + HashSpec p prims M))
        (identificationSchemeShort p prims nttOps) hr M maxAttempts).verify pk msg σ := by
  rw [simulateQ_tableImpl_verifyRO, verifyAtMatrix_expandA]

/-- Under a cache that already holds `pk.ρ ↦ aHat`, the oracle verifier is verification at
`aHat`: its `ExpandA` query is answered from the cache. -/
private lemma withExpandACache_verifyRO_of_cached (pk : PublicKey p prims) (msg : M)
    (σ : Option (Commitment p prims × Response p prims)) {c : (ExpandASpec p).QueryCache}
    {aHat : TqMatrix p.k p.l} (hc : c pk.rho = some aHat) :
    withExpandACache p prims c (verifyRO p prims nttOps pk msg σ) =
      verifyAtMatrix p prims nttOps aHat pk msg σ := by
  rcases σ with _ | ⟨w', z⟩
  · simp [withExpandACache, verifyRO, verifyAtMatrix]
  · simp only [withExpandACache, verifyRO, verifyAtMatrix, StateT.run'_eq,
      expandARoImpl_run_queryHash_bind, expandARoImpl_run_queryExpandA_bind_some p prims _ _ hc,
      simulateQ_pure, StateT.run_pure, map_bind, map_pure]

/-! ### The random-oracle EUF-NMA game -/

/-- The EUF-NMA game of the short-model ML-DSA signature in the `ExpandA` random-oracle model,
over a forging strategy `main` with access to all three oracles: generate a key through
`keygenShortRO`, run `main` on the full public key `(ρ, t₁, t₀)`, and verify the returned
forgery through `verifyRO` using `(ρ, t₁)`.
`ExpandA` is simulated lazily from the empty cache and shared by all three phases; `H` and
uniform sampling are then observed through the signature's own runtime (`simulateToProbComp`).
The game outputs the validity bit. -/
def romNmaExperiment [DecidableEq M]
    (main : FullPublicKey p prims → OracleComp (RomSpec p prims M)
      (M × Option (Commitment p prims × Response p prims))) : ProbComp Bool :=
  simulateToProbComp p prims (M := M) (withExpandACache p prims ∅ (do
    let (pk, sk) ← keygenShortRO p prims nttOps (M := M)
    let (msg, σ) ← main ⟨pk, sk.t0⟩
    verifyRO p prims nttOps pk msg σ))

/-- The EUF-NMA advantage in the `ExpandA` random-oracle model: the `true`-probability of
`romNmaExperiment`. -/
noncomputable def romNmaAdvantage [DecidableEq M]
    (main : FullPublicKey p prims → OracleComp (RomSpec p prims M)
      (M × Option (Commitment p prims × Response p prims))) : ℝ≥0∞ :=
  𝒟[romNmaExperiment p prims nttOps main] {true}

/-- The ROM EUF-NMA advantage is the `true`-probability of `romNmaExperiment`. -/
theorem romNmaAdvantage_def [DecidableEq M]
    (main : FullPublicKey p prims → OracleComp (RomSpec p prims M)
      (M × Option (Commitment p prims × Response p prims))) :
    romNmaAdvantage p prims nttOps main = 𝒟[romNmaExperiment p prims nttOps main] {true} := by
  rw [romNmaAdvantage]

/-! ### The reductions -/

/-- **The uniform-matrix MLWE distinguisher.** Given a challenge `(Â, t)` from
`mldsaMatrixMLWE` (real `Â·s₁ + s₂` versus uniform `t`), sample the seed `ρ` and round `t`
to obtain the full public key `(ρ, t₁, t₀)`. Run the forger with `ExpandA` simulated from the
programmed cache `{ρ ↦ Â}`, then verify its forgery at `Â` through the signature's runtime. -/
def distinguisherBRom [DecidableEq M]
    (main : FullPublicKey p prims → OracleComp (RomSpec p prims M)
      (M × Option (Commitment p prims × Response p prims))) :
    LearningWithErrors.Adversary (mldsaMatrixMLWE p nttOps) :=
  fun (challenge : TqMatrix p.k p.l × RqVec p.k) => do
    let rho ← $ᵗ (Bytes 32)
    let (t1, t0) := prims.power2RoundVec challenge.2
    let pk : PublicKey p prims := ⟨rho, t1⟩
    simulateToProbComp p prims (M := M) (do
      let (msg, σ) ← withExpandACache p prims (programmedAt p rho challenge.1) (main ⟨pk, t0⟩)
      verifyAtMatrix p prims nttOps challenge.1 pk msg σ)

/-- **The uniform-matrix tailored SelfTargetMSIS problem.** The parameters are a uniform matrix
`Â` and a public key `pk = (ρ, Power2Round(t).1)` with uniform `ρ` and uniform `t` — the
uniform-`t` key of the short model with the matrix supplied independently of the seed, as the
`ExpandA` random-oracle model prescribes. Validity is the ML-DSA verifier relation at the
challenge matrix: recover `w' = UseHint(h, Â·z − SampleInBall(c̃)·(t₁·2^d))`, bind it to the
commitment component of the hashed preimage (the self-target binding), and run
`verifyWithMatrix` at `Â`. At `Â = ExpandA(pk.ρ)` this validity predicate is that of the
seed-based `mldsaSTMSISShort` (`mldsaSTMSISShort_isValid_expandA_eq_matrix`). Like
`mldsaSTMSISShort` it is the tailored verifier relation, not the standard SelfTargetMSIS normal
form. -/
def mldsaSTMSISMatrix (M : Type) :
    SelfTargetMSIS.Problem (TqMatrix p.k p.l) (Response p prims) (PublicKey p prims)
      (M × Commitment p prims) (CommitHashBytes p) where
  sampleParams := do
    let aHat ← $ᵗ (TqMatrix p.k p.l)
    let t ← $ᵗ (RqVec p.k)
    let rho ← $ᵗ (Bytes 32)
    return (aHat, ⟨rho, (prims.power2RoundVec t).1⟩)
  isValid := fun aHat pk hashInput cTilde (z, h) =>
    let w' := prims.useHintVec h
        (computeWApprox p prims nttOps aHat (prims.sampleInBall cTilde) z pk.t1)
    decide (hashInput.2 = w') && verifyWithMatrix p prims nttOps aHat pk w' cTilde (z, h)

/-- At the honest matrix `ExpandA(pk.ρ)`, the seed-based tailored problem and the uniform-matrix
tailored problem accept the same solutions. -/
theorem mldsaSTMSISShort_isValid_expandA_eq_matrix [NeZero p.gamma1] (pk : PublicKey p prims)
    (hashInput : M × Commitment p prims) (cTilde : CommitHashBytes p) (zh : Response p prims) :
    (mldsaSTMSISShort p prims nttOps M).isValid (prims.expandA pk.rho) pk hashInput cTilde zh =
      (mldsaSTMSISMatrix p prims nttOps M).isValid (prims.expandA pk.rho) pk hashInput cTilde
        zh := by
  rcases zh with ⟨z, h⟩
  rfl

/-- **The uniform-matrix SelfTargetMSIS extractor.** On parameters `(Â, pk)`, sample a
uniform preimage of `pk.t₁` and round it to obtain `t₀`. Run the forger on the full key
with `ExpandA` simulated from the programmed cache `{pk.ρ ↦ Â}`. Use `extractorC` to query
the experiment's random oracle at the forged preimage and return that preimage and response. -/
noncomputable def extractorCRom [NeZero p.gamma1]
    [Inhabited (Commitment p prims)] [Inhabited (Response p prims)]
    (main : FullPublicKey p prims → OracleComp (RomSpec p prims M)
      (M × Option (Commitment p prims × Response p prims))) :
    SelfTargetMSIS.Adversary (mldsaSTMSISMatrix p prims nttOps M) :=
  ⟨fun params => do
    let t ← (liftM (samplePower2RoundPreimage p prims params.2.t1) :
      OracleComp (unifSpec + HashSpec p prims M) _)
    (extractorC p prims nttOps (fun pk =>
      withExpandACache p prims (programmedAt p pk.rho params.1)
        (main ⟨pk, (prims.power2RoundVec t).2⟩))).run params⟩

/-! ### The hops -/

/-- **Verification reads the programmed matrix.** Once the forger has run from the programmed
cache `{pk.ρ ↦ aHat}`, the oracle verifier's `ExpandA` query is answered by `aHat` — the cache
only grows — so verifying through the shared oracle is equal in distribution to verifying at
`aHat`. -/
private lemma evalDistEq_verifyRO_eq_verifyAtMatrix [DecidableEq M]
    (main : PublicKey p prims → OracleComp (RomSpec p prims M)
      (M × Option (Commitment p prims × Response p prims)))
    (pk : PublicKey p prims) (aHat : TqMatrix p.k p.l) :
    simulateToProbComp p prims (M := M) (withExpandACache p prims
        (programmedAt p pk.rho aHat) (do
          let (msg, σ) ← main pk
          verifyRO p prims nttOps pk msg σ)) =ᵈ
      simulateToProbComp p prims (M := M) (do
          let (msg, σ) ← withExpandACache p prims (programmedAt p pk.rho aHat) (main pk)
          verifyAtMatrix p prims nttOps aHat pk msg σ) := by
  -- Both sides bind over the forger's run from the programmed cache; compare per reachable
  -- forgery-and-cache pair.
  have hsplit : withExpandACache p prims (programmedAt p pk.rho aHat) (do
        let (msg, σ) ← main pk
        verifyRO p prims nttOps pk msg σ) =
      (simulateQ (expandARoImpl p prims (M := M)) (main pk)).run (programmedAt p pk.rho aHat) >>=
        fun z => withExpandACache p prims z.2 (verifyRO p prims nttOps pk z.1.1 z.1.2) := by
    simp only [withExpandACache, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  have hsplit' : (do
        let (msg, σ) ← withExpandACache p prims (programmedAt p pk.rho aHat) (main pk)
        verifyAtMatrix p prims nttOps aHat pk msg σ) =
      (simulateQ (expandARoImpl p prims (M := M)) (main pk)).run (programmedAt p pk.rho aHat) >>=
        fun z => verifyAtMatrix p prims nttOps aHat pk z.1.1 z.1.2 := by
    simp only [withExpandACache, StateT.run'_eq, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def]
  rw [hsplit, hsplit']
  simp only [simulateToProbComp, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine EvalDistEq.bind_congr_of_support _ fun w hw => ?_
  have hw1 : w.1 ∈ support ((simulateQ (expandARoImpl p prims (M := M)) (main pk)).run
      (programmedAt p pk.rho aHat)) := by
    refine support_simulateQ_run'_subset (n := ProbComp) (roImpl p prims (M := M)) _
      (∅ : (M × Commitment p prims →ₒ CommitHashBytes p).QueryCache) ?_
    rw [StateT.run'_eq, support_map]
    exact ⟨w, hw, rfl⟩
  have hc : w.1.2 pk.rho = some aHat :=
    le_of_mem_support_expandARoImpl_run p prims (main pk) _ w.1 hw1
      (programmedAt_self p pk.rho aHat)
  rw [withExpandACache_verifyRO_of_cached p prims nttOps pk w.1.1.1 w.1.1.2 hc]

/-- **The ROM game is the real MLWE branch.** The `ExpandA` random-oracle EUF-NMA game equals
the real branch of the uniform-matrix Module-LWE game against `distinguisherBRom`, exactly: the
honest key generator's first `ExpandA` query at the fresh seed `ρ` draws a uniform matrix and
caches it, which is the programmed cache `{ρ ↦ Â}` at the challenger's uniform `Â`; the key
`t = Â·s₁ + s₂` is the real MLWE sample; and verification through the shared oracle is
verification at `Â` (`evalDistEq_verifyRO_eq_verifyAtMatrix`). -/
theorem romNmaAdvantage_eq_realExperiment [DecidableEq M]
    (main : FullPublicKey p prims → OracleComp (RomSpec p prims M)
      (M × Option (Commitment p prims × Response p prims))) :
    romNmaAdvantage p prims nttOps main =
      𝒟[LearningWithErrors.realExperiment (mldsaMatrixMLWE p nttOps)
        (distinguisherBRom p prims nttOps main)] {true} := by
  rw [romNmaAdvantage, romNmaExperiment, withExpandACache_keygenShortRO_bind]
  simp only [simulateToProbComp_liftM_bind, LearningWithErrors.realExperiment,
    LearningWithErrors.distr, mldsaMatrixMLWE, distinguisherBRom, bind_assoc, pure_bind,
    keyFromMaterial]
  apply congrArg (fun μ : MeasureTheory.Measure Bool => μ {true})
  -- Strip the unused signing-key draw, then align the draw orders: `ρ` moves inward past
  -- `s₁`, `s₂`, `Â` on the game side and `Â` moves inward past `s₁`, `s₂` on the MLWE side.
  rw [OracleComp.evalDist_bind_const]
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ (Bytes 32)) (sampleShortVec p.l p.eta),
    OracleComp.evalDist_bind_bind_swap ($ᵗ (TqMatrix p.k p.l)) (sampleShortVec p.l p.eta)]
  refine evalDist_bind_congr _ _ _ fun s1 => ?_
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ (Bytes 32)) (sampleShortVec p.k p.eta),
    OracleComp.evalDist_bind_bind_swap ($ᵗ (TqMatrix p.k p.l)) (sampleShortVec p.k p.eta)]
  refine evalDist_bind_congr _ _ _ fun s2 => ?_
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ (Bytes 32)) ($ᵗ (TqMatrix p.k p.l))]
  refine evalDist_bind_congr _ _ _ fun aHat => ?_
  refine evalDist_bind_congr _ _ _ fun rho => ?_
  let (t1, t0) := prims.power2RoundVec (aHat * s1 + s2)
  exact (evalDistEq_verifyRO_eq_verifyAtMatrix p prims nttOps (fun pk => main ⟨pk, t0⟩)
    ⟨rho, t1⟩ aHat).evalDist_eq

/-- **Per-key STMSIS read-back comparison at an explicit matrix.** For a fixed public key `pk`
and matrix `aHat`, the forge-and-verify tail at `aHat` (run through `simulateToProbComp`) accepts
no more often than the SelfTargetMSIS experiment tail of `extractorC` at the parameters
`(aHat, pk)` with `mldsaSTMSISMatrix` validity. Both tails simulate `main pk` against the same
random oracle from the empty cache; an aborting forgery contributes weight `0`; on
`some (w', (z, h))` both branches issue the same `H(msg, w')` query, whose cached answer the
STMSIS experiment reads back before `isValid` recovers the commitment, binds it to the preimage
component `w'`, and runs the identical verifier at `aHat`. -/
private theorem stmsis_tail_le_matrix [DecidableEq M] [NeZero p.gamma1]
    [Inhabited (Commitment p prims)] [Inhabited (Response p prims)]
    (aHat : TqMatrix p.k p.l)
    (main : PublicKey p prims →
      OracleComp (unifSpec + (M × Commitment p prims →ₒ CommitHashBytes p))
        (M × Option (Commitment p prims × Response p prims)))
    (pk : PublicKey p prims) :
    𝒟[simulateToProbComp p prims (M := M) (do
        let (msg, σ) ← main pk
        verifyAtMatrix p prims nttOps aHat pk msg σ)] {true} ≤
      𝒟[do
        let ((hashInput, response), cache) ←
          (simulateQ (roImpl p prims (M := M))
            ((extractorC p prims nttOps main).run (aHat, pk))).run ∅
        match cache hashInput with
        | some hashOutput =>
            pure ((mldsaSTMSISMatrix p prims nttOps M).isValid aHat pk hashInput hashOutput
              response)
        | none => pure false] {true} :=
  stmsis_tail_le_of_verify_imp_valid p prims nttOps aHat pk main
    (verifyAtMatrix p prims nttOps aHat pk) (verifyWithMatrix p prims nttOps aHat pk)
    ((mldsaSTMSISMatrix p prims nttOps M).isValid aHat pk)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun msg w' c ⟨z, h⟩ hverify => by
      simp only [mldsaSTMSISMatrix, verifyWithMatrix] at hverify ⊢
      revert hverify
      grind)

/-- **The uniform MLWE branch is bounded by SelfTargetMSIS.** The uniform branch of the
uniform-matrix Module-LWE game against `distinguisherBRom` — a uniform matrix, a uniform `t`, a
self-chosen seed — supplies the parameter distribution of `mldsaSTMSISMatrix`. Sampling a
preimage of `t₁` preserves the joint law of the high and low halves given to the forger.
For each full key, `stmsis_tail_le_matrix` compares verification at the challenge matrix to
the extractor's read-back tail. -/
theorem randomExperiment_le_stmsis_rom [DecidableEq M] [NeZero p.gamma1]
    [Inhabited (Commitment p prims)] [Inhabited (Response p prims)]
    (main : FullPublicKey p prims → OracleComp (RomSpec p prims M)
      (M × Option (Commitment p prims × Response p prims))) :
    𝒟[LearningWithErrors.randomExperiment (mldsaMatrixMLWE p nttOps)
        (distinguisherBRom p prims nttOps main)] {true} ≤
      SelfTargetMSIS.advantage (extractorCRom p prims nttOps main) := by
  classical
  rw [SelfTargetMSIS.advantage, SelfTargetMSIS.experiment]
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr,
    mldsaMatrixMLWE, distinguisherBRom, mldsaSTMSISMatrix, bind_assoc, pure_bind]
  refine OracleComp.evalDist_bind_apply_mono_of_support (spec := unifSpec) _ _ _
    (measurableSet_singleton true) fun aHat _ => ?_
  -- Fix the seed before comparing the two ways of sampling the rounded key.
  simp only [OracleComp.evalDist_bind_bind_swap ($ᵗ (RqVec p.k)) ($ᵗ (Bytes 32))]
  refine OracleComp.evalDist_bind_apply_mono_of_support (spec := unifSpec) _ _ _
    (measurableSet_singleton true) fun rho _ => ?_
  let tail (t1 : Vector prims.Power2High p.k) (t : RqVec p.k) : ProbComp Bool :=
    let pk : PublicKey p prims := ⟨rho, t1⟩
    simulateToProbComp p prims (M := M) (do
      let (msg, σ) ← withExpandACache p prims (programmedAt p rho aHat)
        (main ⟨pk, (prims.power2RoundVec t).2⟩)
      verifyAtMatrix p prims nttOps aHat pk msg σ)
  change 𝒟[($ᵗ (RqVec p.k)) >>= fun t => tail (prims.power2RoundVec t).1 t] {true} ≤ _
  rw [← evalDist_bind_samplePower2RoundPreimage p prims tail]
  refine OracleComp.evalDist_bind_apply_mono_of_support (spec := unifSpec) _ _ _
    (measurableSet_singleton true) fun t _ => ?_
  simp only [extractorCRom, simulateQ_bind, StateT.run_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, bind_assoc]
  refine OracleComp.evalDist_bind_apply_mono_of_support (spec := unifSpec) _ _ _
    (measurableSet_singleton true) fun t' _ => ?_
  convert stmsis_tail_le_matrix p prims nttOps aHat
    (fun pk => withExpandACache p prims (programmedAt p pk.rho aHat)
      (main ⟨pk, (prims.power2RoundVec t').2⟩))
    ⟨rho, (prims.power2RoundVec t).1⟩ using 2
  rw [roImpl, OracleSpec.romImpl, unifFwdImpl]
  apply congrArg (fun mx : ProbComp Bool => 𝒟[mx])
  refine bind_congr fun x => ?_
  obtain ⟨⟨hashInput, response⟩, cache⟩ := x
  dsimp only
  cases cache hashInput <;> rfl

/-- **EUF-NMA security of the commitment-carrying short-model ML-DSA signature with `ExpandA` a
programmed random oracle.**

For every forging strategy `main` that receives the full public key and has access to uniform
sampling, the commitment hash `H`, and the `ExpandA` oracle, the uniform-matrix Module-LWE
reduction `B = distinguisherBRom main` and the uniform-matrix tailored SelfTargetMSIS reduction
`C = extractorCRom main` satisfy

  `Adv^{EUF-NMA}_{ROM}(main) ≤ Adv^{MLWE}(B) + Adv^{SelfTargetMSIS}(C)`.

Both reductions program the `ExpandA` oracle at a self-chosen seed with the matrix received from
their challenger and simulate it lazily elsewhere. The ROM game is exactly the real MLWE branch
(`romNmaAdvantage_eq_realExperiment`), the real branch
is at most the uniform branch plus the MLWE advantage, and the uniform branch is bounded by the
SelfTargetMSIS advantage (`randomExperiment_le_stmsis_rom`). There is no idealization slack and no
hypothesis beyond the forger; the hardness problems are the literature's uniform-matrix MLWE and
the tailored ML-DSA verifier relation at a uniform matrix. -/
theorem nma_security_rom [DecidableEq M] [NeZero p.gamma1]
    [Inhabited (Commitment p prims)] [Inhabited (Response p prims)]
    (main : FullPublicKey p prims → OracleComp (RomSpec p prims M)
      (M × Option (Commitment p prims × Response p prims))) :
    romNmaAdvantage p prims nttOps main ≤
      LearningWithErrors.advantage (mldsaMatrixMLWE p nttOps)
        (distinguisherBRom p prims nttOps main) +
        SelfTargetMSIS.advantage (extractorCRom p prims nttOps main) := by
  rw [romNmaAdvantage_eq_realExperiment, NoisyLearning.advantage_eq_boolDist]
  refine (MeasureTheory.Measure.apply_true_le_add_boolDist _
    𝒟[LearningWithErrors.randomExperiment (mldsaMatrixMLWE p nttOps)
      (distinguisherBRom p prims nttOps main)]).trans ?_
  rw [add_comm]
  exact add_le_add le_rfl (randomExperiment_le_stmsis_rom p prims nttOps main)

/-! ### Forgers that read the matrix at the public seed

A forger built from a two-oracle forger `forge Â fpk` that takes the matrix as an argument
queries `ExpandA` once, at the seed of its key, and runs `forge` at the answer. In the ROM
game that answer is the uniform matrix of key generation, and the verifier reads the same
matrix back from the cache. -/

/-- Under the cache `{pk.ρ ↦ Â}`, the forger that reads `ExpandA(pk.ρ)` and then runs a lifted
two-oracle forger, followed by the oracle verifier, is that forger at `Â` followed by
verification at `Â`. The lifted forger leaves the cache unchanged. -/
private lemma withExpandACache_programmedAt_queryExpandA_liftComp_verifyRO
    (forge : TqMatrix p.k p.l → FullPublicKey p prims →
      OracleComp (unifSpec + HashSpec p prims M)
        (M × Option (Commitment p prims × Response p prims)))
    (pk : PublicKey p prims) (t0 : RqVec p.k) (aHat : TqMatrix p.k p.l) :
    withExpandACache p prims (programmedAt p pk.rho aHat) (do
        let A ← HasQuery.query (spec := ExpandASpec p) pk.rho
        let x ← liftComp (forge A ⟨pk, t0⟩) (RomSpec p prims M)
        verifyRO p prims nttOps pk x.1 x.2) = (do
      let x ← forge aHat ⟨pk, t0⟩
      verifyAtMatrix p prims nttOps aHat pk x.1 x.2) := by
  rw [withExpandACache_queryExpandA_bind_of_cached p prims _ _ (programmedAt_self p _ aHat),
    withExpandACache_liftComp_bind]
  refine bind_congr fun x => ?_
  exact withExpandACache_verifyRO_of_cached p prims nttOps _ _ _ (programmedAt_self p _ aHat)

/-- **A forger that reads `ExpandA` at the public seed plays a uniform-matrix game.** Let
`forge Â fpk` be a two-oracle forger that receives the matrix as an argument. The ROM game
against the forger that queries `ExpandA(fpk.ρ)` and runs `forge` at the answer is equal in
distribution to the following game: draw a uniform `Â`, generate short keys at `Â` with
`keygenShortWith`, run `forge Â` on the full public key, and verify at `Â` through the
signature's runtime. Key generation's `ExpandA` query at the fresh seed is the uniform draw,
the forger's query and the verifier's query read the cached `Â`, and the remaining samplers
commute with that draw. -/
theorem romNmaExperiment_evalDistEq_uniformMatrix [DecidableEq M]
    (forge : TqMatrix p.k p.l → FullPublicKey p prims →
      OracleComp (unifSpec + HashSpec p prims M)
        (M × Option (Commitment p prims × Response p prims))) :
    romNmaExperiment p prims nttOps (fun fpk => do
        let aHat ← HasQuery.query (spec := ExpandASpec p) fpk.pk.rho
        liftComp (forge aHat fpk) (RomSpec p prims M)) =ᵈ
      (do
        let aHat ← $ᵗ (TqMatrix p.k p.l)
        let (pk, sk) ← keygenShortWith p prims nttOps (fun _ => aHat)
        simulateToProbComp p prims (M := M) (do
          let (msg, σ) ← forge aHat ⟨pk, sk.t0⟩
          verifyAtMatrix p prims nttOps aHat pk msg σ)) := by
  rw [romNmaExperiment, withExpandACache_keygenShortRO_bind]
  simp only [simulateToProbComp_liftM_bind, keygenShortWith, bind_assoc, pure_bind]
  -- Move the matrix draw past the signing key, the seed and both short secrets.
  refine EvalDistEq.trans ?_
    (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ (Bytes 32)) ($ᵗ (TqMatrix p.k p.l)) _)
  refine EvalDistEq.bind_right _ fun key => ?_
  refine EvalDistEq.trans ?_
    (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ (Bytes 32)) ($ᵗ (TqMatrix p.k p.l)) _)
  refine EvalDistEq.bind_right _ fun rho => ?_
  refine EvalDistEq.trans ?_
    (OracleComp.EvalDistEq.bind_bind_swap (sampleShortVec p.l p.eta) ($ᵗ (TqMatrix p.k p.l)) _)
  refine EvalDistEq.bind_right _ fun s1 => ?_
  refine EvalDistEq.trans ?_
    (OracleComp.EvalDistEq.bind_bind_swap (sampleShortVec p.k p.eta) ($ᵗ (TqMatrix p.k p.l)) _)
  refine EvalDistEq.bind_right _ fun s2 => ?_
  refine EvalDistEq.bind_right _ fun aHat => ?_
  let ks := keyFromMaterial p prims rho key s1 s2 (aHat * s1 + s2)
  change simulateToProbComp p prims
    (withExpandACache p prims (programmedAt p ks.1.rho aHat) _) =ᵈ _
  rw [withExpandACache_programmedAt_queryExpandA_liftComp_verifyRO p prims nttOps forge
    ks.1 ks.2.t0 aHat]

end ExpandAOracle

end NMA

end MLDSA
