/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.CryptoFoundations.HardnessAssumptions.HardRelation
public import VCVio.CryptoFoundations.IdenSchemeWithAbort
public import VCVio.CryptoFoundations.SignatureAlg
public import ToMathlib.MeasureTheory.Measure.Bool
public import VCVio.OracleComp.Coercions.Add.Basic
public import VCVio.OracleComp.HasQuery.Basic
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.ProbCompLift
public import PolyFun.Control.Monad.Measure.SemanticsVia
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Measure.GiryMonad

/-!
# Fiat-Shamir-with-aborts transform

This file defines the Fiat-Shamir-with-aborts transform, the variant of Fiat-Shamir used by
lattice signature schemes such as ML-DSA. It turns an identification scheme whose prover may
abort (`IdenSchemeWithAbort`) into a signature scheme in the random-oracle model. To sign `msg`,
the signer repeats up to `maxAttempts` times: commit to get `w'`, query the random oracle on
`(msg, w')` for a challenge, and try to respond. It returns the first attempt that does not
abort, or `none` if every attempt aborts. Verification rejects `none` and otherwise queries the
random oracle on `(msg, w')` and runs the identification verifier.

Cost accounting, expected query costs and the EUF-CMA security theorem are in
`VCVio.CryptoFoundations.FiatShamir.WithAbort.Cost`,
`VCVio.CryptoFoundations.FiatShamir.WithAbort.ExpectedCost` and
`VCVio.CryptoFoundations.FiatShamir.WithAbort.Security`.

## Main definitions

* `fsAbortSignAttempt`: one commit, hash and respond attempt, returning the commitment and an
  optional response.
* `fsAbortSignLoop`: up to `n` attempts, returning the first one that does not abort.
* `FiatShamirWithAbort ids hr M maxAttempts`: the signature scheme, with signatures in
  `Option (Commit × Resp)`.
* `FiatShamirWithAbort.inROM`: the scheme in `OracleComp (unifSpec + (M × Commit →ₒ Chal))`.
* `FiatShamirWithAbort.runtime M`: the random-oracle semantics, a lazily sampled random oracle
  started from the empty cache.

## Main statements

* `FiatShamirWithAbort.fsAbortSignLoop_cache_invariant`: when the signing loop returns
  `some (w, z)`, the random-oracle cache holds a challenge at `(msg, w)` under which `(w, z)`
  verifies.
* `FiatShamirWithAbort.correct`: if the identification scheme is complete and signing aborts
  with probability at most `δ` for every valid key pair and message, the key generation, signing
  and verification run accepts with probability at least `1 - δ`.

## References

- Barbosa et al., *Fixing and Mechanizing the Security Proof of Fiat-Shamir
  with Aborts and Dilithium*, CRYPTO 2023 (ePrint 2023/246)
- EasyCrypt `FSabort.eca`, `SimplifiedScheme.ec`
- NIST FIPS 204, Algorithms 2 (ML-DSA.Sign), 3 (ML-DSA.Verify) and 7 (ML-DSA.Sign_internal),
  and Appendix C (Loop Bounds)
-/

@[expose] public section

universe u v

open MeasureTheory OracleComp OracleSpec

variable {Stmt Wit Commit PrvState Chal Resp : Type}
  {rel : Stmt → Wit → Bool}

/-- One signing attempt for the Fiat-Shamir-with-aborts transform.

This performs a single commit-hash-respond cycle and returns the public commitment together with
either a response or an abort marker. Unlike `fsAbortSignLoop`, it never retries. -/
def fsAbortSignAttempt (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel)
    {m : Type → Type v} [Monad m]
    (M : Type) [MonadLiftT ProbComp m] [HasQuery (M × Commit →ₒ Chal) m]
    (pk : Stmt) (sk : Wit) (msg : M) : m (Commit × Option Resp) := do
  let (w', st) ← (monadLift (ids.commit pk sk : ProbComp _) : m _)
  let c ← HasQuery.query (spec := (M × Commit →ₒ Chal)) (msg, w')
  let oz ← (monadLift (ids.respond pk sk st c : ProbComp _) : m _)
  pure (w', oz)

/-- Signing retry loop with early return for the Fiat-Shamir with aborts transform.

Tries up to `n` commit-hash-respond cycles:
1. Commit to get `(w', st)`
2. Hash `(msg, w')` via the random oracle to get challenge `c`
3. Attempt to respond; if `some z`, return immediately; if `none` (abort), decrement
   the counter and retry.

Returns `none` only when all `n` attempts abort. -/
def fsAbortSignLoop (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel)
    {m : Type → Type v} [Monad m]
    (M : Type) [MonadLiftT ProbComp m] [HasQuery (M × Commit →ₒ Chal) m]
    (pk : Stmt) (sk : Wit) (msg : M) : ℕ → m (Option (Commit × Resp))
  | 0 => return none
  | n + 1 => do
    let (w', oz) ← fsAbortSignAttempt ids M pk sk msg
    match oz with
    | some z => return some (w', z)
    | none => fsAbortSignLoop ids M pk sk msg n

/-- The Fiat-Shamir with aborts transform applied to an identification scheme with aborts.
Produces a signature scheme in the random oracle model.

The signing algorithm runs `fsAbortSignLoop` (up to `maxAttempts` iterations) with
early return on the first non-aborting response.

The type parameters are:
- `M`: message space
- `Commit`: public commitment (included in signature for verification)
- `Chal`: challenge space (range of the hash/random oracle)
- `Resp`: response space
- `Stmt` / `Wit`: statement / witness (= public key / secret key) -/
def FiatShamirWithAbort
    {m : Type → Type v} [Monad m]
    (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel)
    (hr : GenerableRelation Stmt Wit rel) (M : Type)
    [MonadLiftT ProbComp m] [HasQuery (M × Commit →ₒ Chal) m]
    (maxAttempts : ℕ) :
    SignatureAlg m (M := M) (PK := Stmt) (SK := Wit) (S := Option (Commit × Resp)) where
  keygen := monadLift hr.gen
  sign := fun pk sk msg => fsAbortSignLoop ids M pk sk msg maxAttempts
  verify := fun pk msg sig => do
    match sig with
    | none => return false
    | some (w', z) =>
      let c ← HasQuery.query (spec := (M × Commit →ₒ Chal)) (msg, w')
      pure (ids.verify pk w' c z)

namespace FiatShamirWithAbort

/-- The Fiat-Shamir-with-aborts signature scheme in the random oracle model: the transform
instantiated in `OracleComp (unifSpec + (M × Commit →ₒ Chal))`, whose hash queries `runtime M`
answers with a lazily sampled random oracle. -/
abbrev inROM (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel)
    (hr : GenerableRelation Stmt Wit rel) (M : Type) (maxAttempts : ℕ) :
    SignatureAlg (OracleComp (unifSpec + (M × Commit →ₒ Chal)))
      (M := M) (PK := Stmt) (SK := Wit) (S := Option (Commit × Resp)) :=
  FiatShamirWithAbort (m := OracleComp (unifSpec + (M × Commit →ₒ Chal))) ids hr M maxAttempts

section runtime

variable (M : Type) [DecidableEq M] [DecidableEq Commit] [SampleableType Chal]

/-- The random-oracle semantics of the Fiat-Shamir-with-aborts scheme: uniform sampling, and a
lazily sampled random oracle for the hash queries, started from the empty cache. -/
noncomputable def runtime : ProbCompRuntime (OracleComp (unifSpec + (M × Commit →ₒ Chal))) :=
  ProbCompRuntime.rom (M × Commit →ₒ Chal)

/-- Under `runtime M`, the distribution of `oa` is the output distribution of the lazy
random-oracle simulation of `oa` started from the empty cache. -/
lemma runtime_evalDist_eq_simulateQ_run'
    {α : Type} [MeasurableSpace α]
    (oa : OracleComp (unifSpec + (M × Commit →ₒ Chal)) α) :
    (runtime M).evalDist oa = 𝒟[(simulateQ (M × Commit →ₒ Chal).romImpl oa).run' ∅] :=
  rfl

/-- Under `runtime M`, a lifted `ProbComp` prefix `liftM oa >>= rest` has the distribution of
`oa` followed by the distribution of `rest x` for each outcome `x`. -/
lemma runtime_evalDist_bind_liftComp
    {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    (oa : ProbComp α)
    (rest : α → OracleComp (unifSpec + (M × Commit →ₒ Chal)) β) :
    (runtime M).evalDist (liftM oa >>= rest) =
      MeasureTheory.Measure.bind 𝒟[oa] fun x => (runtime M).evalDist (rest x) :=
  ProbCompRuntime.rom_evalDist_bind_liftM ∅ oa rest

end runtime

section correctness

variable (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (M : Type)
  [DecidableEq M] [DecidableEq Commit] [SampleableType Chal]

/-- When the simulated signing loop produces `some (w, z)`, the random-oracle cache
contains a challenge `c` at `(msg, w)` satisfying `ids.verify pk w c z = true`.

This is proved by induction on the loop counter: each abort iteration preserves the
invariant (the cache only grows), and a successful iteration writes exactly the challenge
used in verification. -/
lemma fsAbortSignLoop_cache_invariant
    (hc : ids.Complete) {pk : Stmt} {sk : Wit} (hrel : rel pk sk = true)
    (msg : M) (n : ℕ) (s₀ : (M × Commit →ₒ Chal).QueryCache)
    (w : Commit) (z : Resp) (s : (M × Commit →ₒ Chal).QueryCache)
    (hsup : (some (w, z), s) ∈ support
      ((simulateQ ((M × Commit →ₒ Chal).romImpl)
        (fsAbortSignLoop ids M pk sk msg n)).run s₀)) :
    ∃ c : Chal, s (msg, w) = some c ∧ ids.verify pk w c z = true := by
  set impl := (M × Commit →ₒ Chal).romImpl
  have hSimQuery : ∀ (q : M × Commit),
      simulateQ impl (HasQuery.query q) =
        (randomOracle : QueryImpl (M × Commit →ₒ Chal) _) q :=
    roSim.simulateQ_HasQuery_query _
  induction n generalizing s₀ with
  | zero =>
    simp [fsAbortSignLoop, StateT.run_pure] at hsup
  | succ n ih =>
    simp only [fsAbortSignLoop, simulateQ_bind] at hsup
    rw [StateT.run_bind] at hsup
    obtain ⟨⟨⟨w_a, oz⟩, s₁⟩, h_attempt, h_rest⟩ :=
      (mem_support_bind_iff _ _ _).mp hsup
    cases oz with
    | none => exact ih s₁ (by simpa using h_rest)
    | some z_a =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (some (w, z), s) = (some (w_a, z_a), s₁) := by simpa using h_rest
      simp only [fsAbortSignAttempt, simulateQ_bind, hSimQuery, simulateQ_pure,
        StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at h_attempt
      obtain ⟨⟨⟨w_cm, st⟩, s_cm⟩, h_commit, ⟨c_q, s_ro⟩, h_query,
        ⟨oz_r, s_resp⟩, h_respond, ⟨rfl, rfl⟩, rfl⟩ := h_attempt
      change _ ∈ support ((simulateQ impl (liftM (ids.commit pk sk))).run s₀) at h_commit
      rw [roSim.run_liftM, support_map] at h_commit
      obtain ⟨⟨w_c, st_c⟩, h_cm_mem, h_cm_eq⟩ := h_commit
      simp only [Prod.mk.injEq] at h_cm_eq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h_cm_eq
      change _ ∈ support ((simulateQ impl
        (liftM (ids.respond pk sk st_c c_q))).run s_ro) at h_respond
      rw [roSim.run_liftM, support_map] at h_respond
      obtain ⟨_, h_rsp_mem, rfl, rfl⟩ := h_respond
      refine ⟨c_q, ?_, ?_⟩
      · rw [randomOracle] at h_query
        exact QueryImpl.withCaching_run_caches _ _ _ _ h_query
      · apply ids.verify_of_complete hc hrel
        rw [IdenSchemeWithAbort.honestExecution, support_bind]
        refine Set.mem_iUnion₂.mpr ⟨(w_c, st_c), h_cm_mem, ?_⟩
        rw [support_bind]
        refine Set.mem_iUnion₂.mpr ⟨c_q, mem_support_uniformSample _, ?_⟩
        simp only [support_bind, Set.mem_iUnion₂,
          support_pure, Set.mem_singleton_iff]
        exact ⟨some z, h_rsp_mem, by simp [Option.map]⟩

/-- When the random-oracle cache already contains the challenge for `(msg, w)`,
verification of signature `(w, z)` deterministically returns `true`. -/
lemma verify_eq_true_of_cached
    (pk : Stmt) (msg : M) (maxAttempts : ℕ) (w : Commit) (z : Resp)
    (cache : (M × Commit →ₒ Chal).QueryCache)
    (c : Chal) (hcached : cache (msg, w) = some c)
    (hverify : ids.verify pk w c z = true) :
    (simulateQ ((M × Commit →ₒ Chal).romImpl)
      ((FiatShamirWithAbort.inROM ids hr M maxAttempts).verify pk msg (some (w, z)))).run' cache =
    (pure true : ProbComp Bool) := by
  simp [FiatShamirWithAbort, hcached, hverify]

/-- For a fixed valid key pair, verification fails only when signing aborts: the probability
that simulated keygen-free signing-then-verification returns `false` is bounded by the
probability that signing alone returns `none`. -/
lemma prEvent_false_signVerify_le_prEvent_none_sign
    (hc : ids.Complete) {pk : Stmt} {sk : Wit} (hrel : rel pk sk = true)
    (msg : M) (maxAttempts : ℕ) :
    letI sigAlg := FiatShamirWithAbort.inROM ids hr M maxAttempts
    Pr{
      let b ← (simulateQ ((M × Commit →ₒ Chal).romImpl) (do
        let sig ← sigAlg.sign pk sk msg
        sigAlg.verify pk msg sig)).run' ∅}[b = false] ≤
    Pr{
      let sig ← (simulateQ ((M × Commit →ₒ Chal).romImpl)
        (sigAlg.sign pk sk msg)).run' ∅}[sig = none] := by
  set impl := (M × Commit →ₒ Chal).romImpl
  set sigAlg := FiatShamirWithAbort.inROM ids hr M maxAttempts
  set S := (simulateQ impl (sigAlg.sign pk sk msg)).run ∅
  have hSV : (simulateQ impl (do
        let sig ← sigAlg.sign pk sk msg
        sigAlg.verify pk msg sig)).run' ∅ = S >>= fun p ↦
      (simulateQ impl (sigAlg.verify pk msg p.1)).run' p.2 := by
    rw [simulateQ_bind, StateT.run'_bind']
  rw [hSV,
    show (simulateQ impl (sigAlg.sign pk sk msg)).run' ∅ = Prod.fst <$> S from rfl,
    prEvent_def, prEvent_def, map_bind, Functor.map_map]
  conv_rhs => rw [map_eq_bind_pure_comp]
  apply OracleComp.evalDist_bind_apply_mono_of_support S _ _ (measurableSet_singleton True)
  intro p hmem
  cases hp : p.1 with
  | none => simp [sigAlg, FiatShamirWithAbort, hp]
  | some wz =>
      obtain ⟨w', z⟩ := wz
      obtain ⟨c₀, hcached, hverify⟩ := fsAbortSignLoop_cache_invariant ids M hc hrel
        msg maxAttempts ∅ w' z p.2
        (by rwa [show p = (p.1, p.2) from rfl, hp] at hmem)
      rw [verify_eq_true_of_cached ids hr M pk msg maxAttempts
        w' z p.2 c₀ hcached hverify]
      simp

/-- Correctness of the Fiat-Shamir with aborts signature scheme: the canonical
keygen-sign-verify execution succeeds with probability at least `1 - δ`, where `δ` bounds
the per-key probability that signing aborts (returns `none`).

When the underlying IDS is complete, any non-aborting signature verifies correctly (by RO
consistency and `IdenSchemeWithAbort.verify_of_complete`). So the only source of
verification failure is signing abort, and the completeness error equals the abort probability.

The hypothesis `h_abort` bounds the abort probability for each valid key pair separately.
The bound concerns the stateful random-oracle execution, including its persistent cache.
A one-attempt power formula for a stateless handler does not by itself establish this bound.

Unlike the CRYPTO 2023 paper and EasyCrypt formalization (which use an unbounded signing loop
and do not state a correctness theorem), this formulation bounds the loop at `maxAttempts`
iterations. FIPS 204 Algorithm 7 (ML-DSA.Sign_internal) also loops without a bound, and its
Appendix C allows an implementation to bound the loop at no fewer than 814 iterations. -/
theorem correct
    (hc : ids.Complete) (maxAttempts : ℕ) (δ : ENNReal)
    (h_abort : ∀ (pk : Stmt) (sk : Wit), rel pk sk = true →
      ∀ msg : M,
        (runtime M).evalDist (do
          let sig ← (FiatShamirWithAbort.inROM ids hr M maxAttempts).sign pk sk msg
          pure sig.isNone) {true} ≤ δ) :
    SignatureAlg.Complete
      (FiatShamirWithAbort.inROM ids hr M maxAttempts) (runtime M) δ := by
  intro msg
  let impl := (M × Commit →ₒ Chal).romImpl
  set sigAlg := FiatShamirWithAbort.inROM ids hr M maxAttempts
  set signVerify : Stmt → Wit → ProbComp Bool := fun pk sk =>
    StateT.run' (simulateQ impl (do
      let sig ← sigAlg.sign pk sk msg
      sigAlg.verify pk msg sig)) ∅
  set signOnly : Stmt → Wit → ProbComp (Option (Commit × Resp)) := fun pk sk =>
    StateT.run' (simulateQ impl (sigAlg.sign pk sk msg)) ∅
  suffices hRewrite :
      (runtime M).evalDist (do
        let (pk, sk) ← sigAlg.keygen
        let sig ← sigAlg.sign pk sk msg
        sigAlg.verify pk msg sig) =
      𝒟[do
        let (pk, sk) ← hr.gen
        signVerify pk sk] by
    rw [hRewrite]
    apply OracleComp.le_evalDist_bind_apply_of_support hr.gen
      (fun key ↦ signVerify key.1 key.2) (measurableSet_singleton true)
    intro ⟨pk, sk⟩ hmem
    have hrel : rel pk sk = true := hr.gen_sound pk sk hmem
    have habort := h_abort pk sk hrel msg
    have hAbortEval : (runtime M).evalDist (do
          let sig ← sigAlg.sign pk sk msg
          pure sig.isNone) = 𝒟[do
          let sig ← signOnly pk sk
          pure sig.isNone] := by
      rw [runtime_evalDist_eq_simulateQ_run']
      congr 1
      simp [signOnly, impl, StateT.run'_eq]
    rw [hAbortEval] at habort
    have habort' : Pr{let sig ← signOnly pk sk}[sig = none] ≤ δ := by
      rw [prEvent_eq_evalDist_decide]
      have hbool : ∀ sig : Option (Commit × Resp), decide (sig = none) = sig.isNone := by
        intro sig
        cases sig <;> simp
      simpa only [hbool] using habort
    have hfalse : 𝒟[signVerify pk sk] {false} ≤
        Pr{let sig ← signOnly pk sk}[sig = none] := by
      rw [← prEvent_eq_evalDist_singleton]
      exact prEvent_false_signVerify_le_prEvent_none_sign ids hr M hc hrel
        msg maxAttempts
    calc
      1 - δ ≤ 1 - Pr{let sig ← signOnly pk sk}[sig = none] :=
        tsub_le_tsub_left habort' 1
      _ ≤ 1 - 𝒟[signVerify pk sk] {false} := tsub_le_tsub_left hfalse 1
      _ = 𝒟[signVerify pk sk] {true} := by
        rw [← Measure.apply_true_add_apply_false_eq_one 𝒟[signVerify pk sk],
          ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
  rw [runtime_evalDist_eq_simulateQ_run']
  simp only [sigAlg, signVerify, FiatShamirWithAbort, simulateQ_bind]
  congr 1
  rw [roSim.run'_liftM_bind]

end correctness

end FiatShamirWithAbort
