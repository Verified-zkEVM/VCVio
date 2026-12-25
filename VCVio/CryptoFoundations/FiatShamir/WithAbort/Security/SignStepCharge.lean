/-
Copyright (c) 2026 Quang Dao, Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Oleksandr Vovkotrub
-/

module

public import VCVio.CryptoFoundations.FiatShamir.WithAbort.Security.ValueFreeCharge

/-!
# EUF-CMA for Fiat-Shamir with aborts: SignStepCharge

The per-signing-step coincidence charges: the constant-length body charge of
`ghostSignDrawBody` (its `succ` step and the continuation form), and the charge of a
signing step of the read-recording run against the read multiplicity of its rejected draws.

Part of the CMA-to-NMA security development for the Fiat-Shamir-with-aborts
transform; `VCVio.CryptoFoundations.FiatShamir.WithAbort.Security` assembles
the headline `euf_cma_to_nma` and holds the overview docstring.
-/


public section

universe u v

open OracleComp OracleSpec
open scoped BigOperators ENNReal

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}

namespace FiatShamirWithAbort

section EUF_CMA

variable [DecidableEq Commit] [SampleableType Chal]
variable (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel)
  (M : Type) [DecidableEq M] (maxAttempts : ℕ)

section scaffold

variable (sim : Stmt → ProbComp (Option (Commit × Chal × Resp)))
variable (adv : SignatureAlg.UnforgeableAdversary
  (FiatShamirWithAbort.inROM ids hr M maxAttempts))

/-- Unfold the first attempt of a signing body in a weighted sum whose weight `f` vanishes when no
commitment is recorded. An accepted first attempt contributes nothing; a rejected one records its
commitment `ws.1` in front of the commitments recorded by the remaining `n` attempts. -/
private lemma tsum_prEvent_run_ghostSignDrawBody_succ_mul
    (pk : Stmt) (sk : Wit) (msg : M) (n : ℕ) (re : (M × Commit →ₒ Chal).QueryCache)
    (f : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache → ℝ≥0∞)
    (hf : ∀ out cache, f ((out, []), cache) = 0) :
    (∑' alc, Pr{let x ← (ghostSignDrawBody ids M pk sk msg (n + 1)).run re}[x = alc] * f alc) =
      ∑' ws : Commit × PrvState, Pr{let x ← ids.commit pk sk}[x = ws] *
        (Pr{let x ← uniformSample Chal >>= fun ch => ids.respond pk sk ws.2 ch}[x = none] *
          ∑' rws, Pr{let x ← (ghostSignDrawBody ids M pk sk msg n).run re}[x = rws] *
            f ((rws.1.1, ws.1 :: rws.1.2), rws.2)) := by
  rw [run_ghostSignDrawBody_succ, OracleComp.tsum_prEvent_bind_mul]
  refine tsum_congr fun ws => congrArg _ ?_
  rw [OracleComp.prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_bind_mul]
  refine tsum_congr fun ch => ?_
  rw [OracleComp.tsum_prEvent_bind_mul]
  -- Only the reject (`none`) response survives: an accept records the empty list.
  rw [tsum_eq_single (none : Option Resp) fun oz hoz => by
    obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.mp hoz
    rw [OracleComp.tsum_prEvent_pure_mul, hf, mul_zero]]
  rw [OracleComp.tsum_prEvent_map_mul, mul_assoc]

/-- Let each commitment value have probability at most `ε`, and let `oa` record a list `rl z` of at
most `N` commitments. A commitment drawn independently of `oa` then occurs in the recorded list at
most `ε * N` times in expectation. -/
private lemma tsum_prEvent_commit_mul_tsum_count_le {α : Type}
    (commit : ProbComp (Commit × PrvState)) {ε : ℝ}
    (hGuess : ∀ cm : Commit, Pr{let x ← Prod.fst <$> commit}[x = cm] ≤ ENNReal.ofReal ε)
    (oa : ProbComp α) (rl : α → List Commit) {N : ℕ}
    (hlen : ∀ z ∈ support oa, (rl z).length ≤ N) :
    (∑' ws : Commit × PrvState, Pr{let x ← commit}[x = ws] *
        ∑' z, Pr{let x ← oa}[x = z] * (((rl z).count ws.1 : ℕ) : ℝ≥0∞))
      ≤ ENNReal.ofReal ε * (N : ℝ≥0∞) := by
  calc (∑' ws : Commit × PrvState, Pr{let x ← commit}[x = ws] *
          ∑' z, Pr{let x ← oa}[x = z] * (((rl z).count ws.1 : ℕ) : ℝ≥0∞))
      = ∑' z, Pr{let x ← oa}[x = z] *
          ∑' ws : Commit × PrvState, Pr{let x ← commit}[x = ws] *
            (((rl z).count ws.1 : ℕ) : ℝ≥0∞) := by
        -- Fully distribute the probability weights, reorder `ws` innermost, recombine.
        simp_rw [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        exact tsum_congr fun z => tsum_congr fun ws => by ring
    _ ≤ ∑' z, Pr{let x ← oa}[x = z] * (ENNReal.ofReal ε * (N : ℝ≥0∞)) := by
        refine tsum_le_tsum fun z => ?_
        by_cases hz : z ∈ support oa
        · gcongr
          refine (tsum_prEvent_commit_mul_count_le commit (rl z) ε hGuess).trans ?_
          gcongr
          exact hlen z hz
        · rw [prEvent_eq_zero_of_not_mem_support _ hz, zero_mul, zero_mul]
    _ = ENNReal.ofReal ε * (N : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]

/-- The expected number of recorded reads of the commitments `w :: ws` is that of `w` plus that of
`ws`. The run that charges `w` may start from any drawn list `dr`, because the recorded reads do
not depend on it. -/
private lemma tsum_prEvent_deferredDrawRead_mul_sum_count_cons {γ : Type} (pk : Stmt) (sk : Wit)
    (oa : OracleComp ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))) γ)
    (re : (M × Commit →ₒ Chal).QueryCache) (sgn : List M) (D dr : List Commit) (bad : Bool)
    (rl : List Commit) (w : Commit) (ws : List Commit) :
    (∑' z : γ × DeferredReadState M Commit Chal,
        Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) oa).run
            ((((re, sgn), D), bad), rl))}[x = z] *
          (((w :: ws).map (fun w => z.2.2.count w)).sum : ℝ≥0∞))
      = (∑' z : γ × DeferredReadState M Commit Chal,
            Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) oa).run
                ((((re, sgn), dr), bad), rl))}[x = z] * ((z.2.2.count w : ℕ) : ℝ≥0∞))
        + ∑' z : γ × DeferredReadState M Commit Chal,
            Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) oa).run
                ((((re, sgn), D), bad), rl))}[x = z] *
              ((ws.map (fun w => z.2.2.count w)).sum : ℝ≥0∞) := by
  simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
  rw [tsum_add]
  congr 1
  exact deferredDrawRead_run_count_dl_invariant ids M maxAttempts pk sk oa w re sgn rl D bad dr bad

/-- **One step of the constant-length body charge (the per-attempt induction step).** The
`succ` case of `ghostSignDrawBody_continuation_charge`: peel the head commit draw `ws` (kept
*averaged* — the head `ε`-kernel needs the full `ids.commit` marginal, a per-`ws` bound is false),
the challenge and the response, and case on the accept/reject branch. On *accept* the body records
nothing (charge `0`). On *reject* the recorded rejects are `ws.1 :: rec-rejects`; the
read-multiplicity splits into the head `z.readlist.count ws.1` (paid by the unconditional `+1` via
the value-substituted, gate-dropped marginal `ε`-kernel) and the recursive body charge (the
inductive hypothesis `ih` at the extended start drawn list `dr ++ [ws.1]`). The body never fails, so
the full-mass identities make the head `≤ L₀` match the RHS `+1`. -/
theorem ghostSignDrawBody_succ_charge {γ : Type}
    (qH : ℕ) (ε : ℝ) (_hε : 0 ≤ ε)
    (pk : Stmt) (sk : Wit)
    (hGuess : ∀ cm : Commit, Pr{let x ← Prod.fst <$> ids.commit pk sk}[x = cm] ≤ ENNReal.ofReal ε)
    (msg : M)
    (ob : ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))).Range (Sum.inr msg) →
      OracleComp ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))) γ)
    (hob : ∀ u, (ob u).IsQueryBoundP (· matches Sum.inl (Sum.inr _)) qH)
    (sgn : List M) (rl : List Commit) (bad : Bool) (n : ℕ)
    (re : (M × Commit →ₒ Chal).QueryCache) (dr : List Commit)
    (ih : ∀ (re : (M × Commit →ₒ Chal).QueryCache) (dr : List Commit),
      (∑' alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
          Pr{let x ← (ghostSignDrawBody ids M pk sk msg n).run re}[x = alc] *
            ∑' z : γ × DeferredReadState M Commit Chal,
              Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk)
                   (ob alc.1.1)).run
                  ((((alc.2, sgn), dr ++ alc.1.2), bad), rl))}[x = z] *
                ((alc.1.2.map (fun w => z.2.2.count w)).sum : ℝ≥0∞))
        ≤ ENNReal.ofReal ε * ((rl.length + qH : ℕ) : ℝ≥0∞) *
          ∑' alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
            Pr{let x ← (ghostSignDrawBody ids M pk sk msg n).run re}[x = alc] *
              ((alc.1.2.length + 1 : ℕ) : ℝ≥0∞)) :
    (∑' alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
        Pr{let x ← (ghostSignDrawBody ids M pk sk msg (n + 1)).run re}[x = alc] *
          ∑' z : γ × DeferredReadState M Commit Chal,
            Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob alc.1.1)).run
                ((((alc.2, sgn), dr ++ alc.1.2), bad), rl))}[x = z] *
              ((alc.1.2.map (fun w => z.2.2.count w)).sum : ℝ≥0∞))
      ≤ ENNReal.ofReal ε * ((rl.length + qH : ℕ) : ℝ≥0∞) *
        ∑' alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
          Pr{let x ← (ghostSignDrawBody ids M pk sk msg (n + 1)).run re}[x = alc] *
            ((alc.1.2.length + 1 : ℕ) : ℝ≥0∞) := by
  set L₀ : ℝ≥0∞ := ENNReal.ofReal ε * ((rl.length + qH : ℕ) : ℝ≥0∞)
  -- Per-`ws` value-substituted ungated head charge.
  set H : Commit × PrvState → ℝ≥0∞ := fun ws =>
    ∑' rws : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
      Pr{let x ← (ghostSignDrawBody ids M pk sk msg n).run re}[x = rws] *
        ∑' z : γ × DeferredReadState M Commit Chal,
          Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob rws.1.1)).run
              ((((rws.2, sgn), dr), bad), rl))}[x = z] * ((z.2.2.count ws.1 : ℕ) : ℝ≥0∞)
  -- Body-`n` expected `length + 1` (the reject-branch length factor; `+1` is the head commit).
  set Rr : ℝ≥0∞ :=
    ∑' rws : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
      Pr{let x ← (ghostSignDrawBody ids M pk sk msg n).run re}[x = rws] *
        ((rws.1.2.length + 1 : ℕ) : ℝ≥0∞)
  -- The per-`ws` head bound, summed over `ws` (gate dropped, value-substituted, `ε`-kernel). Every
  -- continuation run started at read list `rl` with read budget `qH` records `≤ rl.length + qH`
  -- reads.
  have hHead : (∑' ws : Commit × PrvState, Pr{let x ← ids.commit pk sk}[x = ws] * H ws) ≤ L₀ := by
    have h := tsum_prEvent_commit_mul_tsum_count_le (ids.commit pk sk) hGuess
      ((ghostSignDrawBody ids M pk sk msg n).run re >>= fun rws =>
        (simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob rws.1.1)).run
          ((((rws.2, sgn), dr), bad), rl))
      (fun z => z.2.2) (N := rl.length + qH) fun z hz => by
        obtain ⟨rws, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
        exact deferredDrawReadImpl_run_readlist_length_le ids M maxAttempts pk sk (ob rws.1.1) qH
          (hob rws.1.1) _ z hz
    simpa only [OracleComp.tsum_prEvent_bind_mul] using h
  -- The reject branch records `ws.1 :: rws.1.2`: its charge is the head plus the recursive charge,
  -- which the inductive hypothesis bounds at the extended prefix `dr ++ [ws.1]`.
  have hReject : ∀ ws : Commit × PrvState,
      (∑' rws : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
        Pr{let x ← (ghostSignDrawBody ids M pk sk msg n).run re}[x = rws] *
          ∑' z : γ × DeferredReadState M Commit Chal,
            Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob rws.1.1)).run
                ((((rws.2, sgn), dr ++ ws.1 :: rws.1.2), bad), rl))}[x = z] *
              (((ws.1 :: rws.1.2).map (fun w => z.2.2.count w)).sum : ℝ≥0∞))
        ≤ H ws + L₀ * Rr := by
    intro ws
    simp_rw [tsum_prEvent_deferredDrawRead_mul_sum_count_cons ids M maxAttempts pk sk _ _ _ _ dr,
      mul_add]
    rw [tsum_add]
    refine add_le_add le_rfl ((le_of_eq ?_).trans (ih re (dr ++ [ws.1])))
    exact tsum_congr fun rws => by rw [List.append_assoc, List.singleton_append]
  -- The expected recorded length plus one: the `+1` carries full mass.
  have hLen : (∑' alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
      Pr{let x ← (ghostSignDrawBody ids M pk sk msg (n + 1)).run re}[x = alc] *
        ((alc.1.2.length + 1 : ℕ) : ℝ≥0∞)) =
      (∑' ws : Commit × PrvState, Pr{let x ← ids.commit pk sk}[x = ws] *
        (Pr{let x ← uniformSample Chal >>= fun ch => ids.respond pk sk ws.2 ch}[x = none] * Rr))
        + 1 := by
    simp only [Nat.cast_succ, mul_add, mul_one]
    rw [tsum_add, OracleComp.tsum_prEvent_eq_one,
      tsum_prEvent_run_ghostSignDrawBody_succ_mul ids M pk sk msg n re
        (fun alc => (alc.1.2.length : ℝ≥0∞)) (fun _ _ => Nat.cast_zero)]
    rfl
  rw [hLen, tsum_prEvent_run_ghostSignDrawBody_succ_mul ids M pk sk msg n re
    (fun alc => ∑' z : γ × DeferredReadState M Commit Chal,
      Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob alc.1.1)).run
          ((((alc.2, sgn), dr ++ alc.1.2), bad), rl))}[x = z] *
        ((alc.1.2.map (fun w => z.2.2.count w)).sum : ℝ≥0∞)) (fun _ _ => by simp)]
  refine (tsum_le_tsum fun ws =>
    mul_le_mul' le_rfl (mul_le_mul' le_rfl (hReject ws))).trans ?_
  calc (∑' ws : Commit × PrvState, Pr{let x ← ids.commit pk sk}[x = ws] *
          (Pr{let x ← uniformSample Chal >>= fun ch => ids.respond pk sk ws.2 ch}[x = none] *
            (H ws + L₀ * Rr)))
      ≤ ∑' ws : Commit × PrvState, Pr{let x ← ids.commit pk sk}[x = ws] *
          (H ws + L₀ *
            (Pr{let x ← uniformSample Chal >>= fun ch => ids.respond pk sk ws.2 ch}[x = none] *
              Rr)) := by
        refine tsum_le_tsum fun ws => mul_le_mul' le_rfl ?_
        rw [mul_add, mul_left_comm]
        exact add_le_add (mul_le_of_le_one_left zero_le (prEvent_le_one _)) le_rfl
    _ = (∑' ws : Commit × PrvState, Pr{let x ← ids.commit pk sk}[x = ws] * H ws) +
          L₀ * ∑' ws : Commit × PrvState, Pr{let x ← ids.commit pk sk}[x = ws] *
            (Pr{let x ← uniformSample Chal >>= fun ch => ids.respond pk sk ws.2 ch}[x = none] *
              Rr) := by
        simp_rw [mul_add, mul_left_comm _ L₀]
        rw [tsum_add, ENNReal.tsum_mul_left]
    _ ≤ L₀ * ((∑' ws : Commit × PrvState, Pr{let x ← ids.commit pk sk}[x = ws] *
            (Pr{let x ← uniformSample Chal >>= fun ch => ids.respond pk sk ws.2 ch}[x = none] *
              Rr)) + 1) := by
        rw [mul_add, mul_one, add_comm]
        gcongr

/-- **The constant-length body charge (the genuine per-attempt induction).** Over one signing body
`ghostSignDrawBody n`, the expected continuation read-multiplicity of the body's *rejected* draws —
`E[Σ_{w ∈ body-rejects} continuation.readlist.count w]` — is at most `ε · (rl.length + qH) ·
E[#body-rejects + 1]`, where `rl` is the continuation's start read list and `qH` the continuation's
read-query budget (so the continuation's recorded read list has length `≤ rl.length + qH`
deterministically). The `+1` is the body's single unconditional signing query; it is *not* slack —
it pays the reject-gate skew of the head charge (see below).

Proved by induction on `n`:
* **0** — the body rejects nothing, the read-multiplicity is `0 ≤ ε · (rl.length + qH) · 1`.
* **n+1** — peel the head commit draw `ws` (kept *averaged*: the `ε`-kernel needs the full
  `ids.commit` marginal — a per-`ws` bound is false, the adversary could target a fixed `ws.1`),
  the challenge, the response, and case on the accept/reject branch. On *accept* the body records
  nothing (`rej = []`, charge `0`). On *reject* the recorded rejects are `ws.1 :: rec-rejects`; the
  read-multiplicity `Σ_{w ∈ ws.1 :: rec-rejects} z'.readlist.count w` splits as
  `z'.readlist.count ws.1` (head) plus the recursive body charge (recurses to the inductive
  hypothesis at the extended start drawn list `dr ++ [ws.1]`).

  Crucially the two halves treat the reject gate `1[respond = none]` differently:
  * the **head** charge `Σ_{ws} commit(ws) · 1[reject(ws.2)] · z'.readlist.count ws.1` drops the
    gate (`1[reject] ≤ 1`) — necessary because `ws.1` and the reject decision `f(ws.2, c)` are
    *correlated* (the prover state `ws.2` determines both the commit and the accept decision), so a
    gated kernel would skew the `ws.1` marginal. After value-substitution
    (`deferredDrawRead_run_count_dl_invariant` moves `ws.1` out of the continuation's drawn
    list) and the marginal `ε`-kernel `tsum_prEvent_commit_mul_count_le`, the ungated head is
    `≤ ε · z'.readlist.length ≤ ε · (rl.length + qH)`, paid by the unconditional `+1`;
  * the **recursive** charge `Σ_{ws} commit(ws) · 1[reject(ws.2)] · (rec body charge)` *keeps* the
    gate, so it is `Pr{…}[reject] · ε · (rl.length + qH) · E[#rec-rejects + 1]` (inductive
    hypothesis), which the reject paths of `#body-rejects` in the right-hand side exactly cover.
    Dropping the recursive gate would be unsound (it over-charges by the accept mass). -/
theorem ghostSignDrawBody_continuation_charge {γ : Type}
    (qH : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (pk : Stmt) (sk : Wit)
    (hGuess : ∀ cm : Commit, Pr{let x ← Prod.fst <$> ids.commit pk sk}[x = cm] ≤ ENNReal.ofReal ε)
    (msg : M)
    (ob : ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))).Range (Sum.inr msg) →
      OracleComp ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))) γ)
    (hob : ∀ u, (ob u).IsQueryBoundP (· matches Sum.inl (Sum.inr _)) qH)
    (sgn : List M) (rl : List Commit) (bad : Bool) :
    ∀ (n : ℕ) (re : (M × Commit →ₒ Chal).QueryCache) (dr : List Commit),
      (∑' alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
          Pr{let x ← (ghostSignDrawBody ids M pk sk msg n).run re}[x = alc] *
            ∑' z : γ × DeferredReadState M Commit Chal,
              Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk)
                   (ob alc.1.1)).run
                  ((((alc.2, sgn), dr ++ alc.1.2), bad), rl))}[x = z] *
                ((alc.1.2.map (fun w => z.2.2.count w)).sum : ℝ≥0∞))
        ≤ ENNReal.ofReal ε * ((rl.length + qH : ℕ) : ℝ≥0∞) *
          ∑' alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
            Pr{let x ← (ghostSignDrawBody ids M pk sk msg n).run re}[x = alc] *
              ((alc.1.2.length + 1 : ℕ) : ℝ≥0∞) := by
  classical
  intro n
  induction n with
  | zero =>
      intro re dr
      simp only [ghostSignDrawBody, StateT.run_pure, OracleComp.tsum_prEvent_pure_mul, List.map_nil,
        List.sum_nil, Nat.cast_zero, mul_zero, tsum_zero]
      exact zero_le
  | succ n ih =>
      intro re dr
      -- The genuine per-attempt step; see `ghostSignDrawBody_succ_charge`.
      exact ghostSignDrawBody_succ_charge ids M maxAttempts qH ε hε pk sk hGuess msg ob hob sgn rl
        bad n re dr ih


/-- A weighted sum over the outcomes of one signing query of the read-recording handler is the
weighted sum over the outcomes `alc` of the signing body, which appends its rejected commitments
`alc.1.2` to the drawn list and `msg` to the signed list. -/
private lemma tsum_prEvent_run_deferredDrawReadImpl_inr_mul (pk : Stmt) (sk : Wit) (msg : M)
    (s : DeferredReadState M Commit Chal)
    (f : (((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))).Range
      (Sum.inr msg)) × DeferredReadState M Commit Chal → ℝ≥0∞) :
    (∑' x, Pr{let y ← (deferredDrawReadImpl ids M maxAttempts pk sk (Sum.inr msg)).run s}[y = x] *
        f x) =
      ∑' alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
        Pr{let x ← (ghostSignDrawBody ids M pk sk msg maxAttempts).run s.1.1.1.1}[x = alc] *
          f (alc.1.1, ((((alc.2, msg :: s.1.1.1.2), s.1.1.2 ++ alc.1.2), s.1.2), s.2)) :=
  OracleComp.tsum_prEvent_map_mul _ _ _

/-- Take a run that starts after a signing query which recorded the commitments `rej` and signed
`msg`. The expected growth of its drawn and signed lists measured from before the query is the
growth measured from after it plus `rej.length + 1`. -/
private lemma tsum_prEvent_deferredDrawRead_mul_growth_append {γ : Type} (pk : Stmt) (sk : Wit)
    (oa : OracleComp ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))) γ)
    (re : (M × Commit →ₒ Chal).QueryCache) (msg : M) (sgn : List M) (dr rej : List Commit)
    (bad : Bool) (rl : List Commit) :
    (∑' z : γ × DeferredReadState M Commit Chal,
        Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) oa).run
            ((((re, msg :: sgn), dr ++ rej), bad), rl))}[x = z] *
          (((z.2.1.1.2.length - dr.length)
            + (z.2.1.1.1.2.length - sgn.length) : ℕ) : ℝ≥0∞))
      = (∑' z : γ × DeferredReadState M Commit Chal,
          Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) oa).run
              ((((re, msg :: sgn), dr ++ rej), bad), rl))}[x = z] *
            (((z.2.1.1.2.length - (dr ++ rej).length)
              + (z.2.1.1.1.2.length - (msg :: sgn).length) : ℕ) : ℝ≥0∞))
        + ((rej.length + 1 : ℕ) : ℝ≥0∞) := by
  rw [show ((rej.length + 1 : ℕ) : ℝ≥0∞)
      = (∑' z : γ × DeferredReadState M Commit Chal,
          Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) oa).run
              ((((re, msg :: sgn), dr ++ rej), bad), rl))}[x = z]) *
          ((rej.length + 1 : ℕ) : ℝ≥0∞) from by rw [OracleComp.tsum_prEvent_eq_one, one_mul]]
  rw [← ENNReal.tsum_mul_right, ← tsum_add]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ support ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) oa).run
      ((((re, msg :: sgn), dr ++ rej), bad), rl))
  · have hdr := deferredDrawRead_run_drawn_prefix ids M maxAttempts pk sk oa
      ((((re, msg :: sgn), dr ++ rej), bad), rl) z hz
    have hsg := deferredDrawRead_run_signed_prefix ids M maxAttempts pk sk oa
      ((((re, msg :: sgn), dr ++ rej), bad), rl) z hz
    simp only at hdr hsg
    rw [← mul_add]
    congr 1
    rw [← Nat.cast_add]
    congr 1
    simp only [List.length_append, List.length_cons] at hdr hsg ⊢
    omega
  · rw [prEvent_eq_zero_of_not_mem_support _ hz, zero_mul, zero_mul, zero_mul, add_zero]

/-- The coincidences of a read list with the drawn list `dr ++ rej` split into those with `dr`,
counted along the reads, and those with `rej`, counted along the draws. -/
private lemma sum_map_count_append {α : Type} [DecidableEq α] (rl dr rej : List α) :
    (rl.map (fun rc => (dr ++ rej).count rc)).sum =
      (rl.map (fun rc => dr.count rc)).sum + (rej.map (fun w => rl.count w)).sum := by
  simp only [List.count_append]
  rw [List.sum_map_add, sum_map_count_comm rl rej]

/-- The signing step charges read and reject coincidence pairs using the commitment-guessing
bound, the deterministic read budget `s.2.length + qH`, and the expected growth in the
recorded draw and signing counts. -/
theorem signStep_pair_charge_of_guess {γ : Type}
    (qH : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (pk : Stmt) (sk : Wit)
    (hGuess : ∀ cm : Commit, Pr{let x ← Prod.fst <$> ids.commit pk sk}[x = cm] ≤ ENNReal.ofReal ε)
    (msg : M)
    (ob : ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))).Range (Sum.inr msg) →
      OracleComp ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))) γ)
    (s : DeferredReadState M Commit Chal)
    (hob : ∀ u, (ob u).IsQueryBoundP (· matches Sum.inl (Sum.inr _)) qH)
    (ih : ∀ (u : ((unifSpec + (M × Commit →ₒ Chal)) +
          (M →ₒ Option (Commit × Resp))).Range (Sum.inr msg))
        (s' : DeferredReadState M Commit Chal),
        (ob u).IsQueryBoundP (· matches Sum.inl (Sum.inr _)) qH →
        (∑' z : γ × DeferredReadState M Commit Chal,
            Pr{let x ← (simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob u)).run
                 s'}[x = z] *
              ((z.2.2.map (fun rc => z.2.1.1.2.count rc)).sum : ℝ≥0∞))
          ≤ (∑' z : γ × DeferredReadState M Commit Chal,
              Pr{let x ← (simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob u)).run
                   s'}[x = z] *
                ((z.2.2.map (fun rc => s'.1.1.2.count rc)).sum : ℝ≥0∞))
            + ENNReal.ofReal ε * ((s'.2.length + qH : ℕ) : ℝ≥0∞) *
              ∑' z : γ × DeferredReadState M Commit Chal,
                Pr{let x ← (simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob u)).run
                     s'}[x = z] *
                  (((z.2.1.1.2.length - s'.1.1.2.length)
                    + (z.2.1.1.1.2.length - s'.1.1.1.2.length) : ℕ) : ℝ≥0∞)) :
    (∑' x : (((unifSpec + (M × Commit →ₒ Chal)) +
          (M →ₒ Option (Commit × Resp))).Range (Sum.inr msg)) × DeferredReadState M Commit Chal,
        Pr{let y ← (deferredDrawReadImpl ids M maxAttempts pk sk (Sum.inr msg)).run s}[y = x] *
          ∑' z : γ × DeferredReadState M Commit Chal,
            Pr{let y ← (simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob x.1)).run
                 x.2}[y = z] *
              ((z.2.2.map (fun rc => z.2.1.1.2.count rc)).sum : ℝ≥0∞))
      ≤ ∑' x : (((unifSpec + (M × Commit →ₒ Chal)) +
          (M →ₒ Option (Commit × Resp))).Range (Sum.inr msg)) × DeferredReadState M Commit Chal,
        ((Pr{let y ← (deferredDrawReadImpl ids M maxAttempts pk sk (Sum.inr msg)).run s}[y = x] *
            ∑' z : γ × DeferredReadState M Commit Chal,
              Pr{let y ← (simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob x.1)).run
                   x.2}[y = z] *
                ((z.2.2.map (fun rc => s.1.1.2.count rc)).sum : ℝ≥0∞))
          + ENNReal.ofReal ε * ((s.2.length + qH : ℕ) : ℝ≥0∞) *
            (Pr{let y ← (deferredDrawReadImpl ids M maxAttempts pk sk (Sum.inr msg)).run s}[y = x] *
              ∑' z : γ × DeferredReadState M Commit Chal,
                Pr{let y ← (simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob x.1)).run
                     x.2}[y = z] *
                  (((z.2.1.1.2.length - s.1.1.2.length)
                    + (z.2.1.1.1.2.length - s.1.1.1.2.length) : ℕ) : ℝ≥0∞))) := by
  classical
  set L₀ : ℝ≥0∞ := ENNReal.ofReal ε * ((s.2.length + qH : ℕ) : ℝ≥0∞) with hL₀
  -- The sign step maps each signing-body output `alc` to the post-state with drawn list
  -- `s.drawn ++ alc.1.2` and signed list `msg :: s.signed`. Convert all three sign-step averages to
  -- averages over the signing-body output `alc`; the RHS is `(pre-existing) + L₀ · (slack)`.
  rw [tsum_add, ENNReal.tsum_mul_left]
  simp_rw [tsum_prEvent_run_deferredDrawReadImpl_inr_mul]
  -- Both sides are now body averages; bound the LHS per `alc` by the inductive hypothesis at the
  -- post-body state, splitting the pre-existing drawn count and applying induction (1) to the body
  -- coincidence and the slack length identities.
  -- The body-coincidence charge `E_alc[E_z[Σ_{rc∈readlist} alc.1.2.count rc]]` is bounded by
  -- induction (1) (after the bilinear count swap `sum_map_count_comm`).
  have hbody : (∑' alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
      Pr{let x ← (ghostSignDrawBody ids M pk sk msg maxAttempts).run s.1.1.1.1}[x = alc] *
        ∑' z : γ × DeferredReadState M Commit Chal,
          Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob alc.1.1)).run
              ((((alc.2, msg :: s.1.1.1.2), s.1.1.2 ++ alc.1.2), s.1.2), s.2))}[x = z] *
            ((alc.1.2.map (fun w => z.2.2.count w)).sum : ℝ≥0∞))
      ≤ L₀ * ∑' alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
          Pr{let x ← (ghostSignDrawBody ids M pk sk msg maxAttempts).run s.1.1.1.1}[x = alc] *
            ((alc.1.2.length + 1 : ℕ) : ℝ≥0∞) := by
    rw [hL₀]
    exact ghostSignDrawBody_continuation_charge ids M maxAttempts qH ε hε pk sk hGuess msg ob
      (fun u => hob u) (msg :: s.1.1.1.2) s.2 s.1.2 maxAttempts s.1.1.1.1 s.1.1.2
  -- Per `alc`: the inductive hypothesis at the post-body state, with the pre-existing drawn count
  -- split into the start drawn count and the body coincidence (the bilinear count swap).
  have h_alc : ∀ (alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache),
      (∑' z : γ × DeferredReadState M Commit Chal,
        Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob alc.1.1)).run
            ((((alc.2, msg :: s.1.1.1.2), s.1.1.2 ++ alc.1.2), s.1.2), s.2))}[x = z] *
          ((z.2.2.map (fun rc => z.2.1.1.2.count rc)).sum : ℝ≥0∞))
      ≤ (∑' z : γ × DeferredReadState M Commit Chal,
          Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob alc.1.1)).run
              ((((alc.2, msg :: s.1.1.1.2), s.1.1.2 ++ alc.1.2), s.1.2), s.2))}[x = z] *
            ((z.2.2.map (fun rc => s.1.1.2.count rc)).sum : ℝ≥0∞))
        + (∑' z : γ × DeferredReadState M Commit Chal,
            Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob alc.1.1)).run
                ((((alc.2, msg :: s.1.1.1.2), s.1.1.2 ++ alc.1.2), s.1.2), s.2))}[x = z] *
              ((alc.1.2.map (fun w => z.2.2.count w)).sum : ℝ≥0∞))
          + L₀ * ∑' z : γ × DeferredReadState M Commit Chal,
              Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk)
                   (ob alc.1.1)).run
                  ((((alc.2, msg :: s.1.1.1.2), s.1.1.2 ++ alc.1.2), s.1.2), s.2))}[x = z] *
                (((z.2.1.1.2.length - (s.1.1.2 ++ alc.1.2).length)
                  + (z.2.1.1.1.2.length - (msg :: s.1.1.1.2).length) : ℕ) : ℝ≥0∞) := by
    intro alc
    have hih := ih alc.1.1 ((((alc.2, msg :: s.1.1.1.2), s.1.1.2 ++ alc.1.2), s.1.2), s.2)
      (hob alc.1.1)
    -- The post-state read list is `s.2`, so the read-length factor is `L₀`.
    simp only [hL₀.symm] at hih ⊢
    refine le_trans hih (le_of_eq ?_)
    congr 1
    -- Pre-existing drawn count `(s.drawn ++ alc.1.2).count` splits into `s.drawn.count` plus the
    -- body coincidence (via the bilinear count swap).
    rw [← tsum_add]
    exact tsum_congr fun z => by rw [← mul_add, ← Nat.cast_add, sum_map_count_append]
  -- Assemble: sum the per-`alc` bound, split into pre-existing + body-coincidence + ih-slack, then
  -- recombine the slack via the `#attempts + 1` gap and the coincidence via `hbody`.
  refine le_trans (tsum_le_tsum fun alc => mul_le_mul' le_rfl (h_alc alc)) ?_
  simp_rw [mul_add]
  rw [tsum_add, tsum_add, add_assoc]
  refine add_le_add le_rfl ?_
  -- The body coincidence plus the post-body inductive slack equal `L₀ · (the full RHS slack)`.
  have hslackSum :
      L₀ * ∑' alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
          Pr{let x ← (ghostSignDrawBody ids M pk sk msg maxAttempts).run s.1.1.1.1}[x = alc] *
            ((alc.1.2.length + 1 : ℕ) : ℝ≥0∞)
        + (∑' alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
            Pr{let x ← (ghostSignDrawBody ids M pk sk msg maxAttempts).run s.1.1.1.1}[x = alc] *
              (L₀ * ∑' z : γ × DeferredReadState M Commit Chal,
                Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk)
                    (ob alc.1.1)).run ((((alc.2, msg :: s.1.1.1.2), s.1.1.2 ++ alc.1.2), s.1.2),
                      s.2))}[x = z] *
                  (((z.2.1.1.2.length - (s.1.1.2 ++ alc.1.2).length)
                    + (z.2.1.1.1.2.length - (msg :: s.1.1.1.2).length) : ℕ) : ℝ≥0∞)))
      = L₀ * ∑' alc : (Option (Commit × Resp) × List Commit) × (M × Commit →ₒ Chal).QueryCache,
          Pr{let x ← (ghostSignDrawBody ids M pk sk msg maxAttempts).run s.1.1.1.1}[x = alc] *
            ∑' z : γ × DeferredReadState M Commit Chal,
              Pr{let x ← ((simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk)
                  (ob alc.1.1)).run ((((alc.2, msg :: s.1.1.1.2), s.1.1.2 ++ alc.1.2), s.1.2),
                    s.2))}[x = z] *
                (((z.2.1.1.2.length - s.1.1.2.length)
                  + (z.2.1.1.1.2.length - s.1.1.1.2.length) : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun alc => ?_
    rw [tsum_prEvent_deferredDrawRead_mul_growth_append, mul_add, add_comm]
    ring
  rw [← hslackSum]
  exact add_le_add hbody le_rfl

/-- At a signing query in `readRecord_expected_pairs_general`, `ghostSignDrawBody` makes up to
`maxAttempts` draws and appends the rejected commitments to the drawn list. Apply the
inductive hypothesis `ih`; its pre-existing drawn count splits via `List.count_append` into the
contributions from the start drawn list and the signing body.

`ghostSignDrawBody_continuation_charge` bounds the body contribution by
`ε · (s.2.length + qH) · E[#body-rejects + 1]`. The query budget gives the deterministic bound
`s.2.length + qH` on the final read-list length for every continuation output. In the head charge,
`deferredDrawRead_run_count_dl_invariant` lets the proof change the start drawn list while holding
the continuation and real cache fixed. The proof drops the rejection indicator when charging the
head draw, then uses `tsum_prEvent_commit_mul_count_le` for its unconditional commitment marginal.
The recursive charge retains the rejection indicator. The `+1` in the body count accounts for the
signing query itself. -/
theorem signStep_pair_charge {γ : Type}
    (qH : ℕ) (ε p_abort : ℝ) (_hp₀ : 0 ≤ p_abort) (_hp : p_abort < 1) (hε : 0 ≤ ε)
    (pk : Stmt) (sk : Wit)
    (hGuess : ∀ cm : Commit, Pr{let x ← Prod.fst <$> ids.commit pk sk}[x = cm] ≤ ENNReal.ofReal ε)
    (_hAbort : Pr{let x ← ids.honestExecution pk sk}[x = none] ≤ ENNReal.ofReal p_abort)
    (msg : M)
    (ob : ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))).Range (Sum.inr msg) →
      OracleComp ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))) γ)
    (s : DeferredReadState M Commit Chal)
    (hob : ∀ u, (ob u).IsQueryBoundP (· matches Sum.inl (Sum.inr _)) qH)
    (ih : ∀ (u : ((unifSpec + (M × Commit →ₒ Chal)) +
          (M →ₒ Option (Commit × Resp))).Range (Sum.inr msg))
        (s' : DeferredReadState M Commit Chal),
        (ob u).IsQueryBoundP (· matches Sum.inl (Sum.inr _)) qH →
        (∑' z : γ × DeferredReadState M Commit Chal,
            Pr{let x ← (simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob u)).run
                 s'}[x = z] *
              ((z.2.2.map (fun rc => z.2.1.1.2.count rc)).sum : ℝ≥0∞))
          ≤ (∑' z : γ × DeferredReadState M Commit Chal,
              Pr{let x ← (simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob u)).run
                   s'}[x = z] *
                ((z.2.2.map (fun rc => s'.1.1.2.count rc)).sum : ℝ≥0∞))
            + ENNReal.ofReal ε * ((s'.2.length + qH : ℕ) : ℝ≥0∞) *
              ∑' z : γ × DeferredReadState M Commit Chal,
                Pr{let x ← (simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob u)).run
                     s'}[x = z] *
                  (((z.2.1.1.2.length - s'.1.1.2.length)
                    + (z.2.1.1.1.2.length - s'.1.1.1.2.length) : ℕ) : ℝ≥0∞)) :
    (∑' x : (((unifSpec + (M × Commit →ₒ Chal)) +
          (M →ₒ Option (Commit × Resp))).Range (Sum.inr msg)) × DeferredReadState M Commit Chal,
        Pr{let y ← (deferredDrawReadImpl ids M maxAttempts pk sk (Sum.inr msg)).run s}[y = x] *
          ∑' z : γ × DeferredReadState M Commit Chal,
            Pr{let y ← (simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob x.1)).run
                 x.2}[y = z] *
              ((z.2.2.map (fun rc => z.2.1.1.2.count rc)).sum : ℝ≥0∞))
      ≤ ∑' x : (((unifSpec + (M × Commit →ₒ Chal)) +
          (M →ₒ Option (Commit × Resp))).Range (Sum.inr msg)) × DeferredReadState M Commit Chal,
        ((Pr{let y ← (deferredDrawReadImpl ids M maxAttempts pk sk (Sum.inr msg)).run s}[y = x] *
            ∑' z : γ × DeferredReadState M Commit Chal,
              Pr{let y ← (simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob x.1)).run
                   x.2}[y = z] *
                ((z.2.2.map (fun rc => s.1.1.2.count rc)).sum : ℝ≥0∞))
          + ENNReal.ofReal ε * ((s.2.length + qH : ℕ) : ℝ≥0∞) *
            (Pr{let y ← (deferredDrawReadImpl ids M maxAttempts pk sk (Sum.inr msg)).run s}[y = x] *
              ∑' z : γ × DeferredReadState M Commit Chal,
                Pr{let y ← (simulateQ (deferredDrawReadImpl ids M maxAttempts pk sk) (ob x.1)).run
                     x.2}[y = z] *
                  (((z.2.1.1.2.length - s.1.1.2.length)
                    + (z.2.1.1.1.2.length - s.1.1.1.2.length) : ℕ) : ℝ≥0∞))) := by
  exact signStep_pair_charge_of_guess ids M maxAttempts qH ε hε pk sk hGuess msg ob s hob ih

end scaffold

end EUF_CMA

end FiatShamirWithAbort
