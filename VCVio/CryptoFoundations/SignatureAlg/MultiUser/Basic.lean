/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.SigningOracle
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# Multi-user strong unforgeability

A deployed signature scheme has many users, each with an independently generated key pair. An
attacker may ask any user for signatures and wins with a fresh valid signature under the key of
any user. This file defines that game for an arbitrary `alg : SignatureAlg ProbComp …`.
It proves the guessing bound: the multi-user advantage is at most the sum of single-user SUF-CMA
advantages of an explicit reduction.

The `n`-user system is itself a signature scheme, `SignatureAlg.MultiUser.muAlg alg n`.
Its public key is the list of users' public keys, and a message is a pair `(i, m)`.
Signatures have type `Option S`, where `none` answers out-of-range requests and never verifies.
Multi-user SUF-CMA is SUF-CMA of `muAlg alg n`: a forgery `((i, m), some σ)` must verify
under user `i`'s key, and user `i` must never have returned `σ` on `m`.

## Main definitions

* `SignatureAlg.MultiUser.genKeys alg n`: `n` independent key pairs, drawn in order.
* `SignatureAlg.MultiUser.muAlg alg n`: the `n`-user system as one `SignatureAlg`.
* `SignatureAlg.MultiUser.reduce alg n i fallback adv`: the single-user forger that plants its
  challenge key as user `i` and draws the other users' keys. It answers their signing requests
  locally, forwards user `i`'s requests to its signing oracle, and outputs the forgery.
* `SignatureAlg.MultiUser.projLog i log`: user `i`'s entries of a multi-user signing log.

## Main statements

* `SignatureAlg.MultiUser.run_implR`: the run of the reduction for user `i` is the run of the
  multi-user game with the log restricted to user `i`.
* `SignatureAlg.MultiUser.mu_suf_le_sum`:
  `Adv_MU-SUF(adv) ≤ ∑ i < n, Adv_SUF(reduce alg n i fallback adv)`.
* `SignatureAlg.MultiUser.reduce_queryBound`: each reduction makes at most as many signing queries
  as the multi-user forger.

The bound loses the factor `n` of the guessing argument and holds for every scheme. Each
reduction runs the forger once; its extra work is `n - 1` key generations and the signatures of
the users other than `i`.
-/

public section

open OracleComp OracleSpec ENNReal

namespace SignatureAlg.MultiUser

variable {M PK SK S : Type}

/-! ## The multi-user scheme -/

/-- `n` independent key pairs of `alg`, drawn in order. -/
@[expose] def genKeys (alg : SignatureAlg ProbComp M PK SK S) : ℕ → ProbComp (List (PK × SK))
  | 0 => pure []
  | k + 1 => do
    let x ← alg.keygen
    let xs ← genKeys alg k
    pure (x :: xs)

/-- The `n`-user system as one signature scheme. Its public key is the list of users' public keys,
and user `i` signs `(i, m)`. Out-of-range user requests return `none`, which never verifies. -/
@[expose] def muAlg (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) :
    SignatureAlg ProbComp (ℕ × M) (List PK) (List (PK × SK)) (Option S) where
  keygen := do
    let keys ← genKeys alg n
    pure (keys.map Prod.fst, keys)
  sign _ keys im := match keys[im.1]? with
    | some (pk, sk) => some <$> alg.sign pk sk im.2
    | none => pure none
  verify pks im s := match pks[im.1]?, s with
    | some pk, some σ => alg.verify pk im.2 σ
    | _, _ => pure false

theorem muAlg_sign_of_getElem?_eq_some (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (pks : List PK) (keys : List (PK × SK)) (j : ℕ) (m : M) (pk : PK) (sk : SK)
    (h : keys[j]? = some (pk, sk)) :
    (muAlg alg n).sign pks keys (j, m) = some <$> alg.sign pk sk m := by
  simp [muAlg, h]

theorem muAlg_sign_of_getElem?_eq_none (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (pks : List PK) (keys : List (PK × SK)) (j : ℕ) (m : M) (h : keys[j]? = none) :
    (muAlg alg n).sign pks keys (j, m) = pure none := by
  simp [muAlg, h]

/-- A forgery of `muAlg alg n` that verifies names one of the `n` users. -/
theorem lt_of_mem_support_verify (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (pks : List PK) (hlen : pks.length = n) (im : ℕ × M) (s : Option S)
    (h : true ∈ support ((muAlg alg n).verify pks im s)) : im.1 < n := by
  by_contra hn
  have hnone : pks[im.1]? = none := List.getElem?_eq_none (by omega)
  simp [muAlg, hnone] at h

/-- Key lists drawn by `genKeys alg k` have length `k`. -/
theorem length_of_mem_support_genKeys (alg : SignatureAlg ProbComp M PK SK S) :
    ∀ (k : ℕ) (keys : List (PK × SK)), keys ∈ support (genKeys alg k) → keys.length = k
  | 0, keys, h => by simpa [genKeys] using h
  | k + 1, keys, h => by
    simp only [genKeys, mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨x, -, xs, hxs, rfl⟩ := h
    simp [length_of_mem_support_genKeys alg k xs hxs]

/-- Drawing `i + 1 + r` key pairs is drawing `i`, one more, then `r`. -/
theorem genKeys_split (alg : SignatureAlg ProbComp M PK SK S) (r : ℕ) :
    ∀ i, genKeys alg (i + 1 + r) = (do
      let before ← genKeys alg i
      let x ← alg.keygen
      let after ← genKeys alg r
      pure (before ++ x :: after))
  | 0 => by rw [show 0 + 1 + r = r + 1 by omega]; simp [genKeys]
  | i + 1 => by
    rw [show i + 1 + 1 + r = (i + 1 + r) + 1 by omega]
    simp only [genKeys, genKeys_split alg r i, bind_assoc, pure_bind, List.cons_append]

/-! ## The reduction for user `i` -/

/-- The users seen by the reduction for user `i = before.length`: user `i` is the challenge
(`none`), the others are the reduction's own key pairs. -/
@[expose] def others (before after : List (PK × SK)) : List (Option (PK × SK)) :=
  before.map some ++ none :: after.map some

/-- How the reduction answers a signing request `(j, m)`. Requests to the challenge user go to the
signing oracle; other existing users sign locally. Out-of-range requests return `none`. -/
@[expose, simps]
def signR (alg : SignatureAlg ProbComp M PK SK S) (before after : List (PK × SK)) :
    QueryImpl (ℕ × M →ₒ Option S) (OracleComp (unifSpec + (M →ₒ S))) where
  toFun im := match (others before after)[im.1]? with
    | some (some (pk, sk)) => liftM (some <$> alg.sign pk sk im.2)
    | some none => some <$> liftM ((unifSpec + (M →ₒ S)).query (.inr im.2))
    | none => pure none

/-- How the reduction answers the multi-user forger: sampling queries are forwarded, signing
requests are answered by `signR`. -/
@[expose]
def implR (alg : SignatureAlg ProbComp M PK SK S) (before after : List (PK × SK)) :
    QueryImpl (unifSpec + (ℕ × M →ₒ Option S)) (OracleComp (unifSpec + (M →ₒ S))) :=
  unifSpec.passthrough + signR alg before after

theorem implR_inl (alg : SignatureAlg ProbComp M PK SK S) (before after : List (PK × SK))
    (t : ℕ) :
    implR alg before after (.inl t) =
      (liftM (liftM (unifSpec.query t) : ProbComp (unifSpec.Range t)) :
        OracleComp (unifSpec + (M →ₒ S)) (unifSpec.Range t)) := by
  simp only [implR, QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
    QueryImpl.liftTarget_apply, QueryImpl.id'_apply]

theorem implR_inr (alg : SignatureAlg ProbComp M PK SK S) (before after : List (PK × SK))
    (im : ℕ × M) : implR alg before after (.inr im) = signR alg before after im := by
  simp only [implR, QueryImpl.passthrough_add, QueryImpl.add_apply_inr]

/-- **The reduction for user `i`** of an `n`-user forger. It plants the challenge key at `i`,
draws the other `n - 1` keys, and runs the forger under `implR`. It outputs the forgery, using
`fallback` on `none`. -/
@[expose] def reduce (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ)
    (fallback : S) (adv : StrongUnforgeableAdversary (muAlg alg n)) :
    StrongUnforgeableAdversary alg where
  main pk := do
    let before ← liftM (genKeys alg i)
    let after ← liftM (genKeys alg (n - 1 - i))
    let out ← simulateQ (implR alg before after)
      (adv.main (before.map Prod.fst ++ pk :: after.map Prod.fst))
    return (out.1.2, out.2.getD fallback)

/-- User `i`'s entries of a multi-user signing log, as a single-user log. -/
@[expose] def projLog (i : ℕ) (log : QueryLog (ℕ × M →ₒ Option S)) : QueryLog (M →ₒ S) :=
  log.filterMap fun e => if e.1.1 = i then (e.2 : Option S).map fun σ => ⟨e.1.2, σ⟩ else none

/-- The reduction's view of the users agrees with the real key list everywhere but at user
`i = before.length`. -/
theorem others_getElem? (before after : List (PK × SK)) (pk : PK) (sk : SK) (j : ℕ) :
    (others before after)[j]? =
      if j = before.length then some none
      else ((before ++ (pk, sk) :: after)[j]?).map some := by
  unfold others
  rcases Nat.lt_trichotomy j before.length with h | h | h
  · rw [ite_eq_right (by omega), List.getElem?_append_left (by simpa using h),
      List.getElem?_append_left h, List.getElem?_map]
  · subst h
    rw [ite_eq_left rfl, List.getElem?_append_right (by simp)]
    simp
  · rw [ite_eq_right (by omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, j = before.length + 1 + d := ⟨j - before.length - 1, by omega⟩
    simp [show before.length + 1 + d - before.length = d + 1 by omega, List.getElem?_map]

theorem projLog_append (i : ℕ) (l₁ l₂ : QueryLog (ℕ × M →ₒ Option S)) :
    projLog i (l₁ ++ l₂) = projLog i l₁ ++ projLog i l₂ := List.filterMap_append

theorem projLog_cons_self (i : ℕ) (m : M) (σ : S) (l : QueryLog (ℕ × M →ₒ Option S)) :
    projLog i ((⟨(i, m), some σ⟩ : (_ : ℕ × M) × Option S) :: l) =
      (⟨m, σ⟩ : (_ : M) × S) :: projLog i l := by
  simp [projLog]

theorem projLog_cons_of_ne (i : ℕ) (im : ℕ × M) (s : Option S)
    (l : QueryLog (ℕ × M →ₒ Option S)) (h : im.1 ≠ i) :
    projLog i ((⟨im, s⟩ : (_ : ℕ × M) × Option S) :: l) = projLog i l := by
  simp [projLog, h]

theorem projLog_cons_none (i : ℕ) (im : ℕ × M) (l : QueryLog (ℕ × M →ₒ Option S)) :
    projLog i ((⟨im, none⟩ : (_ : ℕ × M) × Option S) :: l) = projLog i l := by
  simp [projLog]

/-- **Simulation.** Running the reduction's simulation of user `i = before.length` against the
challenge signing oracle matches the `n`-user signing oracle on the full key list. Its output log
is the multi-user log restricted to user `i`. -/
theorem run_implR (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (before after : List (PK × SK)) (pk : PK) (sk : SK) (pks : List PK) {α : Type}
    (oa : OracleComp (unifSpec + (ℕ × M →ₒ Option S)) α) :
    alg.runWithSigningOracle pk sk (simulateQ (implR alg before after) oa) =
      (fun z => (z.1, projLog before.length z.2)) <$>
        (muAlg alg n).runWithSigningOracle pks (before ++ (pk, sk) :: after) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [projLog]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases t with t | ⟨j, m⟩
    · rw [implR_inl, runWithSigningOracle_liftM_bind, runWithSigningOracle_ambientQuery_bind,
        map_bind]
      exact bind_congr ih
    · have ho := others_getElem? before after pk sk j
      by_cases hj : j = before.length
      · subst hj
        rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at ho
        have hk : (before ++ (pk, sk) :: after)[before.length]? = some (pk, sk) := by simp
        simp only [implR_inr, signR_apply, ho, bind_map_left,
          runWithSigningOracle_signingQuery_bind,
          muAlg_sign_of_getElem?_eq_some alg n pks _ _ m pk sk hk, map_bind]
        rw [runWithSigningOracle_signingQuery_bind]
        refine bind_congr fun σ => ?_
        rw [ih, Functor.map_map, Functor.map_map]
        congr 1
        funext z
        simp [projLog_cons_self]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)] at ho
        cases hkj : (before ++ (pk, sk) :: after)[j]? with
        | none =>
          rw [hkj, Option.map_none] at ho
          simp only [implR_inr, signR_apply, ho, pure_bind,
            runWithSigningOracle_signingQuery_bind,
            muAlg_sign_of_getElem?_eq_none alg n pks _ j m hkj, ih, Functor.map_map]
          congr 1
          funext z
          simp [projLog_cons_none]
        | some kp =>
          obtain ⟨pk', sk'⟩ := kp
          rw [hkj, Option.map_some] at ho
          simp only [implR_inr, signR_apply, ho, runWithSigningOracle_liftM_bind, bind_map_left,
            runWithSigningOracle_signingQuery_bind,
            muAlg_sign_of_getElem?_eq_some alg n pks _ j m pk' sk' hkj, map_bind, ih,
            Functor.map_map]
          refine bind_congr fun σ => ?_
          congr 1
          funext z
          simp [projLog_cons_of_ne, hj]

/-- A pair in user `i`'s projected log was returned by user `i`. -/
theorem mem_of_mem_projLog (i : ℕ) (log : QueryLog (ℕ × M →ₒ Option S)) (m : M) (σ : S)
    (h : (⟨m, σ⟩ : (_ : M) × S) ∈ projLog i log) :
    (⟨(i, m), some σ⟩ : (_ : ℕ × M) × Option S) ∈ log := by
  obtain ⟨⟨⟨j, m'⟩, s⟩, hw, hd⟩ := List.mem_filterMap.mp h
  by_cases hj : j = i
  · subst hj
    cases s with
    | none => simp at hd
    | some σ' =>
      simp only [ite_true, Option.map_some, Option.some.injEq, Sigma.mk.injEq] at hd
      obtain ⟨rfl, hσ⟩ := hd
      have : σ' = σ := eq_of_heq hσ
      subst this
      exact hw
  · simp [hj] at hd

open scoped Classical in
/-- The single-user experiment of `reduce alg n i fallback adv`, written as a run of the `n`-user
game on the key list `before ++ (pk, sk) :: after`. -/
theorem experiment_reduce (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (fallback : S)
    (adv : StrongUnforgeableAdversary (muAlg alg n)) :
    strongUnforgeableExperiment (reduce alg n i fallback adv) = do
      let (pk, sk) ← alg.keygen
      let before ← genKeys alg i
      let after ← genKeys alg (n - 1 - i)
      let z ← (muAlg alg n).runWithSigningOracle
        (before.map Prod.fst ++ pk :: after.map Prod.fst) (before ++ (pk, sk) :: after)
        (adv.main (before.map Prod.fst ++ pk :: after.map Prod.fst))
      let v ← alg.verify pk z.1.1.2 (z.1.2.getD fallback)
      return (!signingLogContains (projLog before.length z.2) z.1.1.2
        (z.1.2.getD fallback) && v) := by
  simp only [strongUnforgeableExperiment, reduce]
  congr 1
  funext x
  obtain ⟨pk, sk⟩ := x
  simp only [runWithSigningOracle_liftM_bind, bind_assoc]
  congr 1
  funext before
  congr 1
  funext after
  rw [bind_pure_comp, runWithSigningOracle_map,
    run_implR alg n before after pk sk (before.map Prod.fst ++ pk :: after.map Prod.fst)]
  simp

/-! ## The guessing bound -/

/-- Two independent draws commute under any event of a continuation. -/
theorem pr_swap {α β γ : Type} (mx : ProbComp α) (my : ProbComp β) (f : α → β → ProbComp γ)
    (p : γ → Prop) :
    Pr{let y ← mx >>= fun a => my >>= fun b => f a b}[p y] =
      Pr{let y ← my >>= fun b => mx >>= fun a => f a b}[p y] := by
  simp only [map_bind]
  exact prEvent_bind_bind_swap_of_uniform mx my (fun a b => p <$> f a b)

open scoped Classical in
/-- One run of the `n`-user game on the key list `keys`, reporting the forged user and whether the
forger won. -/
@[expose] noncomputable def body (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (adv : StrongUnforgeableAdversary (muAlg alg n)) (keys : List (PK × SK)) :
    ProbComp (ℕ × Bool) := do
  let z ← (muAlg alg n).runWithSigningOracle (keys.map Prod.fst) keys
    (adv.main (keys.map Prod.fst))
  let v ← (muAlg alg n).verify (keys.map Prod.fst) z.1.1 z.1.2
  return (z.1.1.1, !signingLogContains z.2 z.1.1 z.1.2 && v)

open scoped Classical in
/-- The `n`-user win splits over the forged user. -/
theorem experiment_le_sum (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (adv : StrongUnforgeableAdversary (muAlg alg n)) :
    Pr{let b ← strongUnforgeableExperiment adv}[b = true] ≤
      ∑ i ∈ Finset.range n,
        Pr{let x ← genKeys alg n >>= body alg n adv}[x.1 = i ∧ x.2 = true] := by
  refine le_trans ?_ (prEvent_exists_finset_le _ _ _)
  simp only [strongUnforgeableExperiment, muAlg, bind_assoc, pure_bind]
  apply prEvent_bind_mono_of_forall_le_of_support
  intro keys hkeys
  have hlen : (keys.map Prod.fst).length = n := by
    simp [length_of_mem_support_genKeys alg n keys hkeys]
  simp only [body]
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨⟨im, s⟩, log⟩
  apply prEvent_bind_mono_of_forall_le_of_support
  intro v hv
  dsimp only at hv ⊢
  cases v with
  | false => simp
  | true =>
    have hi := lt_of_mem_support_verify alg n _ hlen im s (by simpa [muAlg] using hv)
    simp only [signingLogContains]
    by_cases hc : (⟨im, s⟩ : (_ : ℕ × M) × Option S) ∈ log <;> simp [hi, hc]

open scoped Classical in
/-- Forgeries on user `i` are forgeries of the reduction for user `i`. -/
theorem pr_user_le (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (hi : i < n) (fallback : S)
    (adv : StrongUnforgeableAdversary (muAlg alg n)) :
    Pr{let x ← genKeys alg n >>= body alg n adv}[x.1 = i ∧ x.2 = true] ≤
      Pr{let b ← strongUnforgeableExperiment (reduce alg n i fallback adv)}[b = true] := by
  have hn : n = i + 1 + (n - 1 - i) := by omega
  calc Pr{let x ← genKeys alg n >>= body alg n adv}[x.1 = i ∧ x.2 = true]
      = Pr{let x ← genKeys alg i >>= fun before => alg.keygen >>= fun kp =>
          genKeys alg (n - 1 - i) >>= fun after =>
            body alg n adv (before ++ kp :: after)}[x.1 = i ∧ x.2 = true] := by
        have hsplit : genKeys alg n = (genKeys alg i >>= fun before => alg.keygen >>= fun kp =>
            genKeys alg (n - 1 - i) >>= fun after => pure (before ++ kp :: after)) := by
          conv_lhs => rw [hn]
          exact genKeys_split alg (n - 1 - i) i
        rw [hsplit]
        simp only [bind_assoc, pure_bind]
    _ = Pr{let x ← alg.keygen >>= fun kp => genKeys alg i >>= fun before =>
          genKeys alg (n - 1 - i) >>= fun after =>
            body alg n adv (before ++ kp :: after)}[x.1 = i ∧ x.2 = true] := pr_swap _ _ _ _
    _ ≤ _ := by
        rw [experiment_reduce]
        apply prEvent_bind_mono_of_forall_le
        rintro ⟨pk, sk⟩
        apply prEvent_bind_mono_of_forall_le_of_support
        intro before hb
        have hbl := length_of_mem_support_genKeys alg i before hb
        apply prEvent_bind_mono_of_forall_le
        intro after
        simp only [body]
        have hmap : (before ++ (pk, sk) :: after).map Prod.fst =
            before.map Prod.fst ++ pk :: after.map Prod.fst := by simp
        rw [hmap]
        apply prEvent_bind_mono_of_forall_le
        rintro ⟨⟨⟨j, m⟩, s⟩, log⟩
        by_cases hj : j = i
        · subst hj
          have hpk : (before.map Prod.fst ++ pk :: after.map Prod.fst)[j]? = some pk := by
            rw [List.getElem?_append_right (by simp [hbl])]
            simp [hbl]
          cases s with
          | none => simp [muAlg, hpk]
          | some σ =>
            simp only [muAlg, hpk, Option.getD_some, hbl]
            apply prEvent_bind_mono_of_forall_le
            intro v
            simp only [signingLogContains]
            by_cases h1 : (⟨(j, m), some σ⟩ : (_ : ℕ × M) × Option S) ∈ log
            · cases v <;> simp [h1]
            · have h2 : (⟨m, σ⟩ : (_ : M) × S) ∉ projLog j log :=
                fun h => h1 (mem_of_mem_projLog j log m σ h)
              cases v <;> simp [h1, h2]
        · simp [hj]

open scoped Classical in
/-- **Multi-user SUF-CMA** (standard model: the only ambient oracle is uniform sampling).

Fix any scheme `alg`, user count `n`, and forger `adv` against `muAlg alg n`.
The multi-user SUF-CMA advantage of `adv` is at most the sum over `i < n` of the single-user
SUF-CMA advantage of `reduce alg n i fallback adv`.
Each reduction makes at most as many signing queries as `adv`
(`reduce_queryBound`). -/
theorem mu_suf_le_sum (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (fallback : S)
    (adv : StrongUnforgeableAdversary (muAlg alg n)) :
    strongUnforgeableAdvantage ProbCompRuntime.probComp adv ≤
      ∑ i ∈ Finset.range n, strongUnforgeableAdvantage ProbCompRuntime.probComp
        (reduce alg n i fallback adv) := by
  have key := (experiment_le_sum alg n adv).trans
    (Finset.sum_le_sum fun i hi => pr_user_le alg n i (Finset.mem_range.mp hi) fallback adv)
  simpa only [strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    prEvent_eq_evalDist_of_discrete, Set.ofPred_eq_eq_singleton] using key

/-- **Query budget of `reduce`.** If `adv` makes at most `qs` signing queries on every public-key
list, then `reduce alg n i fallback adv` also makes at most `qs` signing queries. -/
theorem reduce_queryBound (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (fallback : S)
    (adv : StrongUnforgeableAdversary (muAlg alg n)) (qs : ℕ)
    (h : ∀ pks, IsQueryBoundP (adv.main pks) (fun t => t.isRight = true) qs) (pk : PK) :
    IsQueryBoundP ((reduce alg n i fallback adv).main pk) (fun t => t.isRight = true) qs := by
  simp only [reduce]
  rw [show qs = 0 + (0 + (qs + 0)) by simp]
  refine isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun before _ => ?_
  refine isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun after _ => ?_
  refine isQueryBoundP_bind ?_ fun _ _ => isQueryBoundP_pure _ _ _
  apply (h _).simulateQ_of_step
  · rintro (t | ⟨j, m⟩) ht
    · simp at ht
    · rw [implR_inr, signR_apply]
      split
      · exact (isQueryBoundP_liftM_isRight _).mono (by omega)
      · simp
      · simp
  · rintro (t | im) ht
    · rw [implR_inl]
      exact isQueryBoundP_liftM_isRight _
    · simp at ht

end SignatureAlg.MultiUser
