/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.PRF
public import VCVio.CryptoFoundations.SyncSignatureAlg.Unforgeability
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# Answering signing queries with a signer that queries an ideal PRF

Some synchronized signature schemes derive their signing randomness from a PRF. This file models
such a signer as a `SyncSignatureAlg` over `OracleComp (PRFScheme.PRFOracleSpec D Response)`: it
may sample uniformly and query a function `D → Response`. When that function is a random function,
the signer should behave like a direct signer that samples its randomness itself. This file lifts
that comparison from one signing call to a whole run of any program that makes signing queries,
including repeated epochs and failed signatures.

`signingHandler` answers the adversary's queries: it passes uniform sampling through and answers
signing queries with the scheme's signing oracle `SyncSignatureAlg.signingOracle`, which records
each epoch's first request in a `SyncSignatureAlg.History`. The signer's function queries are left
open. `idealHandler` answers those function queries with the ideal PRF handler
`PRFScheme.prfIdealQueryImpl` and keeps the signing history and the PRF cache as one state.
`simulateQ_prfIdeal_signingHandler_run` relates it to running the two handlers one after the
other.

The ideal handler caches whole PRF responses, so a later function query at a cached input returns
the same response. `idealHandler_run_evalDistEq` is the main result. It assumes that, while a
freshness invariant on the history and cache holds, one signing call at an unused epoch has the
distribution of the direct signer and keeps the invariant. It concludes that running any program
with `idealHandler` and then dropping the cache has the distribution of
`SyncSignatureAlg.runWithSigningOracle` with the direct signer.
`simulateQ_prfIdeal_signingHandler_run'_evalDistEq` states the same conclusion for running the
program with `signingHandler` and then answering the signer's function queries with the ideal PRF
handler.

## References

- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055), Definition 8 (SY-UF-CMA).
-/

public section
namespace SyncSignatureAlg.PRFSimulation
open OracleComp OracleSpec

variable {D Response M PK SK Sig E : Type} [DecidableEq E]

/-- Answer the adversary's queries with a signer that queries a PRF. Uniform sampling passes
through, and signing queries go to `alg.signingOracle sk`. The result still makes the signer's
function queries. -/
@[expose] def signingHandler
    (alg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (sk : SK) : QueryImpl (unifSpec + signingSpec E M Sig)
      (StateT (History E M Sig) (OracleComp (PRFScheme.PRFOracleSpec D Response))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (PRFScheme.PRFOracleSpec D Response))).liftTarget
    (StateT (History E M Sig) (OracleComp (PRFScheme.PRFOracleSpec D Response))) +
      alg.signingOracle sk

/-- Only a signing query at an unused epoch runs the signer. So if each signer call makes at most
`budget` function queries, one adversary query makes at most `budget` function queries when it is
a signing query and none when it is a uniform-sampling query. -/
theorem signingHandler_query_bound
    (alg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (sk : SK) (budget : ℕ)
    (hsign : ∀ ep msg, IsQueryBoundP (alg.sign sk ep msg) (fun q => q.isRight = true) budget)
    (query : (unifSpec + signingSpec E M Sig).Domain) (history : History E M Sig) :
    IsQueryBoundP ((signingHandler alg sk query).run history)
      (fun q => q.isRight = true) (if query.isRight then budget else 0) := by
  cases query with
  | inl q =>
      simp [signingHandler, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
        OracleComp.liftM_eq_liftM_liftM (spec := unifSpec)]
  | inr request =>
      rcases request with ⟨ep, msg⟩
      change IsQueryBoundP (alg.signingOracle sk (ep, msg) history)
        (fun q => q.isRight = true) budget
      cases hused : history ep with
      | some previous =>
          rcases previous with ⟨first, answer⟩
          rw [signingOracle_used (h := hused)]
          trivial
      | none =>
          rw [signingOracle_unused (h := hused)]
          change IsQueryBoundP (alg.sign sk ep msg >>= fun answer =>
            pure (answer, Function.update history ep (some (msg, answer))))
            (fun q => q.isRight = true) budget
          simpa only [Nat.add_zero] using isQueryBoundP_bind (hsign ep msg) (fun answer _ =>
            (show IsQueryBoundP (pure
              (answer, Function.update history ep (some (msg, answer))) :
                OracleComp (PRFScheme.PRFOracleSpec D Response) _)
              (fun q => q.isRight = true) 0 from trivial))

/-- A program that makes at most `qs` signing queries, run through `signingHandler` with a signer
that makes at most `budget` function queries per call, makes at most `qs * budget` function
queries. Every signing query is charged, including one at a used epoch, which runs no signer.
`signingHandler_run_query_bound_min` charges at most one signing query per epoch at which the
signer queries the function. -/
theorem signingHandler_run_query_bound
    (alg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (sk : SK) (budget qs : ℕ)
    (hsign : ∀ ep msg, IsQueryBoundP (alg.sign sk ep msg) (fun q => q.isRight = true) budget)
    {A : Type} (program : OracleComp (unifSpec + signingSpec E M Sig) A)
    (hprogram : IsQueryBoundP program (fun q => q.isRight = true) qs)
    (history : History E M Sig) :
    IsQueryBoundP ((simulateQ (signingHandler alg sk) program).run history)
      (fun q => q.isRight = true) (qs * budget) := by
  apply hprogram.simulateQ_run_of_step_le (cost := budget) (impl := signingHandler alg sk)
  · intro query hp history
    change query.isRight = true at hp
    simpa only [hp, ite_true] using signingHandler_query_bound alg sk budget hsign query history
  · intro query hp history
    change ¬ query.isRight = true at hp
    simpa only [ite_eq_right hp] using
      signingHandler_query_bound alg sk budget hsign query history

/-- A program that makes at most `qs` signing queries, run through `signingHandler` from `history`
with a signer that makes at most `budget` function queries at an epoch of `S` and none at any other
epoch, makes at most `min qs k * budget` function queries, where `k` is the number of epochs of `S`
unused in `history`. Only a signing query at an unused epoch runs the signer, and it uses up that
epoch. -/
theorem signingHandler_run_query_bound_min_unused
    (alg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (sk : SK) (budget qs : ℕ) (S : Finset E)
    (hsign : ∀ ep msg, IsQueryBoundP (alg.sign sk ep msg) (fun q => q.isRight = true)
      (if ep ∈ S then budget else 0))
    {A : Type} (program : OracleComp (unifSpec + signingSpec E M Sig) A)
    (hprogram : IsQueryBoundP program (fun q => q.isRight = true) qs)
    (history : History E M Sig) :
    IsQueryBoundP ((simulateQ (signingHandler alg sk) program).run history)
      (fun q => q.isRight = true) (min qs {ep ∈ S | (history ep).isNone}.card * budget) := by
  induction program using OracleComp.inductionOn generalizing qs history with
  | pure value => simp
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at hprogram
    rw [simulateQ_query_bind, StateT.run_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, id_eq]
    rcases t with q | ⟨ep, msg⟩
    · have hstep := signingHandler_query_bound alg sk budget
        (fun ep msg => (hsign ep msg).mono (by split <;> omega)) (Sum.inl q) history
      refine isQueryBoundP_bind_le (m := min qs {ep ∈ S | (history ep).isNone}.card * budget)
        hstep (fun x hx => ?_) (by simp)
      have hx2 : x.2 = history := by
        simp only [add_apply_inl, signingHandler, QueryImpl.add_apply_inl,
          QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
          OracleComp.liftM_eq_liftM_liftM (spec := unifSpec), OracleQuery.liftM_add_left_query,
          StateT.run_monadLift, monadLift_self, bind_pure_comp, MonadAttach.support_map,
          support_liftM, OracleQuery.input_query, OracleQuery.cont_query, Set.range_id,
          Set.image_univ, Set.mem_range] at hx
        obtain ⟨y, rfl⟩ := hx
        rfl
      rw [← hx2]
      exact ih x.1 qs (by simpa using hprogram.2 x.1) x.2
    · have hqs : 0 < qs := by simpa using hprogram.1
      have hrest := fun u => ih u (qs - 1) (by simpa using hprogram.2 u)
      cases hused : history ep with
      | some previous =>
          have hstep : IsQueryBoundP ((signingHandler alg sk (Sum.inr (ep, msg))).run history)
              (fun q => q.isRight = true) 0 := by
            change IsQueryBoundP (alg.signingOracle sk (ep, msg) history) _ 0
            rw [signingOracle_used (h := hused)]
            trivial
          refine isQueryBoundP_bind_le
            (m := min (qs - 1) {ep ∈ S | (history ep).isNone}.card * budget) hstep
            (fun x hx => ?_) ?_
          · change x ∈ support (alg.signingOracle sk (ep, msg) history) at hx
            rw [signingOracle_used (h := hused), support_pure, Set.mem_singleton_iff] at hx
            subst hx
            exact hrest none history
          · rw [zero_add]
            exact Nat.mul_le_mul_right budget (min_le_min (Nat.sub_le qs 1) le_rfl)
      | none =>
          have hstep : IsQueryBoundP ((signingHandler alg sk (Sum.inr (ep, msg))).run history)
              (fun q => q.isRight = true) (if ep ∈ S then budget else 0) := by
            change IsQueryBoundP (alg.signingOracle sk (ep, msg) history) _ _
            rw [signingOracle_unused (h := hused)]
            change IsQueryBoundP (alg.sign sk ep msg >>= fun answer =>
              pure (answer, Function.update history ep (some (msg, answer)))) _ _
            simpa only [Nat.add_zero] using isQueryBoundP_bind (hsign ep msg) (fun answer _ =>
              (show IsQueryBoundP (pure (answer, Function.update history ep (some (msg, answer))) :
                OracleComp (PRFScheme.PRFOracleSpec D Response) _) (fun q => q.isRight = true) 0
                from trivial))
          have hsupp : ∀ x ∈ support ((signingHandler alg sk (Sum.inr (ep, msg))).run history),
              x.2 = Function.update history ep (some (msg, x.1)) := by
            intro x hx
            change x ∈ support (alg.signingOracle sk (ep, msg) history) at hx
            rw [signingOracle_unused (h := hused)] at hx
            simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
            obtain ⟨answer, _, rfl⟩ := hx
            rfl
          by_cases hS : ep ∈ S
          · have hcard : ∀ (f : E → Option (M × Option Sig)) (v : M × Option Sig), f ep = none →
                {e ∈ S | (Function.update f ep (some v) e).isNone}.card =
                  {e ∈ S | (f e).isNone}.card - 1 := by
              intro f v hf
              rw [← Finset.card_erase_of_mem (s := {e ∈ S | (f e).isNone}) (a := ep)
                (by simp [hS, hf])]
              congr 1
              ext e
              by_cases he : e = ep
              · subst he
                simp
              · simp [he]
            have hpos : 0 < {e ∈ S | (history e).isNone}.card :=
              Finset.card_pos.mpr ⟨ep, by simp [hS, hused]⟩
            refine isQueryBoundP_bind_le
              (m := min (qs - 1) ({e ∈ S | (history e).isNone}.card - 1) * budget) hstep
              (fun x hx => (hrest x.1 x.2).mono (le_of_eq (by
                rw [hsupp x hx]
                exact congrArg (fun c => min (qs - 1) c * budget)
                  (hcard history (msg, x.1) hused)))) ?_
            have hmin : min (qs - 1) ({e ∈ S | (history e).isNone}.card - 1) + 1 =
                min qs {e ∈ S | (history e).isNone}.card := by omega
            simp only [hS, ↓reduceIte]
            rw [← hmin]
            exact le_of_eq (by ring)
          · have hcard : ∀ (f : E → Option (M × Option Sig)) (v : M × Option Sig),
                {e ∈ S | (Function.update f ep (some v) e).isNone} = {e ∈ S | (f e).isNone} :=
              fun f v => Finset.filter_congr fun e he => by
                rw [Function.update_of_ne (ne_of_mem_of_not_mem he hS)]
            refine isQueryBoundP_bind_le
              (m := min (qs - 1) {e ∈ S | (history e).isNone}.card * budget) hstep
              (fun x hx => (hrest x.1 x.2).mono (le_of_eq (by
                rw [hsupp x hx]
                exact congrArg (fun s => min (qs - 1) s.card * budget)
                  (hcard history (msg, x.1))))) ?_
            simp only [hS, ↓reduceIte, zero_add]
            exact Nat.mul_le_mul_right budget (min_le_min (Nat.sub_le qs 1) le_rfl)

/-- A program that makes at most `qs` signing queries, run through `signingHandler` with a signer
that makes at most `budget` function queries at an epoch of `S` and none at any other epoch, makes
at most `min qs S.card * budget` function queries. Only the first signing query at an epoch of `S`
can make function queries. -/
theorem signingHandler_run_query_bound_min
    (alg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (sk : SK) (budget qs : ℕ) (S : Finset E)
    (hsign : ∀ ep msg, IsQueryBoundP (alg.sign sk ep msg) (fun q => q.isRight = true)
      (if ep ∈ S then budget else 0))
    {A : Type} (program : OracleComp (unifSpec + signingSpec E M Sig) A)
    (hprogram : IsQueryBoundP program (fun q => q.isRight = true) qs)
    (history : History E M Sig) :
    IsQueryBoundP ((simulateQ (signingHandler alg sk) program).run history)
      (fun q => q.isRight = true) (min qs S.card * budget) :=
  (signingHandler_run_query_bound_min_unused alg sk budget qs S hsign program hprogram
    history).mono (Nat.mul_le_mul_right budget (min_le_min le_rfl (Finset.card_filter_le _ _)))

/-- With the function queries answered by the real PRF at `key`, the signing handler of a signer
that queries the PRF runs as the signing oracle of a direct signer, provided each signing call
does: the signer `alg.sign sk`, with its function queries answered by `prf.eval key`, is the
program `directAlg.sign dsk`. This is the real-PRF counterpart of `idealHandler_run_evalDistEq`,
and it is an equality of programs. -/
theorem simulateQ_prfReal_signingHandler_run {Key SK' A : Type}
    (prf : PRFScheme Key D Response) (key : Key)
    (alg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (sk : SK) (directAlg : SyncSignatureAlg ProbComp M PK SK' Sig E) (dsk : SK')
    (hsign : ∀ ep msg,
      simulateQ (prf.prfRealQueryImpl key) (alg.sign sk ep msg) = directAlg.sign dsk ep msg)
    (program : OracleComp (unifSpec + signingSpec E M Sig) A) (history : History E M Sig) :
    simulateQ (prf.prfRealQueryImpl key)
        ((simulateQ (signingHandler alg sk) program).run history) =
      directAlg.runWithSigningOracle dsk program history := by
  apply simulateQ_StateT_compose
  intro query history
  cases query with
  | inl q =>
      simp [signingHandler, PRFScheme.prfRealQueryImpl, QueryImpl.passthrough_add,
        QueryImpl.add_apply_inl, OracleComp.liftM_eq_liftM_liftM (spec := unifSpec)]
  | inr request =>
      rcases request with ⟨ep, msg⟩
      change simulateQ (prf.prfRealQueryImpl key) (alg.signingOracle sk (ep, msg) history) =
        directAlg.signingOracle dsk (ep, msg) history
      cases hused : history ep with
      | some previous =>
          rcases previous with ⟨first, answer⟩
          rw [signingOracle_used (h := hused), signingOracle_used (h := hused)]
          simp
      | none =>
          rw [signingOracle_unused (h := hused), signingOracle_unused (h := hused)]
          simp only [simulateQ_bind, simulateQ_pure, hsign]

/-- Answer the adversary's queries with `signingHandler`, and the signer's function queries with
the ideal PRF handler. The state is the signing history together with the PRF cache. -/
@[expose] def idealHandler [DecidableEq D] [SampleableType Response]
    (alg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (sk : SK) : QueryImpl (unifSpec + signingSpec E M Sig)
      (StateT (History E M Sig × (D →ₒ Response).QueryCache) ProbComp) :=
  (PRFScheme.prfIdealQueryImpl.mapStateTBase (signingHandler alg sk)).flattenStateT

section idealHandler

variable [DecidableEq D] [SampleableType Response]

/-- Running a program with `signingHandler` and then answering the remaining function queries
with the ideal PRF handler gives the run with `idealHandler`, up to reassociating the state. -/
theorem simulateQ_prfIdeal_signingHandler_run
    (alg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (sk : SK) {A : Type} (program : OracleComp (unifSpec + signingSpec E M Sig) A)
    (history : History E M Sig) (cache : (D →ₒ Response).QueryCache) :
    (simulateQ PRFScheme.prfIdealQueryImpl
      ((simulateQ (signingHandler alg sk) program).run history)).run cache =
      (fun z : A × (History E M Sig × (D →ₒ Response).QueryCache) =>
        ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (idealHandler alg sk) program).run (history, cache) :=
  simulateQ_mapStateTBase_run_eq_map_flattenStateT _ _ program history cache

/-- `simulateQ_prfIdeal_signingHandler_run` with the final cache dropped. -/
theorem simulateQ_prfIdeal_signingHandler_run'
    (alg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (sk : SK) {A : Type} (program : OracleComp (unifSpec + signingSpec E M Sig) A)
    (history : History E M Sig) (cache : (D →ₒ Response).QueryCache) :
    (simulateQ PRFScheme.prfIdealQueryImpl
      ((simulateQ (signingHandler alg sk) program).run history)).run' cache =
      Prod.map id Prod.fst <$> (simulateQ (idealHandler alg sk) program).run (history, cache) := by
  rw [StateT.run'_eq, simulateQ_prfIdeal_signingHandler_run, Functor.map_map]
  rfl

/-- A uniform-sampling query passes through `idealHandler` and changes neither state. -/
theorem idealHandler_inl
    (alg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (sk : SK) (q : ℕ) (history : History E M Sig) (cache : (D →ₒ Response).QueryCache) :
    (idealHandler alg sk (Sum.inl q)).run (history, cache) =
      (fun response => (response, (history, cache))) <$>
        (liftM (unifSpec.query q) : ProbComp (unifSpec.Range q)) := by
  simp [idealHandler, signingHandler, PRFScheme.prfIdealQueryImpl,
    QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, unifFwdImpl,
    OracleComp.liftM_eq_liftM_liftM (spec := unifSpec)]

/-- A signing query at a used epoch returns `none`, makes no PRF query and changes neither the
history nor the cache. -/
theorem idealHandler_used
    (alg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (sk : SK) (epoch : E) (message : M) (history : History E M Sig)
    (cache : (D →ₒ Response).QueryCache) (first : M) (answer : Option Sig)
    (hused : history epoch = some (first, answer)) :
    (idealHandler alg sk (Sum.inr (epoch, message))).run (history, cache) =
      pure (none, (history, cache)) := by
  rw [idealHandler, QueryImpl.flattenStateT_mapStateTBase_apply_run]
  change _ <$> (simulateQ PRFScheme.prfIdealQueryImpl
    (alg.signingOracle sk (epoch, message) history)).run cache = _
  rw [signingOracle_used alg sk history epoch message first answer hused]
  simp

/-- A signing query at an unused epoch runs the signer once against the ideal PRF and records the
first request and its answer, even when the answer is `none`. -/
theorem idealHandler_unused
    (alg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (sk : SK) (epoch : E) (message : M) (history : History E M Sig)
    (cache : (D →ₒ Response).QueryCache) (hunused : history epoch = none) :
    (idealHandler alg sk (Sum.inr (epoch, message))).run (history, cache) =
      (fun result => ((result.1,
        (Function.update history epoch (some (message, result.1)), result.2)) :
          (unifSpec + signingSpec E M Sig).Range (Sum.inr (epoch, message)) ×
            (History E M Sig × (D →ₒ Response).QueryCache))) <$>
        (simulateQ PRFScheme.prfIdealQueryImpl (alg.sign sk epoch message)).run cache := by
  rw [idealHandler, QueryImpl.flattenStateT_mapStateTBase_apply_run]
  change _ <$> (simulateQ PRFScheme.prfIdealQueryImpl
    (alg.signingOracle sk (epoch, message) history)).run cache = _
  rw [signingOracle_unused alg sk history epoch message hunused, simulateQ_bind,
    StateT.run_bind]
  simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp, Functor.map_map]

end idealHandler

section direct

variable {SK' : Type}

private theorem directHandler_inl (alg : SyncSignatureAlg ProbComp M PK SK' Sig E) (sk : SK')
    (q : ℕ) (history : History E M Sig) :
    ((unifSpec.passthrough + signingKernelOracle (alg.sign sk)) (Sum.inl q)).run history =
      (fun response => (response, history)) <$>
        (liftM (unifSpec.query q) : ProbComp (unifSpec.Range q)) := by
  simp [QueryImpl.passthrough_add, QueryImpl.add_apply_inl]

private theorem directHandler_inr (alg : SyncSignatureAlg ProbComp M PK SK' Sig E) (sk : SK')
    (request : E × M) (history : History E M Sig) :
    ((unifSpec.passthrough + signingKernelOracle (alg.sign sk)) (Sum.inr request)).run history =
      alg.signingOracle sk request history := by
  simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr]
  rfl

end direct

/-- Running a program with `idealHandler` and dropping the final PRF cache has the distribution of
running it against the direct signer's signing oracle, `directAlg.runWithSigningOracle`.

The hypotheses concern one signing call at an unused epoch, from a history and cache satisfying
the invariant `fresh`: `hsign` says the PRF-based signer under the ideal PRF has the direct
signer's distribution, and `hpreserve` says the call keeps `fresh`. Typically `fresh` says that the
cache holds no response at the PRF inputs of any unused epoch. -/
theorem idealHandler_run_evalDistEq {SK' A : Type} [DecidableEq D] [SampleableType Response]
    (oracleAlg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (directAlg : SyncSignatureAlg ProbComp M PK SK' Sig E) (osk : SK) (dsk : SK')
    (fresh : History E M Sig → (D →ₒ Response).QueryCache → Prop)
    (hsign : ∀ ep msg history cache, fresh history cache → history ep = none →
      (simulateQ PRFScheme.prfIdealQueryImpl (oracleAlg.sign osk ep msg)).run' cache =ᵈ
        directAlg.sign dsk ep msg)
    (hpreserve : ∀ ep msg history cache, fresh history cache → history ep = none →
      ∀ result ∈ support
        ((simulateQ PRFScheme.prfIdealQueryImpl (oracleAlg.sign osk ep msg)).run cache),
      fresh (Function.update history ep (some (msg, result.1))) result.2)
    (program : OracleComp (unifSpec + signingSpec E M Sig) A)
    (history : History E M Sig) (cache : (D →ₒ Response).QueryCache)
    (hfresh : fresh history cache) :
    Prod.map id Prod.fst <$>
      (simulateQ (idealHandler oracleAlg osk) program).run (history, cache) =ᵈ
      directAlg.runWithSigningOracle dsk program history := by
  unfold runWithSigningOracle runWithSigningKernel
  have hstep : ∀ (q : (unifSpec + signingSpec E M Sig).Domain)
      (state : History E M Sig × (D →ₒ Response).QueryCache), fresh state.1 state.2 →
      Prod.map id Prod.fst <$> (idealHandler oracleAlg osk q).run state =ᵈ
        ((unifSpec.passthrough + signingKernelOracle (directAlg.sign dsk)) q).run state.1 := by
    rintro (q | ⟨ep, msg⟩) ⟨hist, table⟩ htable
    · rw [idealHandler_inl, directHandler_inl]
      simp [Functor.map_map]
    · rw [directHandler_inr]
      cases hused : hist ep with
      | some previous =>
          rw [idealHandler_used oracleAlg osk ep msg hist table previous.1 previous.2 hused,
            signingOracle_used directAlg dsk hist ep msg previous.1 previous.2 hused]
          simp
      | none =>
          rw [idealHandler_unused oracleAlg osk ep msg hist table hused,
            signingOracle_unused directAlg dsk hist ep msg hused, Functor.map_map,
            bind_pure_comp]
          have hmap := (hsign ep msg hist table htable hused).map
            (fun answer => (answer, Function.update hist ep (some (msg, answer))))
          rw [StateT.run'_eq, Functor.map_map] at hmap
          exact hmap
  have hclosed : ∀ (q : (unifSpec + signingSpec E M Sig).Domain)
      (state : History E M Sig × (D →ₒ Response).QueryCache), fresh state.1 state.2 →
      ∀ result ∈ support ((idealHandler oracleAlg osk q).run state),
        fresh result.2.1 result.2.2 := by
    rintro (q | ⟨ep, msg⟩) ⟨hist, table⟩ htable result hresult
    · rw [idealHandler_inl, support_map] at hresult
      obtain ⟨_, _, rfl⟩ := hresult
      exact htable
    · cases hused : hist ep with
      | some previous =>
          rw [idealHandler_used oracleAlg osk ep msg hist table previous.1 previous.2 hused,
            support_pure, Set.mem_singleton_iff] at hresult
          subst result
          exact htable
      | none =>
          rw [idealHandler_unused oracleAlg osk ep msg hist table hused, support_map] at hresult
          obtain ⟨signed, hsigned, rfl⟩ := hresult
          exact hpreserve ep msg hist table htable hused signed hsigned
  have h := OracleComp.simulateQ_intertwine_of_invariant (idealHandler oracleAlg osk)
    (unifSpec.passthrough + signingKernelOracle (directAlg.sign dsk)) (fun state => pure state.1)
    (fun state => fresh state.1 state.2) hclosed
    (fun q state hstate => by
      simpa only [pure_bind, map_eq_bind_pure_comp, Function.comp_def, Prod.map, id] using
        hstep q state hstate)
    program (history, cache) hfresh
  refine evalDistEq_iff_evalDist_eq.mpr ?_
  simpa only [pure_bind, map_eq_bind_pure_comp, Function.comp_def, Prod.map, id] using h

/-- Running a program with `signingHandler`, answering the signer's function queries with the ideal
PRF handler from `cache`, and dropping the final cache has the distribution of running it against
the direct signer's signing oracle, `directAlg.runWithSigningOracle`. The hypotheses are those of
`idealHandler_run_evalDistEq`: `hsign` and `hpreserve` concern one signing call at an unused epoch
from a history and cache satisfying `fresh`, and `hfresh` says that `history` and `cache` satisfy
`fresh`. -/
theorem simulateQ_prfIdeal_signingHandler_run'_evalDistEq {SK' A : Type} [DecidableEq D]
    [SampleableType Response]
    (oracleAlg : SyncSignatureAlg (OracleComp (PRFScheme.PRFOracleSpec D Response)) M PK SK Sig E)
    (directAlg : SyncSignatureAlg ProbComp M PK SK' Sig E) (osk : SK) (dsk : SK')
    (fresh : History E M Sig → (D →ₒ Response).QueryCache → Prop)
    (hsign : ∀ ep msg history cache, fresh history cache → history ep = none →
      (simulateQ PRFScheme.prfIdealQueryImpl (oracleAlg.sign osk ep msg)).run' cache =ᵈ
        directAlg.sign dsk ep msg)
    (hpreserve : ∀ ep msg history cache, fresh history cache → history ep = none →
      ∀ result ∈ support
        ((simulateQ PRFScheme.prfIdealQueryImpl (oracleAlg.sign osk ep msg)).run cache),
      fresh (Function.update history ep (some (msg, result.1))) result.2)
    (program : OracleComp (unifSpec + signingSpec E M Sig) A)
    (history : History E M Sig) (cache : (D →ₒ Response).QueryCache)
    (hfresh : fresh history cache) :
    (simulateQ PRFScheme.prfIdealQueryImpl
      ((simulateQ (signingHandler oracleAlg osk) program).run history)).run' cache =ᵈ
      directAlg.runWithSigningOracle dsk program history := by
  rw [simulateQ_prfIdeal_signingHandler_run']
  exact idealHandler_run_evalDistEq oracleAlg directAlg osk dsk fresh hsign hpreserve program
    history cache hfresh

end SyncSignatureAlg.PRFSimulation
