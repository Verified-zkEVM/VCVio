/-
Copyright (c) 2026 Quang Dao, Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Oleksandr Vovkotrub
-/

module

public import VCVio.CryptoFoundations.FiatShamir.WithAbort.GhostBodies.GhostLayer

/-!
# Ghost-layer machinery for Fiat-Shamir with aborts: Projections

Projections of the ghost-instrumented run onto both hybrid games
(`ghostHybridImpl_proj_prog`, `ghostHybridImpl_proj_trans`) and the ghost-domain invariant
`ghostHybridImpl_preserves_signed_inv`.

Part of the hybrid signing-body development for the CMA-to-NMA reduction;
`VCVio.CryptoFoundations.FiatShamir.WithAbort.GhostBodies.Bodies` opens the
chain and holds the overview docstring.
-/

public section

open OracleComp OracleSpec
open scoped BigOperators ENNReal

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}

namespace FiatShamirWithAbort

/-! ## Projections of the ghost-instrumented run

The ghost-instrumented run projects onto the Prog hybrid by overlaying the ghost layer
onto the real one, and onto the Trans hybrid by forgetting the ghost layer. Both are
per-step state projections in the sense of `OracleComp.map_run_simulateQ_eq_of_query_map_eq`. -/

lemma onCache_run (M : Type) {α : Type}
    (action : StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp α)
    (s : (M × Commit →ₒ Chal).QueryCache × List M) :
    (onCache M action).run s = (fun ac : α × (M × Commit →ₒ Chal).QueryCache =>
      (ac.1, (ac.2, s.2))) <$> action.run s.1 := rfl

lemma hybridSignImpl_run (M : Type)
    (signBody : M → StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp
      (Option (Commit × Resp)))
    (msg : M) (c : (M × Commit →ₒ Chal).QueryCache) (l : List M) :
    (hybridSignImpl M signBody msg).run (c, l) =
      (fun ac : Option (Commit × Resp) × (M × Commit →ₒ Chal).QueryCache =>
        (ac.1, (ac.2, msg :: l))) <$> (signBody msg).run c := rfl

variable [DecidableEq Commit] [SampleableType Chal]
variable (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel)
  (M : Type) [DecidableEq M] (maxAttempts : ℕ)
variable (sim : Stmt → ProbComp (Option (Commit × Chal × Resp)))

lemma roStep_of_some {re : (M × Commit →ₒ Chal).QueryCache} {mc : M × Commit} {v : Chal}
    (h : re mc = some v) : roStep M re mc = pure (v, re) := by
  simp only [roStep, h]

lemma roStep_of_none {re : (M × Commit →ₒ Chal).QueryCache} {mc : M × Commit}
    (h : re mc = none) :
    roStep M re mc = uniformSample Chal >>= fun c => pure (c, re.cacheQuery mc c) := by
  simp only [roStep, h]

lemma hybridBaseImpl_run_ro (mc : M × Commit)
    (c : (M × Commit →ₒ Chal).QueryCache) (l : List M) :
    (hybridBaseImpl (Commit := Commit) (Chal := Chal) M (.inr mc)).run (c, l) =
      (fun cu : Chal × (M × Commit →ₒ Chal).QueryCache =>
        (cu.1, (cu.2, l))) <$> roStep M c mc := by
  rw [← randomOracle_run_eq_roStep]
  rfl

lemma ghostHybridImpl_run_ro_ghost_some (progSide : Bool) (pk : Stmt) (sk : Wit)
    {mc : M × Commit} {s : GhostState M Commit Chal} {v : Chal}
    (h : s.1.1.2 mc = some v) :
    (ghostHybridImpl ids M maxAttempts progSide pk sk (.inl (.inr mc))).run s =
      if progSide then pure (v, (s.1, true))
      else (fun cu : Chal × (M × Commit →ₒ Chal).QueryCache =>
        (cu.1, (((cu.2, s.1.1.2), s.1.2), true))) <$> roStep M s.1.1.1 mc := by
  simp only [ghostHybridImpl_apply, StateT.run_mk, h]

lemma ghostHybridImpl_run_ro_ghost_none (progSide : Bool) (pk : Stmt) (sk : Wit)
    {mc : M × Commit} {s : GhostState M Commit Chal}
    (h : s.1.1.2 mc = none) :
    (ghostHybridImpl ids M maxAttempts progSide pk sk (.inl (.inr mc))).run s =
      (fun cu : Chal × (M × Commit →ₒ Chal).QueryCache =>
        (cu.1, (((cu.2, s.1.1.2), s.1.2), s.2))) <$> roStep M s.1.1.1 mc := by
  simp only [ghostHybridImpl_apply, StateT.run_mk, h]

lemma ghostHybridImpl_run_sign (progSide : Bool) (pk : Stmt) (sk : Wit)
    (msg : M) (s : GhostState M Commit Chal) :
    (ghostHybridImpl ids M maxAttempts progSide pk sk (.inr msg)).run s =
      (fun alc : Option (Commit × Resp) ×
          ((M × Commit →ₒ Chal).QueryCache × (M × Commit →ₒ Chal).QueryCache) =>
        (alc.1, ((alc.2, msg :: s.1.2), s.2))) <$>
        (ghostSignBody ids M pk sk msg maxAttempts).run s.1.1 := rfl

/-- Per-step overlay projection: each step of the Prog-side ghost-instrumented handler
projects onto the corresponding step of the Prog hybrid handler. -/
lemma ghostHybridImpl_proj_prog (pk : Stmt) (sk : Wit)
    (t : ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))).Domain)
    (s : GhostState M Commit Chal) :
    Prod.map id (fun g : GhostState M Commit Chal =>
        (overlayCache M g.1.1.1 g.1.1.2, g.1.2)) <$>
        (ghostHybridImpl ids M maxAttempts true pk sk t).run s =
      ((hybridBaseImpl (Commit := Commit) (Chal := Chal) M +
          hybridSignImpl M (progSignBody ids M pk sk · maxAttempts)) t).run
        (overlayCache M s.1.1.1 s.1.1.2, s.1.2) := by
  rcases t with (n | mc) | msg
  · rw [ghostHybridImpl_apply, StateT.run_mk, Functor.map_map]
    rfl
  · refine Eq.trans ?_
      (hybridBaseImpl_run_ro M mc (overlayCache M s.1.1.1 s.1.1.2) s.1.2).symm
    cases hgh : s.1.1.2 mc with
    | some v =>
        rw [ghostHybridImpl_run_ro_ghost_some ids M maxAttempts true pk sk hgh,
          roStep_of_some M (overlayCache_apply_ghost_some M s.1.1.1 hgh)]
        simp
    | none =>
        rw [ghostHybridImpl_run_ro_ghost_none ids M maxAttempts true pk sk hgh, roStep, roStep,
          overlayCache_apply_ghost_none M s.1.1.1 hgh]
        cases s.1.1.1 mc <;> simp [overlayCache_cacheQuery_real_of_ghost_none M s.1.1.1 hgh]
  · refine Eq.trans ?_ (hybridSignImpl_run M (progSignBody ids M pk sk · maxAttempts) msg
      (overlayCache M s.1.1.1 s.1.1.2) s.1.2).symm
    rw [ghostHybridImpl_run_sign, ← run_ghostSignBody_overlay, Functor.map_map, Functor.map_map]
    rfl

/-- Per-step ghost-forgetting projection: each step of the Trans-side ghost-instrumented
handler projects onto the corresponding step of the Trans hybrid handler. -/
lemma ghostHybridImpl_proj_trans (pk : Stmt) (sk : Wit)
    (t : ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))).Domain)
    (s : GhostState M Commit Chal) :
    Prod.map id (fun g : GhostState M Commit Chal => (g.1.1.1, g.1.2)) <$>
        (ghostHybridImpl ids M maxAttempts false pk sk t).run s =
      ((hybridBaseImpl (Commit := Commit) (Chal := Chal) M +
          hybridSignImpl M (transSignBody ids M maxAttempts pk sk)) t).run
        (s.1.1.1, s.1.2) := by
  rcases t with (n | mc) | msg
  · rw [ghostHybridImpl_apply, StateT.run_mk, Functor.map_map]
    rfl
  · refine Eq.trans ?_ (hybridBaseImpl_run_ro M mc s.1.1.1 s.1.2).symm
    cases hgh : s.1.1.2 mc with
    | some v =>
        rw [ghostHybridImpl_run_ro_ghost_some ids M maxAttempts false pk sk hgh,
          ite_eq_right Bool.false_ne_true]
        exact Functor.map_map _ _ _
    | none =>
        rw [ghostHybridImpl_run_ro_ghost_none ids M maxAttempts false pk sk hgh]
        exact Functor.map_map _ _ _
  · refine Eq.trans ?_ (hybridSignImpl_run M (transSignBody ids M maxAttempts pk sk) msg
      s.1.1.1 s.1.2).symm
    rw [ghostHybridImpl_run_sign, ← run_ghostSignBody_fst_eq_transSignBody ids M maxAttempts pk sk
      msg s.1.1.1 s.1.1.2, Functor.map_map, Functor.map_map]
    rfl

/-! ## Ghost-domain invariant -/

/-- Support bound for the ghost writes of `ghostSignBody`: every ghost entry of an
output state was either already present or lies at the signed message `msg`. -/
lemma ghostSignBody_support_ghost (pk : Stmt) (sk : Wit) (msg : M) :
    ∀ (n : ℕ) (re gh : (M × Commit →ₒ Chal).QueryCache)
      (z : Option (Commit × Resp) ×
        ((M × Commit →ₒ Chal).QueryCache × (M × Commit →ₒ Chal).QueryCache)),
      z ∈ support ((ghostSignBody ids M pk sk msg n).run (re, gh)) →
      ∀ q : M × Commit, z.2.2 q ≠ none → gh q ≠ none ∨ q.1 = msg
  | 0, re, gh, z, hz, q, hq => by
    simp only [ghostSignBody, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact .inl hq
  | (n + 1), re, gh, z, hz, q, hq => by
    simp only [ghostSignBody, StateT.run_bind, OracleComp.liftM_run_StateT, bind_assoc,
      pure_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨⟨w, st⟩, -, c, -, _ | zr, -, hz⟩ := hz
    · simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hz
      refine (ghostSignBody_support_ghost pk sk msg n re _ z hz q hq).elim (fun hgh => ?_) .inr
      by_cases hqw : q = (msg, w)
      · exact .inr (by rw [hqw])
      · exact .inl (by rwa [QueryCache.cacheQuery_of_ne _ _ hqw] at hgh)
    · simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact .inl fun h => hq (by simp [uncacheQuery, h])

/-- Ghost-domain invariant: along any run of the ghost-instrumented handlers, every
ghost entry's message component has been recorded in the signed list. -/
lemma ghostHybridImpl_preserves_signed_inv (progSide : Bool) (pk : Stmt) (sk : Wit)
    (t : ((unifSpec + (M × Commit →ₒ Chal)) + (M →ₒ Option (Commit × Resp))).Domain)
    (s : GhostState M Commit Chal)
    (hs : ∀ q : M × Commit, s.1.1.2 q ≠ none → q.1 ∈ s.1.2) :
    ∀ z ∈ support ((ghostHybridImpl ids M maxAttempts progSide pk sk t).run s),
      ∀ q : M × Commit, z.2.1.1.2 q ≠ none → q.1 ∈ z.2.1.2 := by
  intro z hz
  rcases t with (n | mc) | msg <;> simp only [ghostHybridImpl_apply, StateT.run_mk] at hz
  · rw [support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · split at hz
    · split_ifs at hz
      · rw [support_pure, Set.mem_singleton_iff] at hz
        exact hz ▸ hs
      · rw [support_map] at hz
        obtain ⟨cu, -, rfl⟩ := hz
        exact hs
    · rw [support_map] at hz
      obtain ⟨cu, -, rfl⟩ := hz
      exact hs
  · rw [support_map] at hz
    obtain ⟨alc, halc, rfl⟩ := hz
    intro q hq
    rcases ghostSignBody_support_ghost ids M pk sk msg maxAttempts s.1.1.1 s.1.1.2
        alc halc q hq with hgh | rfl
    · exact List.mem_cons_of_mem _ (hs q hgh)
    · exact List.mem_cons_self

end FiatShamirWithAbort
