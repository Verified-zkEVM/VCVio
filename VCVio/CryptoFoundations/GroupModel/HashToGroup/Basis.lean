/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.GroupModel.HashToGroup.Provenance
public import VCVio.CryptoFoundations.GroupModel.Tracking

/-! # Tracking and symbolic instances of the hash-to-group oracle

The hash-to-group oracle `handle` keeps its cache as state of the game. The cache holds values,
not handles, and the adversary does not address it. Every reply to the adversary, fresh or
cached, is a new table entry, and a lookup the game makes for itself, `gameLookup`, pushes
nothing. This file gives the two other instances of the oracle in one group.

* `trackedHandle` is the tracking instance. It keeps the given handles `given` beside the hash
  state. Each reply is pushed by `pushGiven` as a new basis element, and its handle is appended
  to `given`. Each step keeps `Explains` (`explains_of_mem_support_trackedHandle`), and `given`
  gains exactly the reply handles (`given_of_mem_support_trackedHandle`). A tracking run with
  group queries can run a game handler beside `trackedHandle`, for example a signing oracle.
  When every step of that handler keeps `Explains`, every reachable state of the run keeps it
  (`explains_of_mem_support_run_trackedHandle`).
* `handleGiven` is `handle` with the same bookkeeping of `given`, and `handle` never reads
  `given`. Forgetting representations turns a step of `trackedHandle` into a step of
  `handleGiven` (`map_run_trackedHandle`), and forgetting `given` turns that into a step of
  `handle` (`map_run_handleGiven`). The same two maps act on whole runs with group queries and
  a game handler, when the same map turns each step of the game handler into the step of another
  handler (`run_trackedHandle_map_snd`, `run_handleGiven_map_snd`). Their composite
  `run_trackedHandle_map` maps a tracking run that observes the real values to the real run
  against `handle`.
* `symbolicHandle` is the symbolic instance over the variables `Origin n Label`. When every
  origin in the cache is the origin of its own label, a fresh label is a fresh variable and a
  repeated label pushes the same variable again (`symbolicHandle_run`). The empty cache has this
  property, and every step keeps it (`cache_of_mem_support_symbolicHandle`).
* Evaluate the variables at `x`, and observe equality on the evaluated values. Then the symbolic
  run maps to the run of the fixed oracle that decodes each origin `o` as `x o • g`
  (`run_symbolicHandle_evalHom`). So two handles to one variable hold equal values in both runs,
  and they are not a collision.

The design note `docs/design/group-models.md`, Section 4.5, describes the hash-to-group oracle.
-/

public section

namespace GroupModel.HashToGroup

open OracleComp OracleSpec Interaction

variable {Label C F G : Type}

/-! ## Tracking -/

/-- The tracking instance of the hash-to-group oracle in one group. The given handles `given` are
kept beside the hash state. Each reply, fresh or cached, is pushed by `pushGiven` as a new basis
element, and its handle is appended to `given`. -/
@[expose] def trackedHandle [DecidableEq Label] [CommSemiring F] (decode : C → G)
    (sample : Label → ProbComp C) :
    QueryImpl (handleSpec (S := Unit) Label (fun _ => Unit))
      (StateT (Tbl fun _ : Unit => Coeffs F × G)
        (StateT ((Unit → List Handle) × State Label C) ProbComp)) where
  toFun q tbl st := do
    let x ← (oracle decode sample q.data).run st.2
    let y ← (pushGiven () x.1 : StateT _ ProbComp Handle).run tbl
    pure ((⟨(), fun _ => [y.1]⟩, y.2), Function.update st.1 () (st.1 () ++ [y.1]), x.2)

/-- A tracked hash step runs `oracle` on the hash state, appends the reply with the basis
representation at the fresh handle, and appends that handle to `given`. -/
theorem trackedHandle_apply [DecidableEq Label] [CommSemiring F] (decode : C → G)
    (sample : Label → ProbComp C) (q : Message Label (fun _ : Unit => Handle))
    (tbl : Tbl fun _ : Unit => Coeffs F × G) (st : (Unit → List Handle) × State Label C) :
    ((trackedHandle decode sample q).run tbl).run st =
      (fun x => ((⟨(), fun _ => [(tbl ()).length]⟩,
          append tbl () (Pi.single (tbl ()).length 1, x.1)),
        Function.update st.1 () (st.1 () ++ [(tbl ()).length]), x.2)) <$>
        (oracle decode sample q.data).run st.2 := by
  simp [trackedHandle, pushGiven, push, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    StateT.run, map_eq_bind_pure_comp]

/-- Each tracked hash step keeps the representation invariant over the extended `given`. -/
theorem explains_of_mem_support_trackedHandle [DecidableEq Label] [CommSemiring F]
    [AddCommMonoid G] [Module F G] (decode : C → G) (sample : Label → ProbComp C)
    (q : Message Label (fun _ : Unit => Handle)) (tbl : Tbl fun _ : Unit => Coeffs F × G)
    (st : (Unit → List Handle) × State Label C) (ht : Explains st.1 tbl)
    (z : ((handleSpec (S := Unit) Label (fun _ => Unit)).Range q ×
      Tbl fun _ : Unit => Coeffs F × G) × (Unit → List Handle) × State Label C)
    (hz : z ∈ support (((trackedHandle decode sample q).run tbl).run st)) :
    Explains z.2.1 z.1.2 := by
  change z ∈ support ((oracle decode sample q.data).run st.2 >>= fun x =>
    (pushGiven () x.1 : StateT _ ProbComp Handle).run tbl >>= fun y =>
      pure ((⟨(), fun _ => [y.1]⟩, y.2), Function.update st.1 () (st.1 () ++ [y.1]), x.2)) at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨x, -, y, hy, rfl⟩ := hz
  exact explains_of_mem_support_pushGiven ht () x.1 y hy

/-- Each tracked hash step appends exactly its reply handles to `given`. -/
theorem given_of_mem_support_trackedHandle [DecidableEq Label] [CommSemiring F]
    (decode : C → G) (sample : Label → ProbComp C)
    (q : Message Label (fun _ : Unit => Handle)) (tbl : Tbl fun _ : Unit => Coeffs F × G)
    (st : (Unit → List Handle) × State Label C)
    (z : ((handleSpec (S := Unit) Label (fun _ => Unit)).Range q ×
      Tbl fun _ : Unit => Coeffs F × G) × (Unit → List Handle) × State Label C)
    (hz : z ∈ support (((trackedHandle decode sample q).run tbl).run st)) :
    z.2.1 () = st.1 () ++ z.1.1.groups () := by
  rw [trackedHandle_apply, support_map] at hz
  obtain ⟨x, -, rfl⟩ := hz
  simp

/-- A group query in a stack of two states runs in the base monad and leaves the inner state
unchanged. -/
private theorem run_run_impl [CommSemiring F] {S : Type} [DecidableEq S] {σ : Sig S}
    {V U : S → Type} [∀ s, AddCommMonoid (V s)] [∀ s, Module F (V s)] [∀ s, DecidableEq (U s)]
    (M : Model F σ V) (obs : (s : S) → V s → U s) {m : Type → Type} [Monad m] [LawfulMonad m]
    {τ : Type} (q : (spec F σ).Domain) (tbl : Tbl V) (st : τ) :
    ((impl M obs (StateT τ m) q).run tbl).run st =
      (fun p => (p, st)) <$> (impl M obs m q).run tbl := by
  cases q
  case eq =>
    simp only [impl_apply, StateT.run_bind, StateT.run_get, pure_bind]
    exact (map_pure (f := m) (fun p => (p, st)) _).symm
  all_goals exact (map_pure (f := m) (fun p => (p, st)) _).symm

/-- Every reachable state of a tracking run against `trackedHandle` beside a game handler `game`,
with group queries under any observation, from a state with the representation invariant, keeps
the invariant over the given handles of its inner state. The hypothesis `hgame` asks that every
step of `game` from a state with the invariant keeps it. -/
theorem explains_of_mem_support_run_trackedHandle [DecidableEq Label] [CommSemiring F]
    [AddCommMonoid G] [Module F G] {U : Unit → Type} [∀ s, DecidableEq (U s)]
    (obs : (s : Unit) → Coeffs F × G → U s) (decode : C → G) (sample : Label → ProbComp C)
    {ι : Type} {Γ : OracleSpec ι}
    (game : QueryImpl Γ (StateT (Tbl fun _ : Unit => Coeffs F × G)
      (StateT ((Unit → List Handle) × State Label C) ProbComp)))
    (hgame : ∀ t tbl (st : (Unit → List Handle) × State Label C), Explains st.1 tbl →
      ∀ z ∈ support (((game t).run tbl).run st), Explains z.2.1 z.1.2)
    {α : Type} (oa : OracleComp (spec F (discreteSig Unit) +
      (handleSpec (S := Unit) Label (fun _ => Unit) + Γ)) α)
    (tbl : Tbl fun _ : Unit => Coeffs F × G) (st : (Unit → List Handle) × State Label C)
    (ht : Explains st.1 tbl)
    (z : (α × Tbl fun _ : Unit => Coeffs F × G) × (Unit → List Handle) × State Label C)
    (hz : z ∈ support
      ((run (tracking (Model.discrete (F := F) fun _ : Unit => G)) obs
        (trackedHandle (F := F) decode sample + game) oa tbl).run st)) :
    Explains z.2.1 z.1.2 := by
  have hinv : QueryImpl.PreservesInv
      (QueryImpl.flattenStateT (impl (tracking (Model.discrete (F := F) fun _ : Unit => G)) obs
        (StateT ((Unit → List Handle) × State Label C) ProbComp) +
          (trackedHandle (F := F) decode sample + game)))
      (fun p : (Tbl fun _ : Unit => Coeffs F × G) × (Unit → List Handle) × State Label C =>
        Explains p.2.1 p.1) := by
    rintro (q | q | t) ⟨tbl, st⟩ ht z hz
    · simp only [QueryImpl.flattenStateT_apply, QueryImpl.add_apply_inl, StateT.run_mk,
        OracleSpec.add_apply_inl, run_run_impl, Functor.map_map, support_map, Set.mem_image] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      exact impl_tracking_preservesInv (G := fun _ : Unit => G) (m := ProbComp) st.1 q tbl ht p hp
    · simp only [QueryImpl.flattenStateT_apply, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact explains_of_mem_support_trackedHandle decode sample q tbl st ht y hy
    · simp only [QueryImpl.flattenStateT_apply, QueryImpl.add_apply_inr, StateT.run_mk,
        support_map, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact hgame t tbl st ht y hy
  obtain ⟨⟨a, tbl'⟩, st'⟩ := z
  refine simulateQ_run_preservesInv _ _ hinv oa (tbl, st) ht (a, tbl', st') ?_
  rw [simulateQ_flattenStateT_run]
  exact (mem_support_bind_iff _ _ _).2 ⟨_, hz, by simp⟩

/-- The hash-to-group oracle `handle` with the given handles `given` kept beside the hash state:
each reply handle is appended to `given`. The step of `handle` never reads `given`. This handler
is the target of the game hypothesis of `run_map` for `trackedHandle`. -/
@[expose] def handleGiven [DecidableEq Label] [Zero G] (decode : C → G)
    (sample : Label → ProbComp C) :
    QueryImpl (handleSpec (S := Unit) Label (fun _ => Unit))
      (StateT (Tbl fun _ : Unit => G) (StateT ((Unit → List Handle) × State Label C) ProbComp))
    where
  toFun q tbl st :=
    (fun z => (z.1, Function.update st.1 () (st.1 () ++ z.1.1.groups ()), z.2)) <$>
      ((handle decode sample q).run tbl).run st.2

/-- Forgetting `given` turns a step of `handleGiven` into the step of `handle`. -/
theorem map_run_handleGiven [DecidableEq Label] [Zero G] (decode : C → G)
    (sample : Label → ProbComp C) (q : Message Label (fun _ : Unit => Handle))
    (tbl : Tbl fun _ : Unit => G) (st : (Unit → List Handle) × State Label C) :
    Prod.map id Prod.snd <$> ((handleGiven decode sample q).run tbl).run st =
      ((handle decode sample q).run tbl).run st.2 := by
  change Prod.map id Prod.snd <$> ((fun z => (z.1, Function.update st.1 ()
    (st.1 () ++ z.1.1.groups ()), z.2)) <$> ((handle decode sample q).run tbl).run st.2) = _
  rw [Functor.map_map]
  exact id_map _

/-- Forgetting representations turns a step of `trackedHandle` into the step of `handleGiven` on
the real table. This is the game hypothesis of `run_map`. -/
theorem map_run_trackedHandle [DecidableEq Label] [CommSemiring F] [AddCommMonoid G]
    (decode : C → G) (sample : Label → ProbComp C)
    (q : Message Label (fun _ : Unit => Handle)) (tbl : Tbl fun _ : Unit => Coeffs F × G) :
    Prod.map id (mapTbl fun _ => Prod.snd) <$> (trackedHandle decode sample q).run tbl =
      (handleGiven decode sample q).run (mapTbl (fun _ => Prod.snd) tbl) := by
  refine StateT.ext fun st => ?_
  rw [StateT.run_map, trackedHandle_apply]
  change _ = (fun z => (z.1, Function.update st.1 () (st.1 () ++ z.1.1.groups ()), z.2)) <$>
    ((handle decode sample q).run (mapTbl (fun _ => Prod.snd) tbl)).run st.2
  have hlen (s : Unit) : (mapTbl (fun _ => Prod.snd) tbl s).length = (tbl s).length :=
    List.length_map _
  have htbl (g : G) : mapTbl (fun _ => Prod.snd) (append tbl () (Pi.single (tbl ()).length 1, g)) =
      fun s => mapTbl (fun _ => Prod.snd) tbl s ++ [g] := by
    funext s
    cases s
    simp [mapTbl, append]
  rw [handle_apply, StateT.run_bind]
  simp [map_eq_bind_pure_comp, Prod.map, hlen, htbl]

/-- Forgetting representations commutes with a tracking run against `trackedHandle` beside a game
handler `game₁`: it gives the real run against `handleGiven` beside `game₂`, with equality observed
on the real values. The hypothesis `hgame` is the game hypothesis of `run_map`: forgetting
representations turns each step of `game₁` into the step of `game₂` on the real table. -/
theorem run_trackedHandle_map_snd [DecidableEq Label] [CommSemiring F] [AddCommMonoid G]
    [Module F G] [DecidableEq G] (M : Model F (discreteSig Unit) fun _ => G) (decode : C → G)
    (sample : Label → ProbComp C) {ι : Type} {Γ : OracleSpec ι}
    (game₁ : QueryImpl Γ (StateT (Tbl fun _ : Unit => Coeffs F × G)
      (StateT ((Unit → List Handle) × State Label C) ProbComp)))
    (game₂ : QueryImpl Γ (StateT (Tbl fun _ : Unit => G)
      (StateT ((Unit → List Handle) × State Label C) ProbComp)))
    (hgame : ∀ t tbl, Prod.map id (mapTbl fun _ => Prod.snd) <$> (game₁ t).run tbl =
      (game₂ t).run (mapTbl (fun _ => Prod.snd) tbl))
    {α : Type} (oa : OracleComp (spec F (discreteSig Unit) +
      (handleSpec (S := Unit) Label (fun _ => Unit) + Γ)) α)
    (tbl : Tbl fun _ : Unit => Coeffs F × G) :
    Prod.map id (mapTbl fun _ => Prod.snd) <$>
        run (tracking M) (fun _ => Prod.snd) (trackedHandle (F := F) decode sample + game₁) oa
          tbl =
      run M (fun _ => id) (handleGiven decode sample + game₂) oa
        (mapTbl (fun _ => Prod.snd) tbl) := by
  let φ : (tracking M).Hom M := Model.Hom.snd (free.discrete F Unit) M
  have hsnd : (fun s => ⇑(φ.toFun s)) = (fun _ => Prod.snd) :=
    funext₂ fun _ _ => Model.Hom.snd_apply _ _ _ _
  have h := run_map φ (fun _ => id) (trackedHandle (F := F) decode sample + game₁)
    (handleGiven decode sample + game₂) ?_ oa tbl
  · simpa only [hsnd, Function.comp_def, id_eq] using h
  · rintro (q | t) tbl'
    · simpa only [QueryImpl.add_apply_inl, hsnd] using map_run_trackedHandle decode sample q tbl'
    · simpa only [QueryImpl.add_apply_inr, hsnd] using hgame t tbl'

/-- Forgetting `given` turns a run against `handleGiven` beside a game handler `game₁`, with group
queries under any model and observation, into the run against `handle` beside `game₂` from the
hash state alone. The hypothesis `hgame` asks that forgetting `given` turns each step of `game₁`
into the step of `game₂`. -/
theorem run_handleGiven_map_snd [DecidableEq Label] [CommSemiring F] [AddCommMonoid G]
    [Module F G] {σ : Sig Unit} {U : Unit → Type} [∀ s, DecidableEq (U s)]
    (M : Model F σ fun _ => G) (obs : (s : Unit) → G → U s) (decode : C → G)
    (sample : Label → ProbComp C) {ι : Type} {Γ : OracleSpec ι}
    (game₁ : QueryImpl Γ (StateT (Tbl fun _ : Unit => G)
      (StateT ((Unit → List Handle) × State Label C) ProbComp)))
    (game₂ : QueryImpl Γ (StateT (Tbl fun _ : Unit => G) (StateT (State Label C) ProbComp)))
    (hgame : ∀ t tbl (st : (Unit → List Handle) × State Label C),
      Prod.map id Prod.snd <$> ((game₁ t).run tbl).run st = ((game₂ t).run tbl).run st.2)
    {α : Type} (oa : OracleComp (spec F σ +
      (handleSpec (S := Unit) Label (fun _ => Unit) + Γ)) α)
    (tbl : Tbl fun _ : Unit => G) (st : (Unit → List Handle) × State Label C) :
    Prod.map id Prod.snd <$> (run M obs (handleGiven decode sample + game₁) oa tbl).run st =
      (run M obs (handle decode sample + game₂) oa tbl).run st.2 := by
  have hstep : ∀ t (p : (Tbl fun _ : Unit => G) × (Unit → List Handle) × State Label C),
      Prod.map id (Prod.map id Prod.snd) <$>
          (QueryImpl.flattenStateT (impl M obs
            (StateT ((Unit → List Handle) × State Label C) ProbComp) +
              (handleGiven decode sample + game₁)) t).run p =
        (QueryImpl.flattenStateT (impl M obs (StateT (State Label C) ProbComp) +
          (handle decode sample + game₂)) t).run (Prod.map id Prod.snd p) := by
    rintro (q | q | t) ⟨tbl, st⟩
    · simp only [QueryImpl.flattenStateT_apply, QueryImpl.add_apply_inl, StateT.run_mk,
        Prod.map_apply, id_eq, OracleSpec.add_apply_inl, run_run_impl, Functor.map_map]
    · simp only [QueryImpl.flattenStateT_apply, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_mk, Prod.map_apply, id_eq, ← map_run_handleGiven decode sample q tbl st,
        Functor.map_map]
      rfl
    · simp only [QueryImpl.flattenStateT_apply, QueryImpl.add_apply_inr, StateT.run_mk,
        Prod.map_apply, id_eq, ← hgame t tbl st, Functor.map_map]
      rfl
  have h := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ _ hstep oa (tbl, st)
  have h' := congrArg (fun x => (fun z => ((z.1, z.2.1), z.2.2)) <$> x) h
  simp only [simulateQ_flattenStateT_run, bind_pure_comp, Functor.map_map, Prod.map, id_eq,
    Prod.mk.eta, id_map'] at h'
  exact h'

/-- Forgetting representations and `given` turns a tracking run against `trackedHandle` beside a
game handler `game₁`, observing the real values, into the real run against `handle` beside `game₃`
from the hash state alone. The hypotheses are those of `run_trackedHandle_map_snd` and
`run_handleGiven_map_snd` through an intermediate handler `game₂` on the real table with `given`:
forgetting representations turns each step of `game₁` into the step of `game₂` (`hgame₁`), and
forgetting `given` turns each step of `game₂` into the step of `game₃` (`hgame₂`). -/
theorem run_trackedHandle_map [DecidableEq Label] [CommSemiring F] [AddCommMonoid G]
    [Module F G] [DecidableEq G] (M : Model F (discreteSig Unit) fun _ => G) (decode : C → G)
    (sample : Label → ProbComp C) {ι : Type} {Γ : OracleSpec ι}
    (game₁ : QueryImpl Γ (StateT (Tbl fun _ : Unit => Coeffs F × G)
      (StateT ((Unit → List Handle) × State Label C) ProbComp)))
    (game₂ : QueryImpl Γ (StateT (Tbl fun _ : Unit => G)
      (StateT ((Unit → List Handle) × State Label C) ProbComp)))
    (game₃ : QueryImpl Γ (StateT (Tbl fun _ : Unit => G) (StateT (State Label C) ProbComp)))
    (hgame₁ : ∀ t tbl, Prod.map id (mapTbl fun _ => Prod.snd) <$> (game₁ t).run tbl =
      (game₂ t).run (mapTbl (fun _ => Prod.snd) tbl))
    (hgame₂ : ∀ t tbl (st : (Unit → List Handle) × State Label C),
      Prod.map id Prod.snd <$> ((game₂ t).run tbl).run st = ((game₃ t).run tbl).run st.2)
    {α : Type} (oa : OracleComp (spec F (discreteSig Unit) +
      (handleSpec (S := Unit) Label (fun _ => Unit) + Γ)) α)
    (tbl : Tbl fun _ : Unit => Coeffs F × G) (st : (Unit → List Handle) × State Label C) :
    Prod.map (Prod.map id (mapTbl fun _ => Prod.snd)) Prod.snd <$>
        (run (tracking M) (fun _ => Prod.snd) (trackedHandle (F := F) decode sample + game₁) oa
          tbl).run st =
      (run M (fun _ => id) (handle decode sample + game₃) oa (mapTbl (fun _ => Prod.snd) tbl)).run
        st.2 := by
  rw [← run_handleGiven_map_snd M (fun _ => id) decode sample game₂ game₃ hgame₂ oa _ st,
    ← run_trackedHandle_map_snd M decode sample game₁ game₂ hgame₁, StateT.run_map,
    Functor.map_map]
  rfl

/-! ## Symbolic -/

variable (F) in
/-- The symbolic instance of the hash-to-group oracle over the variables `Origin n Label`. Every
cache entry it writes is the label's own origin, which decodes to its variable. -/
@[expose] noncomputable def symbolicHandle [DecidableEq Label] [CommSemiring F] (n : ℕ) :
    QueryImpl (handleSpec (S := Unit) Label (fun _ => Unit))
      (StateT (Tbl (fun _ : Unit => MvPolynomial (Origin n Label) F))
        (StateT (State Label (Origin n Label)) ProbComp)) :=
  handle MvPolynomial.X fun l => pure (.inr l)

/-- A symbolic hash query pushes the variable of its label, whether the label is fresh or
repeated, when the cache holds no other origin at that label. -/
theorem symbolicHandle_run [DecidableEq Label] [CommSemiring F] (n : ℕ)
    (q : Message Label (fun _ : Unit => Handle))
    (tbl : Tbl (fun _ : Unit => MvPolynomial (Origin n Label) F))
    (st : State Label (Origin n Label)) (hst : ∀ o, st.1 q.data = some o → o = .inr q.data) :
    ((symbolicHandle F n q).run tbl).run st =
      pure ((⟨(), fun s => [(tbl s).length]⟩, fun s => tbl s ++ [MvPolynomial.X (.inr q.data)]),
        st.1.cacheQuery q.data (.inr q.data), st.2 ++ [.inr q.data]) := by
  rw [symbolicHandle, handle_apply, StateT.run_bind, oracle_apply]
  cases hc : st.1 q.data with
  | some o =>
    obtain rfl := hst o hc
    have hcache : st.1.cacheQuery q.data (.inr q.data) = st.1 := by
      ext l : 1
      rcases eq_or_ne l q.data with rfl | hl <;> simp [*]
    simp [hcache]
  | none => simp

/-- Each symbolic hash step keeps the property that every origin in the cache is the origin of its
own label. The empty cache of `initial` has this property, so `symbolicHandle_run` applies on
every state that symbolic hash steps reach from it. -/
theorem cache_of_mem_support_symbolicHandle [DecidableEq Label] [CommSemiring F] (n : ℕ)
    (q : Message Label (fun _ : Unit => Handle))
    (tbl : Tbl (fun _ : Unit => MvPolynomial (Origin n Label) F))
    (st : State Label (Origin n Label)) (hst : ∀ l o, st.1 l = some o → o = .inr l)
    (z : ((handleSpec (S := Unit) Label (fun _ => Unit)).Range q ×
      Tbl (fun _ : Unit => MvPolynomial (Origin n Label) F)) × State Label (Origin n Label))
    (hz : z ∈ support (((symbolicHandle F n q).run tbl).run st)) :
    ∀ l o, z.2.1 l = some o → o = .inr l := by
  rw [symbolicHandle_run n q tbl st (hst q.data), support_pure, Set.mem_singleton_iff] at hz
  subst hz
  intro l o h
  rcases eq_or_ne l q.data with rfl | hl
  · simp only [QueryCache.cacheQuery_self, Option.some.injEq] at h
    exact h.symm
  · exact hst l o (by simpa [hl] using h)

/-- Evaluating the variables at `x` and scaling `g` maps the symbolic run of any handle
computation, with equality observed on the evaluated values, to a real run. That real run is the
run against the hash-to-group oracle that decodes each origin `o` as `x o • g`. -/
theorem run_symbolicHandle_evalHom [DecidableEq Label] [CommSemiring F] [AddCommMonoid G]
    [Module F G] [DecidableEq G] (n : ℕ) (g : G) (x : Origin n Label → F) {α : Type}
    (oa : OracleComp (spec F (discreteSig Unit) + handleSpec (S := Unit) Label (fun _ => Unit)) α)
    (tbl : Tbl (fun _ : Unit => MvPolynomial (Origin n Label) F)) :
    Prod.map id (mapTbl fun _ => evalAt g x) <$>
        run (symbolic F (discreteSig Unit) (Origin n Label)) (fun _ => evalAt g x)
          (symbolicHandle F n) oa tbl =
      run (Model.discrete fun _ : Unit => G) (fun _ => id)
        (handle (fun o => x o • g) fun l => pure (.inr l)) oa
          (mapTbl (fun _ => evalAt g x) tbl) := by
  have hX : (evalAt g x ∘ MvPolynomial.X : Origin n Label → G) = fun o => x o • g := by
    funext o
    simp [evalAt_apply]
  have hφ : ∀ s, ⇑((evalHom.discrete (fun _ : Unit => g) x).toFun s) = ⇑(evalAt g x) :=
    fun s => funext fun P => evalHom.discrete_apply _ x s P
  have h := run_map (evalHom.discrete (fun _ : Unit => g) x) (fun _ => id) (symbolicHandle F n)
    (handle (fun o => x o • g) fun l => pure (.inr l)) (fun t tbl => by
      simp only [hφ]
      rw [← hX]
      exact map_run_handle (evalAt g x) MvPolynomial.X (fun l => pure (.inr l)) t tbl) oa tbl
  simpa only [hφ, Function.id_comp] using h

end GroupModel.HashToGroup
