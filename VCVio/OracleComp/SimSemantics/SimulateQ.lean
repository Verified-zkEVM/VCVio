/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import PolyFun.Control.Monad.Hom.Loops
public import VCVio.OracleComp.SimSemantics.QueryImpl.Basic
public import VCVio.Prelude.Core
public import ToMathlib.Control.OptionT

/-!
# Simulation Semantics for Oracles in a Computation

Given a handler `impl : QueryImpl spec r`, `simulateQ impl oa : r α` runs the computation
`oa : OracleComp spec α` in the monad `r` and answers each query `t` with the computation
`impl t`. It replaces every query `t` of `oa` with `impl t` and keeps `pure` and bind. With a
handler in `ProbComp` the result is a probabilistic computation. With a handler in `StateT σ m`,
`(simulateQ impl oa).run s` starts from the state `s` and returns the output together with the
final state. Security proofs state games, reductions and oracle replacements in this form.

`simulateQ impl` is the free-monad fold `PFunctor.FreeM.liftM impl`, as a semireducible
definition. Its `simp` normal forms stay `simulateQ`-headed, and `rw` with the `simulateQ_*`
lemmas, or with hypotheses about `simulateQ`, still matches after a `simp` step. The structural
equations `simulateQ_pure`, `simulateQ_bind`, `simulateQ_map`, `simulateQ_seq`,
`simulateQ_seqLeft`, `simulateQ_seqRight` and `simulateQ_query` are `@[simp]`.

`simulateQ_def` states the fold as `PFunctor.FreeM.liftMHom impl`, for transporting a
`PFunctor.FreeM.liftM` fact of CSLib or PolyFun. The fold laws used most often have
`simulateQ`-headed forms here and in sibling files: naturality along a monad morphism is
`simulateQ_natural`, relabelling along a lens is `simulateQ_mapLens`, composition of
handlers is `QueryImpl.simulateQ_compose`, and lifting the target monad is
`simulateQ_liftTarget`.

`evalWithAnswerFn f` answers every query with the fixed answer function `f`; answering every
query with `pure (f t)` in any lawful monad is `pure` of it (`simulateQ_pure_eq_evalWithAnswerFn`).

## Main definitions

* `simulateQ impl oa`: runs `oa` in the target monad of `impl`, answering each query with `impl`.
* `simulateQ' impl`: `simulateQ impl` bundled as a monad morphism `OracleComp spec →ᵐ r`.
* `evalWithAnswerFn f oa`: the output of `oa` when each query `t` is answered with `f t`.
* `OracleSpec.queryAll spec ts`: the computation that queries each index of `ts` in turn.

## Main statements

* `simulateQ_pure`, `simulateQ_bind`: simulation preserves `pure` and bind.
* `simulateQ_query`, `simulateQ_spec_query`: a single query is answered by the handler, and
  `simulateQ impl (liftM (spec.query t)) = impl t`.
* `simulateQ_id'`: simulating with the forwarding handler `QueryImpl.id' spec` changes nothing.
* `simulateQ_liftTarget`: simulating with `impl.liftTarget n` is the lift of simulating with
  `impl`.
* `simulateQ_natural`: a monad morphism applied after simulation is simulation with the morphism
  applied to each answer computation.
* `simulateQ_mapLens`: simulating a computation relabelled along a lens.
* `simulateQ_pure_eq_evalWithAnswerFn`: answering with `pure (f t)` is `pure` of
  `evalWithAnswerFn f`.
* `simulateQ_StateT_compose`: a reduction with state, run under a handler, equals a game handler
  run directly, when the two agree on each query.
-/

@[expose] public section

open OracleComp Prod

universe u v w

variable {α β γ : Type u}

section simulateQ

/-- Run `mx : OracleComp spec α` in the monad `r`, answering each query `t` with the computation
`impl t`. The result `simulateQ impl mx : r α` replaces every `query t` in `mx` with `impl t` and
keeps `pure` and bind. -/
def simulateQ {ι} {spec : OracleSpec ι} {r : Type u → Type _} [Monad r]
    (impl : QueryImpl spec r) {α : Type u} (mx : OracleComp spec α) : r α :=
  PFunctor.FreeM.liftM impl mx

variable {ι} {spec : OracleSpec ι} {r m n : Type u → Type*}
    [Monad r] (impl : QueryImpl spec r)

/-- Simulation of `pure x` is `pure x`: a computation without queries needs no answers. -/
@[simp, grind =, game_rule]
lemma simulateQ_pure (x : α) :
    simulateQ impl (pure x : OracleComp spec α) = pure x := rfl

/-- Simulation of `mx >>= my` simulates `mx` and then the continuation on its output. -/
@[simp, grind =, game_rule]
lemma simulateQ_bind [LawfulMonad r] (mx : OracleComp spec α) (my : α → OracleComp spec β) :
    simulateQ impl (mx >>= my) = simulateQ impl mx >>= fun x => simulateQ impl (my x) := by
  unfold simulateQ; exact PFunctor.FreeM.liftM_bind impl mx my

/-- `simulateQ impl` bundled as a monad morphism `OracleComp spec →ᵐ r`. -/
@[reducible]
def simulateQ' [LawfulMonad r] (impl : QueryImpl spec r) : OracleComp spec →ᵐ r where
  toFun {_α} mx := simulateQ impl mx
  toFun_pure' _ := simulateQ_pure _ _
  toFun_bind' _ _ := simulateQ_bind _ _ _

/-- Simulation preserves the monadic operations in cslib's unbundled interface. -/
theorem simulateQ_isMonadHom [LawfulMonad r] (impl : QueryImpl spec r) :
    Cslib.IsMonadHom (OracleComp spec) r (fun {_} mx ↦ simulateQ impl mx) :=
  (simulateQ' impl).isMonadHom

@[simp, grind =]
lemma simulateQ'_apply [LawfulMonad r] (impl : QueryImpl spec r) (mx : OracleComp spec α) :
    simulateQ' impl mx = simulateQ impl mx := rfl

/-- Simulation of a single query `q` answers its input with `impl` and applies its continuation
to the answer. -/
@[simp, grind =, game_rule]
lemma simulateQ_query [LawfulMonad r] (q : OracleQuery spec α) :
    simulateQ impl (liftM q) = q.cont <$> (impl q.input) := by
  simp [simulateQ, OracleComp.liftM_def, OracleQuery.cont,
    PFunctor.Obj.snd, PFunctor.Obj.fst]

/-- Simulation of the query `spec.query t` is the handler's answer `impl t`. This is the
specialized form of `simulateQ_query` for the canonical `spec.query t` constructor.

The general `simulateQ_query` rewrite leaves an `id <$>` artifact when applied
to `spec.query t` (because `(spec.query t).cont = id`). That artifact is
harmless when `spec.Range t` is concrete (it disappears under definitional
reduction), but in *parametric* sum-spec contexts (`(E₁ + E₂).Range (Sum.inl t)`
vs `E₁.Range t`, both abstract atoms) the type annotations diverge and
`id_map` no longer fires under `simp only`. This lemma sidesteps the artifact
entirely and is the canonical entry point for simplifying `simulateQ` over an
explicit `spec.query t`. -/
@[grind =]
lemma simulateQ_spec_query [LawfulMonad r] (t : spec.Domain) :
    simulateQ impl (liftM (spec.query t)) = impl t := by
  simp [simulateQ_query]

/-- A direct-style `HasQuery.query` in `OracleComp` is the canonical primitive query when
interpreted by `simulateQ`. -/
@[grind =]
lemma simulateQ_HasQuery_query [LawfulMonad r] (t : spec.Domain) :
    simulateQ impl
        (HasQuery.query (spec := spec) (m := OracleComp spec) t) =
      impl t := by
  rw [HasQuery.instOfMonadLift_query, simulateQ_spec_query]

/-- Simulation of a query lifted from a sub-specification `spec'` applies the handler to the
lifted query: `simulateQ impl (liftM q) = impl.mapQuery (liftM q)`. It is the companion of
`simulateQ_query` for a query that enters the computation through a chain of query-level lifts.

The `(liftM q : OracleComp spec α)` on the left elaborates through the canonical
`MonadLift (OracleQuery spec) (OracleComp spec)` composed (via `instMonadLiftTOfMonadLift`)
with the given `MonadLiftT (OracleQuery spec') (OracleQuery spec)`, for example a `SubSpec`
embedding chain such as `spec₂ ⊂ₒ spec₁ + spec₂ ⊂ₒ spec + (spec₁ + spec₂)`. This is the
term shape produced by lifting a query helper (`liftM (liftM (spec'.query t))`) into a
larger interface, as `OracleSpec.SubSpec`-based protocol verifiers do. `simulateQ_query`
itself cannot match it: its query's spec is forced to equal the simulated spec, while here
the query lives in `spec'`.

The right-hand side is deliberately `mapQuery` of the *single* term `liftM q` rather than
the unbundled `(liftM q).cont <$> impl (liftM q).input`: the type of `.cont` depends on
`.input`, so the unbundled form blocks all further `simp` rewriting of the lifted query
(the dependent-motive trap). With `mapQuery`, the lifted query can then be normalized in
place (everything in the `SubSpec` lift chain is definitional) and landed on the
implementation with `mapQuery_mk`.

Not `@[simp]`: for the common sum-spec layouts the specialized routing lemmas
(`QueryImpl.simulateQ_add_add_liftM_query_left` and friends in `SimSemantics/Append/Core.lean`)
resolve the routed query in one step; this general form would preempt them and strand the
goal at an un-normalized `mapQuery (liftM q)`. Use it manually for bespoke lift chains. -/
lemma simulateQ_liftM_query [LawfulMonad r] {ι' : Type*} {spec' : OracleSpec ι'}
    [MonadLiftT (OracleQuery spec') (OracleQuery spec)] (q : OracleQuery spec' α) :
    simulateQ impl (liftM q : OracleComp spec α) =
      impl.mapQuery (liftM q : OracleQuery spec α) :=
  simulateQ_query impl (liftM q)

/-- Evaluate an oracle computation by answering each query with a total answer function.

This is the `Id`-valued specialization of `simulateQ`: each query in `mx` is replaced by the
corresponding value returned by `f`. -/
def evalWithAnswerFn {ι} {spec : OracleSpec ι} (f : QueryImpl spec Id)
    {α : Type u} (mx : OracleComp spec α) : α :=
  simulateQ f mx

@[simp]
theorem evalWithAnswerFn_pure {ι} {spec : OracleSpec ι} (f : QueryImpl spec Id) (a : α) :
    evalWithAnswerFn f (pure a : OracleComp spec α) = a := rfl

@[simp]
theorem evalWithAnswerFn_bind {ι} {spec : OracleSpec ι} (f : QueryImpl spec Id)
    (mx : OracleComp spec α) (my : α → OracleComp spec β) :
    evalWithAnswerFn f (mx >>= my) = evalWithAnswerFn f (my (evalWithAnswerFn f mx)) := by
  change simulateQ f (mx >>= my) = simulateQ f (my (simulateQ f mx))
  rw [simulateQ_bind]; rfl

theorem evalWithAnswerFn_query {ι} {spec : OracleSpec ι} (f : QueryImpl spec Id)
    (t : spec.Domain) :
    evalWithAnswerFn f (query t : OracleComp spec _) = f t := by
  simp [evalWithAnswerFn]

/-- A primitive query lifted into the free computation receives the given table answer. -/
@[simp]
theorem evalWithAnswerFn_liftM_query {ι} {spec : OracleSpec ι}
    (f : QueryImpl spec Id) (t : spec.Domain) :
    evalWithAnswerFn f (liftM (spec.query t) : OracleComp spec (spec.Range t)) = f t := rfl

/-- Deterministic evaluation after simulation uses the same table for each query implementation. -/
theorem evalWithAnswerFn_simulateQ {ι' : Type u} {spec' : OracleSpec ι'}
    (f : QueryImpl spec' Id) (impl : QueryImpl spec (OracleComp spec'))
    (oa : OracleComp spec α) :
    evalWithAnswerFn f (simulateQ impl oa) =
      evalWithAnswerFn ⟨fun t => evalWithAnswerFn f (impl t)⟩ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, evalWithAnswerFn_bind,
        evalWithAnswerFn_liftM_query, ih]

lemma simulateQ_query_bind [LawfulMonad r] (q : OracleQuery spec α)
    (ou : α → OracleComp spec β) : simulateQ impl (liftM q >>= ou) =
      liftM (impl q.input) >>= fun u => simulateQ impl (ou (q.cont u)) := by aesop

@[simp, grind =]
lemma simulateQ_map [LawfulMonad r] (mx : OracleComp spec α) (f : α → β) :
    simulateQ impl (f <$> mx) = f <$> simulateQ impl mx := by
  simp [monad_norm]

@[simp]
theorem evalWithAnswerFn_map {ι} {spec : OracleSpec ι} (f : QueryImpl spec Id)
    (g : α → β) (mx : OracleComp spec α) :
    evalWithAnswerFn f (g <$> mx) = g (evalWithAnswerFn f mx) := by
  change simulateQ f (g <$> mx) = g (simulateQ f mx)
  rw [simulateQ_map]; rfl

/-- Two `simulateQ`'d binds whose bodies agree up to a pure post-map `f` agree up to mapping
`f` over the whole simulation. Companion to `simulateQ_bind` for establishing map-relations
between two simulations without unfolding the shared leading computation `oa`. -/
lemma simulateQ_bind_map_eq_of_body [LawfulMonad r]
    (oa : OracleComp spec α) (body₁ : α → OracleComp spec β)
    (body₂ : α → OracleComp spec γ) (f : γ → β)
    (hBody : ∀ a, simulateQ impl (body₁ a) = f <$> simulateQ impl (body₂ a)) :
    simulateQ impl (oa >>= body₁) = f <$> simulateQ impl (oa >>= body₂) := by
  rw [← simulateQ_map]
  simp only [map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure, bind_assoc,
    Function.comp]
  congr 1
  funext a
  exact (hBody a).trans (map_eq_bind_pure_comp _ _ _)

@[simp]
lemma simulateQ_seq [LawfulMonad r] (og : OracleComp spec (α → β)) (mx : OracleComp spec α) :
    simulateQ impl (og <*> mx) = simulateQ impl og <*> simulateQ impl mx := by
  simp [monad_norm]

@[simp]
lemma simulateQ_seqLeft [LawfulMonad r] (mx : OracleComp spec α) (my : OracleComp spec β) :
    simulateQ impl (mx <* my) = simulateQ impl mx <* simulateQ impl my := by
  simp [seqLeft_eq_bind]

@[simp]
lemma simulateQ_seqRight [LawfulMonad r] (mx : OracleComp spec α) (my : OracleComp spec β) :
    simulateQ impl (mx *> my) = simulateQ impl mx *> simulateQ impl my := by
  simp [seqRight_eq_bind]

@[simp]
lemma simulateQ_ite (p : Prop) [Decidable p] (mx mx' : OracleComp spec α) :
    simulateQ impl (ite p mx mx') = ite p (simulateQ impl mx) (simulateQ impl mx') := by
  split_ifs <;> rfl

@[simp]
lemma simulateQ_dite (p : Prop) [Decidable p]
    (mx : p → OracleComp spec α) (mx' : ¬p → OracleComp spec α) :
    simulateQ impl (dite p mx mx') =
      dite p (fun h => simulateQ impl (mx h)) (fun h => simulateQ impl (mx' h)) := by
  split <;> rfl

/-- Simulating with the lifted handler `impl.liftTarget n` is simulating with `impl` and lifting
the result into `n`. -/
@[simp]
lemma simulateQ_liftTarget {m : Type u → Type v} {n : Type u → Type w}
    [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
    [MonadLiftT m n] [LawfulMonadLiftT m n]
    (impl : QueryImpl spec m) (comp : OracleComp spec α) :
    simulateQ (impl.liftTarget n) comp = liftM (simulateQ impl comp) := by
  induction comp using OracleComp.inductionOn with
  | pure x => simp [liftM_pure]
  | query_bind t k ih => simp [ih, liftM_bind]

/-- Naturality of `simulateQ` along a monad morphism: applying `F` to the simulation by `impl` is
the simulation by the post-composed implementation `fun t => F (impl t)`. -/
lemma simulateQ_natural [Monad n] (F : r →ᵐ n) (mx : OracleComp spec α) :
    F (simulateQ impl mx) = simulateQ ⟨fun t => F (impl t)⟩ mx :=
  PFunctor.FreeM.liftM_natural (P := spec.toPFunctor) (m := r) impl F mx

/-- Answering every query with `pure` of the answer `f t`, in any lawful monad, is `pure` of the
run with the answers `f`: `pure` is a monad morphism out of `Id`, so it commutes with the fold. -/
theorem simulateQ_pure_eq_evalWithAnswerFn [Monad m] [LawfulMonad m] (f : QueryImpl spec Id)
    (mx : OracleComp spec α) :
    simulateQ ⟨fun t => (pure (f t) : m (spec.Range t))⟩ mx = pure (evalWithAnswerFn f mx) :=
  (simulateQ_natural f (MonadHom.pure m) mx).symm

/-- Simulating a computation relabelled along a lens `l` answers each query `t` with the answer
to `l.toFunA t`, translated back by `l.toFunB t`. -/
lemma simulateQ_mapLens [LawfulMonad r] {ι' : Type*} {spec' : OracleSpec ι'}
    (l : PFunctor.Lens spec.toPFunctor spec'.toPFunctor) (impl' : QueryImpl spec' r)
    (mx : OracleComp spec α) :
    simulateQ impl' (mx.mapLens l) =
      simulateQ ⟨fun t => l.toFunB t <$> impl' (l.toFunA t)⟩ mx :=
  PFunctor.FreeM.liftM_mapLens l impl' mx

end simulateQ

variable {ι} {spec : OracleSpec ι} {n : Type u → Type v}
  [Monad n] [LawfulMonad n] (impl : QueryImpl spec n)

/-- `simulateQ impl` is PolyFun's bundled free-monad fold `PFunctor.FreeM.liftMHom impl`. -/
lemma simulateQ_def (impl : QueryImpl spec n) (mx : OracleComp spec α) :
    simulateQ impl mx = PFunctor.FreeM.liftMHom impl mx := rfl

/-- Simulating through a handler of the specification's interface is PolyFun's interpretation
through that handler. -/
lemma simulateQ_ofHandler {m : Type u → Type v} [Monad m]
    (h : PFunctor.Handler m spec.toPFunctor) (mx : OracleComp spec α) :
    simulateQ (QueryImpl.ofHandler h) mx = PFunctor.FreeM.liftM h mx := rfl

/-- `QueryImpl.id'` is an identity for `simulateQ` with implementation in `OracleComp spec`. -/
@[simp, grind =]
lemma simulateQ_id' (mx : OracleComp spec α) :
    simulateQ (QueryImpl.id' spec) mx = mx := by
  induction mx using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t mx h => simp [h]

/-- Lifting queries to their original implementation has no effect on a computation. -/
lemma simulateQ_ofLift_eq_self {α} (mx : OracleComp spec α) :
    simulateQ (QueryImpl.ofLift spec (OracleComp spec)) mx = mx := by simp

section tests

variable {ι₁ ι₂ ι₃ ι₄}
  {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
  {spec₃ : OracleSpec ι₃} {spec₄ : OracleSpec ι₄}

example (mx : OracleComp spec₁ α)
    (impl₁ : QueryImpl spec₁ (OracleComp spec₂))
    (impl₂ : QueryImpl spec₂ (OptionT (OracleComp spec₂))) :
    OptionT (OracleComp spec₂) α :=
  simulateQ impl₂ <|
    simulateQ impl₁ mx

example (mx : OracleComp spec₁ α)
    (impl₁ : QueryImpl spec₁ (OracleComp spec₂))
    (impl₂ : QueryImpl spec₂ (OptionT (OracleComp spec₃)))
    (impl₃ : QueryImpl spec₃ (OptionT (OracleComp spec₄))) :
    OptionT (OptionT (OracleComp spec₄)) α :=
  simulateQ impl₃ <| simulateQ impl₂ <| simulateQ impl₁ mx

example (mx : OptionT (OracleComp spec₁) α)
    (impl₁ : QueryImpl spec₁ (OracleComp spec₂))
    (impl₂ : QueryImpl spec₂ (OracleComp spec₃)) :
    OptionT (OracleComp spec₃) α :=
  simulateQ impl₂ <| simulateQ impl₁ <| mx

end tests

/-! ## List / ForM distributivity -/

section List

/-- `simulateQ` distributes over `List.mapM`: simulating a mapped list is the same as
mapping the simulated function over the list. -/
@[simp]
lemma simulateQ_list_mapM (f : α → OracleComp spec β) (xs : List α) :
    simulateQ impl (xs.mapM f) = xs.mapM (fun a => simulateQ impl (f a)) := by
  exact (simulateQ_isMonadHom impl).map_listMapM f xs

/-- `simulateQ` distributes over `List.forM`. -/
lemma simulateQ_list_forM (f : α → OracleComp spec PUnit) (xs : List α) :
    simulateQ impl (xs.forM f) = xs.forM (fun a => simulateQ impl (f a)) := by
  exact (simulateQ_isMonadHom impl).map_listForM xs f

/-- `simulateQ` distributes over `forIn` on a list: a monad morphism commutes with `forIn`.

This is the `forIn` (early-exit / accumulating loop) sibling of `simulateQ_list_mapM` and
`simulateQ_list_forM`. It lets a `simulateQ` pushed in front of a verifier-style loop
`forIn (List.finRange t) init (fun j acc => …)` be moved inside the loop body, after which the
individual simulated query steps can be discharged. -/
@[simp]
lemma simulateQ_list_forIn {β : Type u} (xs : List α) (init : β)
    (f : α → β → OracleComp spec (ForInStep β)) :
    simulateQ impl (forIn xs init f) = forIn xs init (fun a b => simulateQ impl (f a b)) := by
  exact (simulateQ_isMonadHom impl).map_listForIn xs init f

/-- `simulateQ` distributes over `List.anyM`. -/
@[simp]
lemma simulateQ_list_anyM {ι : Type*} {spec : OracleSpec ι} {n : Type → Type*} [Monad n]
    [LawfulMonad n] (impl : QueryImpl spec n) {α : Type*} (f : α → OracleComp spec Bool)
    (xs : List α) :
    simulateQ impl (xs.anyM f) = xs.anyM fun a => simulateQ impl (f a) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.anyM_cons, simulateQ_bind]
    exact congrArg _ (funext fun b => by cases b <;> simp [ih])

end List

section queryAll

variable {ι : Type} (spec : OracleSpec.{0, 0} ι)

/-- The program querying each index of `ts` in turn, discarding the answers. -/
def OracleSpec.queryAll (ts : List ι) : OracleComp spec Unit :=
  ts.forM fun t ↦ do let _ ← spec.query t; pure ()

@[simp] lemma OracleSpec.queryAll_nil : spec.queryAll [] = pure () := rfl

@[simp] lemma OracleSpec.queryAll_cons (t : ι) (ts : List ι) :
    spec.queryAll (t :: ts) = (do let _ ← spec.query t; spec.queryAll ts) := by
  simp only [queryAll, bind_pure_comp, List.forM_eq_forM, List.forM_cons, bind_map_left]

lemma OracleSpec.queryAll_append (ts ts' : List ι) :
    spec.queryAll (ts ++ ts') = (do spec.queryAll ts; spec.queryAll ts') := by
  simp only [queryAll, bind_pure_comp, List.forM_eq_forM, List.forM_append]

/-- Simulating `spec.queryAll ts` runs the handler at each index of `ts` in turn. -/
lemma simulateQ_queryAll {m : Type → Type*} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec m) (ts : List ι) :
    simulateQ impl (spec.queryAll ts) = ts.forM (fun t ↦ do let _ ← impl t; pure ()) := by
  simp only [OracleSpec.queryAll, simulateQ_list_forM, simulateQ_bind, simulateQ_spec_query,
    simulateQ_pure]

end queryAll

/-! ## Composition of simulations via a per-query bridge -/

section Compose

universe u' v'

variable {ι₁ ι₂ : Type*} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}

/-- Two-stage simulation: if a "reduction" `red : QueryImpl spec₁ (StateT σ (OracleComp spec₂))`
followed by an inner `impl : QueryImpl spec₂ n` agrees per-query with a "combined" handler
`game : QueryImpl spec₁ (StateT σ n)`, then the agreement extends to every outer computation by
structural induction. It saves that induction in a reduction proof, for example a PRF-style
reduction. -/
theorem simulateQ_StateT_compose
    {σ : Type u'} {n : Type u' → Type v'} [Monad n] [LawfulMonad n]
    (red : QueryImpl spec₁ (StateT σ (OracleComp spec₂)))
    (impl : QueryImpl spec₂ n)
    (game : QueryImpl spec₁ (StateT σ n))
    (bridge : ∀ (q : spec₁.Domain) (s : σ),
      simulateQ impl ((red q).run s) = (game q).run s)
    {α : Type u'} (oa : OracleComp spec₁ α) (s : σ) :
    simulateQ impl ((simulateQ red oa).run s) = (simulateQ game oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp [StateT.run_pure]
  | query_bind t f ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bridge t s]
    exact bind_congr fun p => ih p.1 p.2

/-- Three-layer simulation collapse: if a "reduction" `red : QueryImpl spec₁ (StateT σ
(OracleComp spec₂))` followed by an inner cached `impl : QueryImpl spec₂ (StateT τ n)` agrees
per-query with a single "combined" handler `combined : QueryImpl spec₁ (StateT (σ × τ) n)` up to
the natural reassociation `α × σ × τ ≃ (α × σ) × τ`, then the agreement extends to every outer
computation. It saves that induction in a proof that collapses three layers, for example a
lazily sampled random oracle or a cached PRF. -/
theorem simulateQ_StateT_StateT_compose
    {σ τ : Type u'} {n : Type u' → Type v'} [Monad n] [LawfulMonad n]
    (red : QueryImpl spec₁ (StateT σ (OracleComp spec₂)))
    (impl : QueryImpl spec₂ (StateT τ n))
    (combined : QueryImpl spec₁ (StateT (σ × τ) n))
    (bridge : ∀ (q : spec₁.Domain) (s : σ) (c : τ),
      (simulateQ impl ((red q).run s)).run c =
        (fun r : spec₁.Range q × σ × τ => ((r.1, r.2.1), r.2.2)) <$> combined q (s, c))
    {α : Type u'} (oa : OracleComp spec₁ α) (s : σ) (c : τ) :
    (simulateQ impl ((simulateQ red oa).run s)).run c =
      (fun r : α × σ × τ => ((r.1, r.2.1), r.2.2)) <$> (simulateQ combined oa).run (s, c) := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure x => simp [StateT.run_pure]
  | query_bind t f ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    rw [bridge t s c, bind_map_left, map_bind]
    exact bind_congr fun r => ih r.1 r.2.1 r.2.2

end Compose
