/-
Copyright (c) 2026 Nicolas Consigny, Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny, Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.Collection
public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import VCVio.OracleComp.SimSemantics.Append

/-!
# Single-function, distinct-tweak, multi-target target-collision resistance (SM-DT-TCR)

The adversary first selects up to `numTargets` targets through an oracle evaluating the tweakable
hash at a public seed it does not know, then learns the seed and must collide with one of the images
it received. It may evaluate the other members of the collection throughout, through
`collectionOracle`.

Shortened to `SM-TCR` in the prose below; the declaration names keep the full label.

The seed is sampled by `SM_DT_TCR_Experiment` and passed only to `SM_DT_TCR_Adversary.forge`; it
never reaches `SM_DT_TCR_Adversary.choose`. The two phases are separate fields at different types,
`OracleComp (SM_DT_TCR_challengeSpec …)` against `ProbComp`, so "the oracle is removed once the seed
is revealed" is a typing fact and not a runtime convention: `forge` has no oracle to query.

`numTargets` bounds the accepted challenge queries and is the only query bound the game carries. See
`TweakableHash.collectionOracle` for why the tweak restrictions are enforced in the oracles rather
than in the winning condition.

## References

- Hülsing and Kudinov, *Recovering the Tight Security Proof of SPHINCS+*,
  [ePrint 2022/346](https://eprint.iacr.org/2022/346), Def. 2 and Def. 7.
- Barbosa, Dupressoir, Hülsing, Meijers and Strub, *A Tight Security Proof for SPHINCS+, Formally
  Verified*, [ePrint 2024/910](https://eprint.iacr.org/2024/910), Fig. 5 and Fig. 6.
- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055), §3.1 Def. 3.
-/

@[expose] public section

namespace TweakableHash

open OracleComp OracleSpec ENNReal

variable {ι PkSeed Tweak M Y : Type}

/-! ## The game -/

/-- The challenge oracle's signature: a query is a `(tweak, message)` pair, and the response is
`Option Y`, with `none` marking a rejected query. -/
abbrev SM_DT_TCR_challengeSpec (Tweak M Y : Type) : OracleSpec (Tweak × M) :=
  (Tweak × M) →ₒ Option Y

/-- An SM-TCR problem: the tweakable hash under attack, the collection its other members form, and
the bound on the number of targets the adversary may select. -/
structure SM_DT_TCR_Problem (ι PkSeed Tweak M Y : Type) where
  /-- The tweakable hash whose target-collision resistance is in question. -/
  th : TweakableHash PkSeed Tweak M Y
  /-- The rest of the collection, evaluable by the adversary at the game's seed. -/
  thColl : TweakableHashCollection ι PkSeed Tweak Y
  /-- The cap on accepted challenge-oracle queries. -/
  numTargets : ℕ

/-- The stand-alone SM-TCR problem, at the empty collection: the collection oracle's query type is
uninhabited, so the adversary has only the challenge oracle. -/
def SM_DT_TCR_Problem.standalone (th : TweakableHash PkSeed Tweak M Y) (numTargets : ℕ) :
    SM_DT_TCR_Problem Empty PkSeed Tweak M Y where
  th := th
  thColl := .empty PkSeed Tweak Y
  numTargets := numTargets

/-- The state threaded through both oracles of the SM-TCR game: the challenge history of accepted
`(tweak, message)` targets, and the list of tweaks spent on the collection oracle. -/
abbrev SM_DT_TCR_State (Tweak M : Type) : Type := List (Tweak × M) × List Tweak

/-- An SM-TCR adversary. `choose` selects targets through the challenge oracle, may evaluate the
rest of the collection, and has private uniform randomness without access to the public seed;
`forge` receives the seed and the private state, and has no oracle. -/
structure SM_DT_TCR_Adversary (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y) where
  /-- Private state carried from `choose` to `forge`. -/
  State : Type
  /-- Select targets through the challenge oracle, with private uniform randomness and collection
  access. The public seed is not an input. -/
  choose : OracleComp
    (unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y + collectionSpec prob.thColl)) State
  /-- Given the revealed public seed, name a target index and a colliding message. -/
  forge : State → PkSeed → ProbComp (ℕ × M)

/-- The challenge oracle at a public seed, answering with the hash of the queried `(tweak, message)`
pair and recording that pair in the challenge history. A query is rejected with `none` when the
target cap is reached, when its tweak already occurs in the challenge history, or when its tweak has
been spent on the collection oracle; a rejected query leaves the state untouched.

Accepted queries are appended, so the history is in issue order and its `j`-th entry is the `j`-th
target. -/
@[simps]
def SM_DT_TCR_challengeOracle [DecidableEq Tweak]
    (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y) (pk : PkSeed) :
    QueryImpl (SM_DT_TCR_challengeSpec Tweak M Y) (StateT (SM_DT_TCR_State Tweak M) ProbComp) where
  toFun tm := do
    let (qsChal, twsColl) ← get
    if prob.numTargets ≤ qsChal.length ∨ ¬ TweakFresh Prod.fst qsChal twsColl tm.1 then
      return none
    else
      set (qsChal ++ [tm], twsColl)
      return some (prob.th.eval pk tm.1 tm.2)

/-- Both oracles of the SM-TCR game over the shared state, at a public seed. -/
def SM_DT_TCR_oracles [DecidableEq Tweak] (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y)
    (pk : PkSeed) :
    QueryImpl (unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y + collectionSpec prob.thColl))
      (StateT (SM_DT_TCR_State Tweak M) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (SM_DT_TCR_State Tweak M) ProbComp) +
    (SM_DT_TCR_challengeOracle prob pk +
      collectionOracle (Q := Tweak × M) Prod.fst prob.thColl pk)

/-- The winning condition, on a challenge history and the adversary's output: the output names a
recorded target `j` and a message that differs from the `j`-th recorded message and has the same
hash under its tweak. An index outside the challenge history loses. -/
def SM_DT_TCR_IsCollision [DecidableEq M] [DecidableEq Y]
    (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y) (pk : PkSeed) (qsChal : List (Tweak × M))
    (out : ℕ × M) : Bool :=
  match qsChal[out.1]? with
  | none => false
  | some (t, mj) => decide (out.2 ≠ mj ∧ prob.th.eval pk t out.2 = prob.th.eval pk t mj)

/-- The SM-TCR experiment. The public seed is sampled, the first phase runs against both oracles
without it, the second phase runs with it and without them, and the adversary wins under
`SM_DT_TCR_IsCollision`, on the challenge history of the first phase. -/
noncomputable def SM_DT_TCR_Experiment [DecidableEq Tweak] [DecidableEq M] [DecidableEq Y]
    {prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y} (adv : SM_DT_TCR_Adversary prob) :
    ProbComp Bool := do
  let pk ← prob.th.seedGen
  let (st, qsChal, _) ← (simulateQ (SM_DT_TCR_oracles prob pk) adv.choose).run ([], [])
  let out ← adv.forge st pk
  return SM_DT_TCR_IsCollision prob pk qsChal out

/-- The SM-TCR advantage of an adversary. -/
noncomputable def SM_DT_TCR_Advantage [DecidableEq Tweak] [DecidableEq M] [DecidableEq Y]
    {prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y} (adv : SM_DT_TCR_Adversary prob) : ℝ≥0∞ :=
  𝒟[SM_DT_TCR_Experiment adv] {true}

/-! ## Programs over the hash oracle

A reduction that computes its key material through the challenge oracle makes adaptive queries:
each hash input is built from earlier answers. Such a computation is a program over the hash
oracle `(Tweak × M) →ₒ Y`. `SM_DT_TCR_registerImpl` runs it against the challenge oracle, and
`TweakableHash.recordEval` runs it against the hash itself, recording the queries.
`SM_DT_TCR_registerImpl_run_of_fresh` says the two runs agree when the recorded queries have
distinct tweaks, avoid the collection's tweaks and fit below the target cap. -/

section register

variable {α : Type}

/-- Answer a hash query with the tweakable hash at a seed, and append the query to the list of
queries made. -/
def recordEval (th : TweakableHash PkSeed Tweak M Y) (pk : PkSeed) :
    QueryImpl ((Tweak × M) →ₒ Y) (StateT (List (Tweak × M)) Id) where
  toFun q := do
    modify (· ++ [q])
    return th.eval pk q.1 q.2

/-- A query followed by a continuation, under `recordEval`: the continuation runs on the hash of
the query, with the query appended. -/
theorem recordEval_run_query_bind (th : TweakableHash PkSeed Tweak M Y) (pk : PkSeed)
    (q : Tweak × M) (oa : Y → OracleComp ((Tweak × M) →ₒ Y) α) (qs : List (Tweak × M)) :
    (simulateQ (recordEval th pk) (liftM (((Tweak × M) →ₒ Y).query q) >>= oa)).run qs =
      (simulateQ (recordEval th pk) (oa (th.eval pk q.1 q.2))).run (qs ++ [q]) := by
  simp [recordEval]

/-- A single query under `recordEval` returns its hash and appends the query. -/
theorem recordEval_run_query (th : TweakableHash PkSeed Tweak M Y) (pk : PkSeed)
    (q : Tweak × M) (qs : List (Tweak × M)) :
    (simulateQ (recordEval th pk) (liftM (((Tweak × M) →ₒ Y).query q))).run qs =
      pure (th.eval pk q.1 q.2, qs ++ [q]) := by
  simp [recordEval]

/-- Querying the hash at each entry of a list, under `recordEval`: the hashes in order, with the
list appended. -/
theorem recordEval_run_mapM_query (th : TweakableHash PkSeed Tweak M Y) (pk : PkSeed)
    (qs l : List (Tweak × M)) :
    (simulateQ (recordEval th pk) (qs.mapM fun q => liftM (((Tweak × M) →ₒ Y).query q))).run l =
      pure (qs.map fun q => th.eval pk q.1 q.2, l ++ qs) := by
  induction qs generalizing l with
  | nil => simp
  | cons q qs ih =>
    rw [List.mapM_cons, recordEval_run_query_bind, simulateQ_bind, StateT.run_bind, ih]
    simp

/-- The queries recorded by a run under `recordEval` extend the initial list. -/
theorem prefix_of_recordEval_run {th : TweakableHash PkSeed Tweak M Y} {pk : PkSeed}
    {prog : OracleComp ((Tweak × M) →ₒ Y) α} {qs qs' : List (Tweak × M)} {a : α}
    (hrun : (simulateQ (recordEval th pk) prog).run qs = pure (a, qs')) : qs <+: qs' := by
  induction prog using OracleComp.inductionOn generalizing qs with
  | pure x =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (show (x, qs) = (a, qs') from hrun)
    exact List.prefix_rfl
  | query_bind q oa ih =>
    rw [recordEval_run_query_bind] at hrun
    exact (List.prefix_append qs [q]).trans (ih _ hrun)

/-- Send every query of a program over the hash oracle to the challenge oracle. The result is
`none` from the first refused query on. -/
def SM_DT_TCR_registerImpl (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y) :
    QueryImpl ((Tweak × M) →ₒ Y) (OptionT (OracleComp
      (unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y + collectionSpec prob.thColl)))) where
  toFun q := OptionT.mk (liftM ((unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y +
    collectionSpec prob.thColl)).query (.inr (.inl q))))

/-- A query followed by a continuation, under `SM_DT_TCR_registerImpl`: one challenge query, and
the continuation on its answer unless it was refused. -/
theorem SM_DT_TCR_registerImpl_run_query_bind (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y)
    (q : Tweak × M)
    (oa : Y → OracleComp ((Tweak × M) →ₒ Y) α) :
    (simulateQ (SM_DT_TCR_registerImpl prob)
        (liftM (((Tweak × M) →ₒ Y).query q) >>= oa)).run =
      liftM ((unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y +
        collectionSpec prob.thColl)).query (.inr (.inl q))) >>= fun answer =>
          match answer with
          | none => pure none
          | some y => (simulateQ (SM_DT_TCR_registerImpl prob) (oa y)).run := by
  simp only [simulateQ_bind, simulateQ_query, OptionT.run_bind, SM_DT_TCR_registerImpl,
    Option.elimM, OptionT.run_mk, OracleQuery.cont_query, id_map, OracleQuery.input_query]
  refine bind_congr fun answer => ?_
  cases answer <;> rfl

end register

/-! ## Basic properties and conventions -/

variable [DecidableEq Tweak] {prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y} {pk : PkSeed}
  {t : Tweak} {m : M} {qsChal : List (Tweak × M)} {twsColl : List Tweak}

/-- A query with a tweak fresh to both histories, below the target cap, is answered with the hash
and appended to the end of the challenge history. -/
theorem SM_DT_TCR_challengeOracle_run_of_fresh (hlen : qsChal.length < prob.numTargets)
    (hfresh : TweakFresh Prod.fst qsChal twsColl t) :
    (SM_DT_TCR_challengeOracle prob pk (t, m)).run (qsChal, twsColl) =
      pure (some (prob.th.eval pk t m), (qsChal ++ [(t, m)], twsColl)) := by
  simp [SM_DT_TCR_challengeOracle_apply, Nat.not_le.mpr hlen, hfresh]

/-- A query reusing a tweak already in the challenge history is rejected, and the state is
unchanged. -/
theorem SM_DT_TCR_challengeOracle_run_of_reused (m' : M) (hmem : (t, m') ∈ qsChal) :
    (SM_DT_TCR_challengeOracle prob pk (t, m)).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  have hres : TweakReserved Prod.fst qsChal t := ⟨(t, m'), hmem, rfl⟩
  simp [SM_DT_TCR_challengeOracle_apply, TweakFresh, hres]

/-- A query at the target cap is rejected, and the state is unchanged. -/
theorem SM_DT_TCR_challengeOracle_run_of_full (hlen : prob.numTargets ≤ qsChal.length) :
    (SM_DT_TCR_challengeOracle prob pk (t, m)).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  simp [SM_DT_TCR_challengeOracle_apply, hlen]

/-- A query at a tweak already spent on the collection oracle is rejected, and the state is
unchanged. This is the half of the two tweak sets' disjointness that the challenge oracle enforces;
`collectionOracle_run_of_challenge_clash` is the other. -/
theorem SM_DT_TCR_challengeOracle_run_of_collection_clash (hmem : t ∈ twsColl) :
    (SM_DT_TCR_challengeOracle prob pk (t, m)).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  simp [SM_DT_TCR_challengeOracle_apply, TweakFresh, hmem]

/-! ## Registering a list of targets -/

/-- A challenge query, run through the game's oracles, is the challenge oracle. -/
theorem SM_DT_TCR_oracles_run_challenge (q : Tweak × M) (s : SM_DT_TCR_State Tweak M) :
    (simulateQ (SM_DT_TCR_oracles prob pk)
      (liftM ((unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y + collectionSpec prob.thColl)).query
        (.inr (.inl q))))).run s =
      (SM_DT_TCR_challengeOracle prob pk q).run s := by
  rw [SM_DT_TCR_oracles, QueryImpl.simulateQ_add_query_right, QueryImpl.add_apply_inl]

/-- A sampling program lifted to the game's oracle interface runs as itself and leaves the game
state unchanged. -/
theorem SM_DT_TCR_oracles_run_liftComp {α : Type} (oa : ProbComp α)
    (s : SM_DT_TCR_State Tweak M) :
    (simulateQ (SM_DT_TCR_oracles prob pk) (liftComp oa _)).run s = (fun a => (a, s)) <$> oa := by
  rw [SM_DT_TCR_oracles, QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget,
    simulateQ_ofLift_eq_self]
  simp

/-- Ask the challenge oracle for each target of a list in order, and return the answers. If a
query is refused the result is `none`. -/
def SM_DT_TCR_registerTargets (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y) :
    List (Tweak × M) → OracleComp
      (unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y + collectionSpec prob.thColl))
      (Option (List Y))
  | [] => pure (some [])
  | q :: qs => do
      let answer ← liftM ((unifSpec + (SM_DT_TCR_challengeSpec Tweak M Y +
        collectionSpec prob.thColl)).query (.inr (.inl q)))
      match answer with
      | none => pure none
      | some y => do
          let rest ← SM_DT_TCR_registerTargets prob qs
          pure (rest.map (y :: ·))

/-! ## Registering a program over the hash oracle -/

section registerRun

variable {α : Type}

/-- A program over the hash oracle, run against the challenge oracle from the state
`(qsChal, twsColl)`. Suppose that against the hash itself, from the recorded list `qsChal`, it
returns `a` and appends the queries `new`. If the tweaks of `new` are distinct and fresh for both
histories and `new` fits below the target cap, then every query is accepted: the run returns `a`
and appends `new` to the challenge history. -/
theorem SM_DT_TCR_registerImpl_run_of_fresh {prog : OracleComp ((Tweak × M) →ₒ Y) α} {a : α}
    {new : List (Tweak × M)}
    (hrun : (simulateQ (recordEval prob.th pk) prog).run qsChal = pure (a, qsChal ++ new))
    (hnodup : (new.map Prod.fst).Nodup)
    (hfresh : ∀ q ∈ new, TweakFresh Prod.fst qsChal twsColl q.1)
    (hcap : qsChal.length + new.length ≤ prob.numTargets) :
    (simulateQ (SM_DT_TCR_oracles prob pk)
        (simulateQ (SM_DT_TCR_registerImpl prob) prog).run).run (qsChal, twsColl) =
      pure (some a, (qsChal ++ new, twsColl)) := by
  induction prog using OracleComp.inductionOn generalizing qsChal new with
  | pure x =>
    obtain ⟨rfl, hq⟩ := Prod.mk.inj (show (x, qsChal) = (a, qsChal ++ new) from hrun)
    simp [← hq]
  | query_bind q oa ih =>
    obtain ⟨t, m⟩ := q
    rw [recordEval_run_query_bind] at hrun
    obtain ⟨rest, hrest⟩ := prefix_of_recordEval_run hrun
    obtain rfl : new = (t, m) :: rest := by
      rw [List.append_assoc] at hrest
      exact (List.append_cancel_left hrest).symm
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hlen : qsChal.length < prob.numTargets := by
      simp only [List.length_cons] at hcap
      omega
    have hfresh' : ∀ q' ∈ rest, TweakFresh Prod.fst (qsChal ++ [(t, m)]) twsColl q'.1 := by
      intro q' hq'
      obtain ⟨hres, hcoll⟩ := hfresh q' (List.mem_cons_of_mem _ hq')
      refine ⟨?_, hcoll⟩
      rw [not_tweakReserved_iff] at hres ⊢
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hres e he
      · rw [List.mem_singleton.mp he]
        intro heq
        have hmem : q'.1 ∈ rest.map Prod.fst := List.mem_map_of_mem hq'
        exact hnodup.1 ((show t = q'.1 from heq) ▸ hmem)
    have hcap' : (qsChal ++ [(t, m)]).length + rest.length ≤ prob.numTargets := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hcap ⊢
      omega
    rw [SM_DT_TCR_registerImpl_run_query_bind, simulateQ_bind, StateT.run_bind,
      SM_DT_TCR_oracles_run_challenge,
      SM_DT_TCR_challengeOracle_run_of_fresh hlen (hfresh (t, m) (List.mem_cons_self ..)),
      pure_bind]
    simpa using ih _ (by simpa using hrun) hnodup.2 hfresh' hcap'

omit [DecidableEq Tweak] in
/-- Registering a list of targets is the registration of the program that queries the hash at
each of them in order. -/
theorem SM_DT_TCR_registerTargets_eq_registerImpl (prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y)
    (qs : List (Tweak × M)) :
    SM_DT_TCR_registerTargets prob qs =
      (simulateQ (SM_DT_TCR_registerImpl prob)
        (qs.mapM fun q => liftM (((Tweak × M) →ₒ Y).query q))).run := by
  induction qs with
  | nil => simp [SM_DT_TCR_registerTargets]
  | cons q qs ih =>
    rw [List.mapM_cons, SM_DT_TCR_registerImpl_run_query_bind, SM_DT_TCR_registerTargets]
    refine bind_congr fun answer => ?_
    cases answer with
    | none => rfl
    | some y =>
      simp only [ih, simulateQ_bind, simulateQ_pure, OptionT.run_bind, OptionT.run_pure,
        Option.elimM]
      refine bind_congr fun rest => ?_
      cases rest <;> rfl

/-- Registering a list of targets with distinct fresh tweaks that fits below the target cap:
every query is accepted and answered with its hash, and the targets are appended to the challenge
history in order. -/
theorem SM_DT_TCR_registerTargets_run_of_fresh (qs : List (Tweak × M))
    (hnodup : (qs.map Prod.fst).Nodup)
    (hfresh : ∀ q ∈ qs, TweakFresh Prod.fst qsChal twsColl q.1)
    (hcap : qsChal.length + qs.length ≤ prob.numTargets) :
    (simulateQ (SM_DT_TCR_oracles prob pk) (SM_DT_TCR_registerTargets prob qs)).run
        (qsChal, twsColl) =
      pure (some (qs.map fun q => prob.th.eval pk q.1 q.2), (qsChal ++ qs, twsColl)) := by
  rw [SM_DT_TCR_registerTargets_eq_registerImpl]
  exact SM_DT_TCR_registerImpl_run_of_fresh (recordEval_run_mapM_query _ _ _ _) hnodup hfresh hcap

end registerRun

end TweakableHash
