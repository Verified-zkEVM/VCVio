/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.ROMProb
public import Foxglove.Adequacy
public import Foxglove.Rules
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-! # Example: multi-extractability of the hash commitment, stated for Foxglove

Chiesa and Yogev, *Building Cryptographic Proofs from Hash Functions*
(<https://snargsbook.org>), Lemma "`CM` is multi-extractable"
(`lemma:cm-multi-extractability`, § "Extraction for multiple commitments").

The commitment scheme `CM[λ, ℓ, s]` commits to `m ∈ {0,1}^ℓ` with salt `ρ ∈ {0,1}^s` as
`f(m ‖ ρ)`, where `f : {0,1}^* → {0,1}^λ` is a random oracle.  In the experiment:

* the adversary outputs `N` commitments `cm₁, …, cm_N` one after another, threading a private
  state `σ₀ = ε, σ₁, …, σ_N`;
* after the `i`-th one a deterministic **stateful** extractor gets `cm_i` and the trace `τ_i` of
  the queries the adversary made since `cm_{i-1}`, and returns a candidate opening, or aborts;
* finally the adversary, from `σ_N`, outputs openings `(m_i, ρ_i)` for every `i`.

The adversary wins if some opening is valid while the extractor's answer for that commitment
differs from it.  The lemma provides an extractor such that for every `t`-query adversary with
`t ≥ 2N` the winning probability is at most `½ · t² / 2^λ + N · t / 2^λ`.

Here the random oracle is `hashSpec k : List Bool →ₒ BitVec k` from `ROM.lean` (`k` is the
book's output size `λ`, a reserved word in Lean), lazily sampled from the empty cache.  The game
is an `OracleComp (hashSpec k) Bool` returning whether the adversary won.

## The statement

For `N` commitments and an adversary making at most `t` hash queries on every path of its
program, with `t ≥ 2N`, the game against `cmMultiExtractor` is won with probability at most
`½ · t² / 2^λ + N · t / 2^λ`.

* `cm_multiExtractable` states it in the logic, as a `wp` triple about the game run through
  Foxglove's handler, `lowerState ∅ (simulateQ (hashImpl k) game)`.
* `cm_multiExtractGame_prEvent` states it in VCVio's semantics, as a bound on `Pr{…}[…]` for
  the game run through `(hashSpec k).randomOracle` from the empty cache.
* The query bound is `IsTotalQueryBound A.run t`.  It is syntactic: it counts the queries on
  every path of the program, including paths the oracle's answers rule out.
* The adversary starts from the fixed state `A.init` and has hash access alone.
  `cm_multiExtractGame_prEvent_of_coins` covers an adversary that first draws private coins,
  when the query bound holds for every value of the coins in their support.
* The book also bounds the extractor's running time, by `O(N · t · (ℓ + s + λ))`.  That bound
  is not stated here: the query budget does not restrict the length of the queries, and
  `decode` indexes a list repeatedly.

## The proof

The triple `cm_multiExtractGame_wp` is proved in the logic from `WP_HASH_LAW`
(`ROMRules.lean`), which gives the game the law `lawSt`.  That reduces it to a bound on the
law, `cm_multiExtractGame_law`, proved below on the `PMF` from the random-oracle bounds of
`ROMProb.lean`.  Adequacy reads the triple on the game's own run on coin flips
(`cm_multiExtractGame_run`), and the bridge of `Bridge.lean` reads it in VCVio's semantics
(`cm_multiExtractGame_prEvent`).  `FramedQuery.lean` shows what the logic's rules add to such a
proof. -/

public section

namespace Foxglove

namespace Examples.MultiExtractability

open OracleSpec OracleComp Interp Iris BI
open scoped ENNReal

/-! ### The commitment scheme `CM[λ, ℓ, s]` -/

section Scheme

variable (k ℓ s : ℕ)

/-- An opening: a message in `{0,1}^ℓ` and a salt in `{0,1}^s`. -/
abbrev Opening := Vector Bool ℓ × Vector Bool s

/-- The random-oracle query hashed by a commitment: `m ‖ ρ`. -/
@[expose] def encode (o : Opening ℓ s) : List Bool := o.1.toList ++ o.2.toList

/-- Read a query of length `ℓ + s` back as a message and a salt (the inverse of `encode` on
queries of that length). -/
@[expose] def decode (q : List Bool) : Opening ℓ s :=
  (Vector.ofFn fun i ↦ q.getD i false, Vector.ofFn fun j ↦ q.getD (ℓ + j) false)

/-- `CM.Commit^f(m; ρ) = f(m ‖ ρ)`. -/
@[expose] def commit (o : Opening ℓ s) : OracleComp (hashSpec k) (BitVec k) :=
  (hashSpec k).query (encode ℓ s o)

/-- `CM.Check^f(cm, m, ρ) = [f(m ‖ ρ) = cm]`. -/
@[expose] def check (cm : BitVec k) (o : Opening ℓ s) : OracleComp (hashSpec k) Bool := do
  let cm' ← commit k ℓ s o
  pure (decide (cm' = cm))

end Scheme

/-! ### Adversaries, extractors and the experiment -/

section Experiment

variable {k ℓ s N : ℕ}

/-- A query-answer trace of the random oracle. -/
abbrev Trace (k : ℕ) := QueryLog (hashSpec k)

/-- A multi-commitment adversary against `CM[λ, ℓ, s]` with `N` commitments and private state
`σ`.  The commitment phase is called once per commitment, from `init` (the book's empty `σ₀`).
It is also told which commitment it is producing.  This is no stronger than the book's
adversary, which can keep that counter in `σ`. -/
structure Adversary (k ℓ s N : ℕ) (σ : Type) where
  /-- `σ₀`. -/
  init : σ
  /-- `(cm_i, σ_i) ← A^f(σ_{i-1})`. -/
  commit : Fin N → σ → OracleComp (hashSpec k) (BitVec k × σ)
  /-- `((m_i, ρ_i))_{i ∈ [N]} ← A^f(σ_N)`. -/
  «open» : σ → OracleComp (hashSpec k) (Fin N → Opening ℓ s)

/-- A deterministic stateful extractor `CM.MultiExtract`.  `extract st cm_i τ_i` returns a
candidate opening of `cm_i` (`none` is an abort) together with the next state. -/
structure MultiExtractor (k ℓ s : ℕ) (σE : Type) where
  init : σE
  extract : σE → BitVec k → Trace k → Option (Opening ℓ s) × σE

variable {σ σE : Type}

/-- The adversary alone, run through every phase with no extractor.  Its query bound is the
book's "`t`-query algorithm": every query the adversary makes, in any phase, counts towards
`t`.  The verifier's `Check` queries do not. -/
@[expose] def Adversary.run (A : Adversary k ℓ s N σ) :
    OracleComp (hashSpec k) (Fin N → Opening ℓ s) := do
  let σN ← (List.finRange N).foldlM (fun st i ↦ Prod.snd <$> A.commit i st) A.init
  A.open σN

/-- One commitment of the commitment phase: run the adversary while logging its trace `τ_i`,
then hand `cm_i` and `τ_i` to the extractor.  The accumulator holds the adversary's state, the
extractor's state, and, for every commitment so far, its index, value and extracted opening. -/
@[expose] def commitStep (A : Adversary k ℓ s N σ) (E : MultiExtractor k ℓ s σE)
    (acc : σ × σE × List (Fin N × BitVec k × Option (Opening ℓ s))) (i : Fin N) :
    OracleComp (hashSpec k) (σ × σE × List (Fin N × BitVec k × Option (Opening ℓ s))) := do
  let ((cm, st), τ) ← (A.commit i acc.1).withQueryLog
  let (ext, est) := E.extract acc.2.1 cm τ
  pure (st, est, acc.2.2 ++ [(i, cm, ext)])

/-- **The multi-extraction experiment** (`lemma:cm-multi-extractability`): returns `true` when
some `i` has `CM.Check^f(cm_i, m_i, ρ_i) = 1` and `(m'_i, ρ'_i) ≠ (m_i, ρ_i)`. -/
@[expose] def multiExtractGame (A : Adversary k ℓ s N σ) (E : MultiExtractor k ℓ s σE) :
    OracleComp (hashSpec k) Bool := do
  let (σN, _, records) ← (List.finRange N).foldlM (commitStep A E) (A.init, E.init, [])
  let openings ← A.open σN
  records.foldlM (fun bad (i, cm, ext) ↦ do
    let ok ← check k ℓ s cm (openings i)
    pure (bad || (ok && ext != some (openings i)))) false

/-! ### The statement in Foxglove -/

/-- `Pr[B = true] ≤ ε`, in Foxglove's assertion language: `B` has some law `μ` with
`μ true ≤ ε`. -/
@[expose] noncomputable def PrTrueLe (B : RV Bool) (ε : ℝ≥0∞) : FProp :=
  iprop(∃ μ : PMF Bool, ⌜μ (true : Bool) ≤ ε⌝ ∗ B ~ μ)

/-- `E` has multi-extraction error at most `ε` against every `t`-query adversary that outputs
`N` commitments.  The game is run from the empty random-oracle cache, and the bound is on the
won bit, the first component of the result (the second is the final cache). -/
@[expose] def MultiExtractionBound (E : MultiExtractor k ℓ s σE) (N t : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ (σ : Type) (A : Adversary k ℓ s N σ), IsTotalQueryBound A.run t →
    ⊢ wp (lowerState ∅ (simulateQ (hashImpl k) (multiExtractGame A E)))
        ⦃X, PrTrueLe (Prod.fst ∘ X) ε⦄

end Experiment

/-! ### The extractor from the proof, and the lemma -/

section Lemma

variable (k ℓ s : ℕ)

/-- Search a trace for a query `m' ‖ ρ'` of the right length answered with `cm`, as the
single-commitment extractor `CM.Extract` does. -/
@[expose] def searchTrace (cm : BitVec k) (τ : Trace k) : Option (Opening ℓ s) :=
  τ.findSome? fun entry ↦
    let a : BitVec k := entry.2
    if entry.1.length = ℓ + s ∧ a = cm then some (decode ℓ s entry.1) else none

/-- `CM.MultiExtract`: keep the concatenation `τ₁ ‖ ⋯ ‖ τ_i` of every trace seen so far, and
search it for a preimage of `cm_i`. -/
@[expose] def cmMultiExtractor : MultiExtractor k ℓ s (Trace k) where
  init := []
  extract τ cm τi :=
    let τ' := τ ++ τi
    (searchTrace k ℓ s cm τ', τ')

end Lemma

/-! ### Proof of the probability bound

The argument follows the book.  Write `G₁` for the game up to the openings (`preCheck`), and
`x_i = encode (m_i, ρ_i)` for the query the check of the `i`-th opening makes.  When the
adversary wins at `i`, its opening passes the check but differs from the extraction.

* If `x_i` is in the cache `G₁` leaves, then either that cache has a collision
  (`lawSt_collision_le`), or `x_i` entered the cache after `cm_i` was output, with answer
  `cm_i` (`lawSt_fresh_hit_le`, once per commitment).  Otherwise the extractor's trace already
  held `x_i`, answered `cm_i`, so it extracted `x_i`'s opening or found a collision.  The two
  bounds are VCVio's, proved for `cachingOracle` and read on `lawSt` by
  `prEvent_cachingOracle_run_eq_lawSt`.
* If `x_i` is not in that cache, the check draws its answer fresh, and it is `cm_i` with
  probability at most `2⁻ᵏ` (`lawSt_fresh_eq_le`), once per commitment.

The query bound of `A.run` carries over to `G₁`, which makes the same queries
(`isTotalQueryBound_preCheck`).  The bounds add up to `(t(t-1)/2 + N·t + N) · 2⁻ᵏ`, which is
within the lemma's bound when `t ≥ 2N`. -/

section Proof


variable {k ℓ s : ℕ}

/-! #### Openings and the extractor -/

open Classical in
lemma encode_length (o : Opening ℓ s) : (encode ℓ s o).length = ℓ + s := by
  simp [encode]

open Classical in
lemma decode_encode (o : Opening ℓ s) : decode ℓ s (encode ℓ s o) = o := by
  obtain ⟨m, r⟩ := o
  refine Prod.ext ?_ ?_
  · ext i hi
    simp only [decode, encode, Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi]
  · ext i hi
    simp [decode, encode, List.getD_eq_getElem?_getD]

open Classical in
lemma searchTrace_eq_some {cm : BitVec k} {τ : Trace k} {o : Opening ℓ s}
    (h : searchTrace k ℓ s cm τ = some o) :
    ∃ e ∈ τ, e.1.length = ℓ + s ∧ (e.2 : BitVec k) = cm ∧ decode ℓ s e.1 = o := by
  obtain ⟨e, he, hf⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hf
  split_ifs at hf with hc
  exact ⟨e, he, hc.1, hc.2, Option.some_injective _ hf⟩

open Classical in
lemma searchTrace_ne_none {cm : BitVec k} {τ : Trace k} {e : (_ : List Bool) × BitVec k}
    (he : e ∈ τ) (hl : e.1.length = ℓ + s) (hc : (e.2 : BitVec k) = cm) :
    searchTrace k ℓ s cm τ ≠ none := by
  rw [Ne, searchTrace, List.findSome?_eq_none_iff]
  intro h
  exact absurd (h e he) (by simp [hl, hc])

/-! #### Queries, logs and checks -/

open Classical in
lemma lawSt_query (q : List Bool) (c : Cache k) :
    lawSt ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k)) c = hashQueryLaw c q := by
  change lawSt (OracleComp.queryBind (spec := hashSpec k) q pure) c = _
  rw [lawSt_queryBind]
  exact PMF.bind_pure _

open Classical in
/-- After one query of `q`, the cache maps `q` to the answer, and gained no other key. -/
lemma mem_support_hashQueryLaw' {c : Cache k} {q : List Bool} {v : BitVec k × Cache k}
    (hv : v ∈ (hashQueryLaw c q).support) :
    v.2 q = some v.1 ∧ ∀ x, v.2 x ≠ none → c x ≠ none ∨ x = q := by
  rcases mem_support_hashQueryLaw hv with ⟨hq, h⟩ | ⟨hq, h⟩
  · rw [h]
    exact ⟨hq, fun x hx ↦ Or.inl hx⟩
  · rw [h]
    refine ⟨QueryCache.cacheQuery_self c q v.1, fun x hx ↦ ?_⟩
    by_cases hxq : x = q
    · exact Or.inr hxq
    · rw [QueryCache.cacheQuery_of_ne c v.1 hxq] at hx
      exact Or.inl hx

open Classical in
/-- A check passes exactly when the cache after it maps the opening's query to the
commitment. -/
lemma check_spec {cm : BitVec k} {o : Opening ℓ s} {C : Cache k} {v : Bool × Cache k}
    (hv : v ∈ (lawSt (check k ℓ s cm o) C).support) :
    (v.1 = true ↔ v.2 (encode ℓ s o) = some cm) ∧ Extends C v.2 := by
  unfold check commit at hv
  rw [lawSt_bind, PMF.mem_support_bind_iff] at hv
  obtain ⟨w, hw, hv⟩ := hv
  rw [lawSt_query] at hw
  change v ∈ (PMF.pure (decide (w.1 = cm), w.2)).support at hv
  rw [PMF.mem_support_pure_iff] at hv
  subst hv
  refine ⟨?_, extends_of_mem_support_hashQueryLaw hw⟩
  rw [(mem_support_hashQueryLaw' hw).1]
  simp

open Classical in
lemma fst_map_withQueryLog {α : Type} (oa : OracleComp (hashSpec k) α) :
    Prod.fst <$> oa.withQueryLog = oa :=
  (QueryImpl.fst_map_run_withLogging _ oa).trans (simulateQ_ofLift_eq_self oa)

open Classical in
/-- What a logged run leaves: every logged query is in the final cache with its logged answer,
and every key the run added to the cache is logged. -/
lemma withQueryLog_spec {α : Type} (oa : OracleComp (hashSpec k) α) (c : Cache k)
    {v : (α × Trace k) × Cache k} (hv : v ∈ (lawSt oa.withQueryLog c).support) :
    (∀ e ∈ v.1.2, v.2 e.1 = some e.2) ∧
      ∀ x, v.2 x ≠ none → c x ≠ none ∨ ∃ e ∈ v.1.2, e.1 = x := by
  induction oa generalizing c v with
  | pure a =>
    change v ∈ (PMF.pure ((a, []), c)).support at hv
    rw [PMF.mem_support_pure_iff] at hv
    subst hv
    exact ⟨fun e he ↦ absurd he (List.not_mem_nil), fun x hx ↦ Or.inl hx⟩
  | queryBind q g ih =>
    rw [queryBind_hashSpec, withQueryLog_bind, withQueryLog_query, bind_assoc] at hv
    simp only [pure_bind] at hv
    rw [lawSt_bind, PMF.mem_support_bind_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    rw [lawSt_query] at hw
    rw [lawSt_map, PMF.mem_support_map_iff] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    obtain ⟨ih1, ih2⟩ := ih w.1 w.2 hz
    obtain ⟨hq, hnew⟩ := mem_support_hashQueryLaw' hw
    have hext := extends_of_mem_support_lawSt hz
    refine ⟨fun e he ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [Prod.map, id, List.singleton_append, List.mem_cons] at he
      rcases he with rfl | he
      · exact hext _ _ hq
      · exact ih1 e he
    · rcases ih2 x hx with h | ⟨e, he, rfl⟩
      · rcases hnew x h with h' | rfl
        · exact Or.inl h'
        · exact Or.inr ⟨⟨_, w.1⟩, by simp [Prod.map], rfl⟩
      · exact Or.inr ⟨e, by simp [Prod.map, he], rfl⟩

open Classical in
/-- A query bound on `oa >>= f` bounds each continuation `oa` can reach. -/
lemma isTotalQueryBound_of_mem_support_lawSt {α β : Type} {oa : OracleComp (hashSpec k) α}
    {f : α → OracleComp (hashSpec k) β} {n : ℕ} (h : IsTotalQueryBound (oa >>= f) n)
    {c : Cache k} {v : α × Cache k} (hv : v ∈ (lawSt oa c).support) :
    IsTotalQueryBound (f v.1) n := by
  induction oa generalizing c n with
  | pure a =>
    change v ∈ (PMF.pure (a, c)).support at hv
    rw [PMF.mem_support_pure_iff] at hv
    subst hv
    exact h
  | queryBind q g ih =>
    rw [lawSt_queryBind, PMF.mem_support_bind_iff] at hv
    obtain ⟨w, -, hv⟩ := hv
    obtain ⟨-, hg⟩ := (isTotalQueryBound_query_bind_iff (t := q)
      (mx := fun u ↦ g u >>= f)).1 h
    exact (ih w.1 (hg w.1) hv).mono (Nat.sub_le n 1)

/-! #### The shape of the game -/

variable {N : ℕ} {σ : Type}

open Classical in
/-- The state the commitment phase threads: the adversary's state, the extractor's trace
`τ₁ ‖ ⋯ ‖ τ_i`, and the records `(i, cm_i, extraction)`. -/
abbrev Acc (k ℓ s N : ℕ) (σ : Type) :=
  σ × Trace k × List (Fin N × BitVec k × Option (Opening ℓ s))

open Classical in
/-- The game up to the checks: the commitment phase over the indices `l`, then the openings. -/
@[expose] def preCheck (A : Adversary k ℓ s N σ) (acc : Acc k ℓ s N σ) (l : List (Fin N)) :
    OracleComp (hashSpec k) (Acc k ℓ s N σ × (Fin N → Opening ℓ s)) := do
  let r ← l.foldlM (commitStep A (cmMultiExtractor k ℓ s)) acc
  let o ← A.open r.1
  pure (r, o)

open Classical in
/-- The check phase: check every record against its opening, from the won bit `b`. -/
@[expose] def checks (o : Fin N → Opening ℓ s)
    (recs : List (Fin N × BitVec k × Option (Opening ℓ s)))
    (b : Bool) : OracleComp (hashSpec k) Bool :=
  recs.foldlM (fun bad (i, cm, ext) ↦ do
    let ok ← check k ℓ s cm (o i)
    pure (bad || (ok && ext != some (o i)))) b

open Classical in
lemma multiExtractGame_eq (A : Adversary k ℓ s N σ) :
    multiExtractGame A (cmMultiExtractor k ℓ s)
      = preCheck A (A.init, [], []) (List.finRange N) >>= fun w ↦ checks w.2 w.1.2.2 false := by
  simp only [multiExtractGame, preCheck, checks, bind_assoc, pure_bind]
  rfl

open Classical in
lemma preCheck_cons (A : Adversary k ℓ s N σ) (acc : Acc k ℓ s N σ) (a : Fin N)
    (l : List (Fin N)) :
    preCheck A acc (a :: l)
      = commitStep A (cmMultiExtractor k ℓ s) acc a >>= fun acc' ↦ preCheck A acc' l := by
  simp only [preCheck, List.foldlM_cons, bind_assoc]

open Classical in
lemma fst_map_commitStep (A : Adversary k ℓ s N σ) (acc : Acc k ℓ s N σ) (i : Fin N) :
    Prod.fst <$> commitStep A (cmMultiExtractor k ℓ s) acc i = Prod.snd <$> A.commit i acc.1 := by
  rw [← fst_map_withQueryLog (A.commit i acc.1), Functor.map_map]
  unfold commitStep
  rw [map_bind]
  conv_rhs => rw [map_eq_bind_pure_comp]
  congr 1

open Classical in
lemma fst_map_foldlM_commitStep (A : Adversary k ℓ s N σ) (l : List (Fin N))
    (acc : Acc k ℓ s N σ) :
    Prod.fst <$> l.foldlM (commitStep A (cmMultiExtractor k ℓ s)) acc
      = l.foldlM (fun st i ↦ Prod.snd <$> A.commit i st) acc.1 := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldlM_cons, map_bind, ih]
    rw [← fst_map_commitStep, bind_map_left]

open Classical in
/-- The game up to the checks makes exactly the queries `A.run` makes. -/
lemma snd_map_preCheck (A : Adversary k ℓ s N σ) :
    (fun w ↦ w.2) <$> preCheck A (A.init, [], []) (List.finRange N) = A.run := by
  simp only [preCheck, Adversary.run, map_bind, map_pure]
  rw [← fst_map_foldlM_commitStep A _ (A.init, [], []), bind_map_left]
  simp

open Classical in
lemma isTotalQueryBound_preCheck (A : Adversary k ℓ s N σ) {t : ℕ}
    (hA : IsTotalQueryBound A.run t) :
    IsTotalQueryBound (preCheck A (A.init, [], []) (List.finRange N)) t := by
  rw [← snd_map_preCheck A] at hA
  exact (isTotalQueryBound_map_iff _ _ _).mp hA

/-! #### Invariants of the commitment phase -/

open Classical in
/-- During the commitment phase the extractor's trace and the cache agree: every logged query
is cached with its logged answer, and every cached query is logged. -/
@[expose] def Inv (acc : Acc k ℓ s N σ) (c : Cache k) : Prop :=
  (∀ e ∈ acc.2.1, c e.1 = some e.2) ∧ ∀ x, c x ≠ none → ∃ e ∈ acc.2.1, e.1 = x

open Classical in
lemma inv_init (st : σ) : Inv (k := k) (ℓ := ℓ) (s := s) (N := N) (st, [], []) ∅ :=
  ⟨fun _ he ↦ absurd he List.not_mem_nil, fun _ hx ↦ absurd rfl hx⟩

open Classical in
/-- One commitment keeps the invariant, and appends the record `(i, cm, extraction)`, with
the extraction searched in the new trace. -/
lemma commitStep_spec (A : Adversary k ℓ s N σ) {acc : Acc k ℓ s N σ} {i : Fin N}
    {c : Cache k} (hinv : Inv acc c) {v : Acc k ℓ s N σ × Cache k}
    (hv : v ∈ (lawSt (commitStep A (cmMultiExtractor k ℓ s) acc i) c).support) :
    Inv v.1 v.2 ∧ ∃ cm, v.1.2.2 = acc.2.2 ++ [(i, cm, searchTrace k ℓ s cm v.1.2.1)] := by
  unfold commitStep at hv
  rw [lawSt_bind, PMF.mem_support_bind_iff] at hv
  obtain ⟨w, hw, hv⟩ := hv
  obtain ⟨⟨⟨cm, st⟩, τ⟩, c'⟩ := w
  change v ∈ (PMF.pure ((st, acc.2.1 ++ τ,
    acc.2.2 ++ [(i, cm, searchTrace k ℓ s cm (acc.2.1 ++ τ))]), c')).support at hv
  rw [PMF.mem_support_pure_iff] at hv
  subst hv
  obtain ⟨hlog, hnew⟩ := withQueryLog_spec _ c hw
  have hext := extends_of_mem_support_lawSt hw
  refine ⟨⟨fun e he ↦ ?_, fun x hx ↦ ?_⟩, cm, rfl⟩
  · rcases List.mem_append.1 he with he | he
    · exact hext _ _ (hinv.1 e he)
    · exact hlog e he
  · rcases hnew x hx with h | ⟨e, he, rfl⟩
    · obtain ⟨e, he, rfl⟩ := hinv.2 x h
      exact ⟨e, List.mem_append_left _ he, rfl⟩
    · exact ⟨e, List.mem_append_right _ he, rfl⟩

open Classical in
lemma foldlM_spec (A : Adversary k ℓ s N σ) (l : List (Fin N)) {acc : Acc k ℓ s N σ}
    {c : Cache k} (hinv : Inv acc c) {v : Acc k ℓ s N σ × Cache k}
    (hv : v ∈ (lawSt (l.foldlM (commitStep A (cmMultiExtractor k ℓ s)) acc) c).support) :
    Inv v.1 v.2 ∧ ∃ R, v.1.2.2 = acc.2.2 ++ R ∧ R.map Prod.fst = l := by
  induction l generalizing acc c with
  | nil =>
    change v ∈ (PMF.pure (acc, c)).support at hv
    rw [PMF.mem_support_pure_iff] at hv
    subst hv
    exact ⟨hinv, [], by simp, rfl⟩
  | cons a l ih =>
    rw [List.foldlM_cons, lawSt_bind, PMF.mem_support_bind_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    obtain ⟨hinv', cm, hrec⟩ := commitStep_spec A hinv hw
    obtain ⟨hinv'', R, hR, hRl⟩ := ih hinv' hv
    refine ⟨hinv'', (a, cm, searchTrace k ℓ s cm w.1.2.1) :: R, ?_, by simp [hRl]⟩
    rw [hR, hrec, List.append_assoc, List.singleton_append]

open Classical in
/-- After the game up to the checks, the records are those already there followed by one for
each index of `l`, in order. -/
lemma preCheck_spec (A : Adversary k ℓ s N σ) (l : List (Fin N)) {acc : Acc k ℓ s N σ}
    {c : Cache k} (hinv : Inv acc c)
    {v : (Acc k ℓ s N σ × (Fin N → Opening ℓ s)) × Cache k}
    (hv : v ∈ (lawSt (preCheck A acc l) c).support) :
    ∃ R, v.1.1.2.2 = acc.2.2 ++ R ∧ R.map Prod.fst = l := by
  unfold preCheck at hv
  rw [lawSt_bind, PMF.mem_support_bind_iff] at hv
  obtain ⟨w, hw, hv⟩ := hv
  rw [lawSt_bind, PMF.mem_support_bind_iff] at hv
  obtain ⟨z, -, hv⟩ := hv
  change v ∈ (PMF.pure ((w.1, z.1), z.2)).support at hv
  rw [PMF.mem_support_pure_iff] at hv
  subst hv
  exact (foldlM_spec A l hinv hw).2

/-! #### The check phase -/

open Classical in
/-- Record `ρ`'s opening already passes its check in cache `C`, and differs from the
extraction. -/
@[expose] def Bad (o : Fin N → Opening ℓ s) (C : Cache k)
    (ρ : Fin N × BitVec k × Option (Opening ℓ s)) : Prop :=
  C (encode ℓ s (o ρ.1)) = some ρ.2.1 ∧ ρ.2.2 ≠ some (o ρ.1)

open Classical in
/-- The check phase reports a win only for a record whose opening passes its check in the
final cache and differs from the extraction. -/
lemma checks_spec (o : Fin N → Opening ℓ s)
    (recs : List (Fin N × BitVec k × Option (Opening ℓ s))) :
    ∀ (b : Bool) (C : Cache k) (v : Bool × Cache k),
      v ∈ (lawSt (checks o recs b) C).support → v.1 = true →
        b = true ∨ ∃ ρ ∈ recs, Bad o v.2 ρ := by
  induction recs with
  | nil =>
    intro b C v hv hb
    change v ∈ (PMF.pure (b, C)).support at hv
    rw [PMF.mem_support_pure_iff] at hv
    subst hv
    exact Or.inl hb
  | cons ρ recs ih =>
    intro b C v hv hb
    obtain ⟨i, cm, ext⟩ := ρ
    unfold checks at hv
    rw [List.foldlM_cons, lawSt_bind, PMF.mem_support_bind_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    rw [lawSt_bind, PMF.mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    change w ∈ (PMF.pure ((b || (z.1 && ext != some (o i))), z.2)).support at hw
    rw [PMF.mem_support_pure_iff] at hw
    subst hw
    have hok := (check_spec hz).1
    have hext := extends_of_mem_support_lawSt hv
    rcases ih _ _ v hv hb with h | ⟨ρ', hρ', h⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨(i, cm, ext), List.mem_cons_self .., hext _ _ (hok.1 h1), h2⟩
    · exact Or.inr ⟨ρ', List.mem_cons_of_mem _ hρ', h⟩

open Classical in
/-- **The check phase.**  If no record is bad in the cache before the checks, a record can
only be won by its check drawing the commitment as a fresh answer: probability at most `2⁻ᵏ`
per record. -/
lemma checks_le (o : Fin N → Opening ℓ s) (recs : List (Fin N × BitVec k × Option (Opening ℓ s)))
    (C : Cache k) (hC : ∀ ρ ∈ recs, ¬Bad o C ρ) :
    (lawSt (checks o recs false) C).toOuterMeasure {v | v.1 = true}
      ≤ recs.length * (2 ^ k)⁻¹ := by
  let F := recs.toFinset.filter fun ρ ↦ C (encode ℓ s (o ρ.1)) = none
  calc (lawSt (checks o recs false) C).toOuterMeasure {v | v.1 = true}
      ≤ (lawSt (checks o recs false) C).toOuterMeasure
          (⋃ ρ ∈ F, {v | v.2 (encode ℓ s (o ρ.1)) = some ρ.2.1}) := by
        refine PMF.toOuterMeasure_mono _ ?_
        rintro v ⟨hv1, hv⟩
        rcases checks_spec o recs false C v hv hv1 with h | ⟨ρ, hρ, h1, h2⟩
        · cases h
        · refine Set.mem_iUnion₂.2 ⟨ρ, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hρ, ?_⟩, h1⟩
          cases hx : C (encode ℓ s (o ρ.1)) with
          | none => rfl
          | some a =>
            have hac : a = ρ.2.1 :=
              Option.some_injective _ ((extends_of_mem_support_lawSt hv _ _ hx).symm.trans h1)
            exact absurd ⟨hx.trans (congrArg some hac), h2⟩ (hC ρ hρ)
    _ ≤ ∑ ρ ∈ F, (lawSt (checks o recs false) C).toOuterMeasure
          {v | v.2 (encode ℓ s (o ρ.1)) = some ρ.2.1} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _ρ ∈ F, (2 ^ k : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun ρ hρ ↦ lawSt_fresh_eq_le _ _ _ _ (Finset.mem_filter.1 hρ).2
    _ = F.card * (2 ^ k)⁻¹ := by simp
    _ ≤ recs.length * (2 ^ k)⁻¹ := by
        gcongr
        exact (Finset.card_filter_le _ _).trans (List.toFinset_card_le recs)

/-! #### The commitment phase -/

open Classical in
/-- **One commitment.**  The record of commitment `i` turns bad without a collision only if a
query after `cm_i` was output creates a fresh entry answered `cm_i`: probability at most
`t · 2⁻ᵏ` for a game making at most `t` queries. -/
lemma preCheck_hit_le (A : Adversary k ℓ s N σ) (t : ℕ) (i : Fin N) :
    ∀ (l : List (Fin N)) (acc : Acc k ℓ s N σ) (c : Cache k), l.Nodup →
      IsTotalQueryBound (preCheck A acc l) t → Inv acc c → (∀ ρ ∈ acc.2.2, ρ.1 ≠ i) →
      (lawSt (preCheck A acc l) c).toOuterMeasure
          {v | ∃ ρ ∈ v.1.1.2.2, ρ.1 = i ∧ Bad v.1.2 v.2 ρ ∧ ¬CacheHasCollision v.2}
        ≤ t * (2 ^ k)⁻¹ := by
  intro l
  induction l with
  | nil =>
    intro acc c _ _ hinv hacc
    refine le_of_eq_of_le ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2
      (Set.disjoint_left.2 ?_)) bot_le
    rintro v hv ⟨ρ, hρ, hρi, -⟩
    obtain ⟨R, hR, hRl⟩ := preCheck_spec A [] hinv hv
    rw [List.map_eq_nil_iff] at hRl
    subst hRl
    rw [hR, List.append_nil] at hρ
    exact hacc ρ hρ hρi
  | cons a l ih =>
    intro acc c hnd hbound hinv hacc
    rw [preCheck_cons] at hbound ⊢
    rw [lawSt_bind]
    refine toOuterMeasure_bind_le_of_forall _ _ _ _ fun w hw ↦ ?_
    obtain ⟨hinv', cm, hrec⟩ := commitStep_spec A hinv hw
    have hbound' := isTotalQueryBound_of_mem_support_lawSt hbound hw
    obtain ⟨hai, hnd'⟩ := List.nodup_cons.1 hnd
    by_cases hia : a = i
    · subst hia
      -- a collision in the cache before the rest of the game is still there at the end
      by_cases hcw : CacheHasCollision w.2
      · refine le_of_eq_of_le ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2
          (Set.disjoint_left.2 ?_)) bot_le
        rintro v hv ⟨ρ, -, -, -, hcoll⟩
        exact hcoll (cacheHasCollision_of_extends (extends_of_mem_support_lawSt hv) hcw)
      refine le_trans (PMF.toOuterMeasure_mono _ ?_) (lawSt_fresh_hit_le _ t hbound' w.2 hcw cm)
      rintro v ⟨⟨ρ, hρ, hρi, ⟨hx, hne⟩, hcoll⟩, hv⟩
      obtain ⟨R, hR, hRl⟩ := preCheck_spec A l hinv' hv
      -- the record with index `a` is the one this step appended
      have hρeq : ρ = (a, cm, searchTrace k ℓ s cm w.1.2.1) := by
        rw [hR, hrec] at hρ
        rcases List.mem_append.1 hρ with hρ | hρ
        · rcases List.mem_append.1 hρ with hρ | hρ
          · exact absurd hρi (hacc ρ hρ)
          · exact List.mem_singleton.1 hρ
        · refine absurd ?_ hai
          rw [← hRl, ← hρi]
          exact List.mem_map_of_mem hρ
      subst hρeq
      have hext := extends_of_mem_support_lawSt hv
      cases hwx : w.2 (encode ℓ s (v.1.2 a)) with
      | none => exact ⟨_, hwx, hx⟩
      | some a' =>
        -- the opening's query was already logged, answered `cm`: the extractor found some
        -- preimage of `cm`, and it is not the opening's, so the cache has a collision
        exfalso
        have ha' : a' = cm := Option.some_injective _ ((hext _ _ hwx).symm.trans hx)
        obtain ⟨e, he, hex⟩ := hinv'.2 _ (by rw [hwx]; simp)
        have he2 : (e.2 : BitVec k) = cm := by
          have h := hinv'.1 e he
          rw [hex, hwx] at h
          exact (Option.some_injective _ h).symm.trans ha'
        obtain ⟨o', ho'⟩ := Option.ne_none_iff_exists'.1
          (searchTrace_ne_none (ℓ := ℓ) (s := s) he (by rw [hex]; exact encode_length _) he2)
        obtain ⟨e', he', -, he'2, hdec⟩ := searchTrace_eq_some ho'
        have hne' : e'.1 ≠ encode ℓ s (v.1.2 a) := by
          intro h
          rw [h, decode_encode] at hdec
          exact hne (ho'.trans (congrArg some hdec.symm))
        exact hcoll ⟨e'.1, _, cm, cm, hne', by rw [hext _ _ (hinv'.1 e' he'), he'2], hx, HEq.rfl⟩
    · refine ih w.1 w.2 hnd' hbound' hinv' fun ρ hρ ↦ ?_
      rw [hrec] at hρ
      rcases List.mem_append.1 hρ with hρ | hρ
      · exact hacc ρ hρ
      · rw [List.mem_singleton.1 hρ]
        exact hia

/-- The arithmetic of the bound: `t(t-1) + 2N ≤ t²` when `2N ≤ t`. -/
lemma mul_pred_add_le {N t : ℕ} (h : 2 * N ≤ t) : t * (t - 1) + N * 2 ≤ t ^ 2 := by
  have ht : t * (t - 1) + t = t ^ 2 := by
    cases t with
    | zero => rfl
    | succ t => rw [Nat.add_sub_cancel]; ring
  omega

end Proof

section Lemma

variable (k ℓ s : ℕ)

/-- **The probability obligation.**  For a `t`-query adversary `A` with `t ≥ 2N`, the game
against `cmMultiExtractor`, run from the empty cache, is won with probability at most
`½ · t² / 2^λ + N · t / 2^λ`.  This is a statement about the law `lawSt` of the game
(`ROMRules.lean`), with no Foxglove assertion left in it. -/
theorem cm_multiExtractGame_law {N : ℕ} {σ : Type} (A : Adversary k ℓ s N σ) (t : ℕ)
    (hA : IsTotalQueryBound A.run t) (h : 2 * N ≤ t) :
    PMF.map Prod.fst (lawSt (multiExtractGame A (cmMultiExtractor k ℓ s)) ∅) true
      ≤ 1 / 2 * ((t : ℝ≥0∞) ^ 2 / 2 ^ k) + N * t / 2 ^ k := by
  set G := preCheck A (A.init, [], []) (List.finRange N)
  have hG : IsTotalQueryBound G t := isTotalQueryBound_preCheck A hA
  set T := {w : (Acc k ℓ s N σ × (Fin N → Opening ℓ s)) × Cache k |
    ∃ ρ ∈ w.1.1.2.2, Bad w.1.2 w.2 ρ}
  -- the checks: a bad record before them, or a fresh answer hitting a commitment
  have h1 : PMF.map Prod.fst (lawSt (multiExtractGame A (cmMultiExtractor k ℓ s)) ∅) true
      ≤ (lawSt G ∅).toOuterMeasure T + N * (2 ^ k)⁻¹ := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, multiExtractGame_eq,
      lawSt_bind]
    refine toOuterMeasure_bind_le _ _ _ T _ fun w hw hwT ↦ ?_
    obtain ⟨R, hR, hRl⟩ := preCheck_spec A _ (inv_init A.init) hw
    have hlen : w.1.1.2.2.length = N := by
      rw [hR, List.nil_append, ← List.length_map, hRl, List.length_finRange]
    have := checks_le w.1.2 w.1.1.2.2 w.2 fun ρ hρ hbad ↦ hwT ⟨ρ, hρ, hbad⟩
    rw [hlen] at this
    exact this
  -- the bad records: a collision, or a fresh hit on one of the `N` commitments
  have h2 : (lawSt G ∅).toOuterMeasure T
      ≤ ((t * (t - 1) : ℕ) : ℝ≥0∞) / (2 * 2 ^ k) + N * (t * (2 ^ k)⁻¹) := by
    calc (lawSt G ∅).toOuterMeasure T
        ≤ (lawSt G ∅).toOuterMeasure ({w | CacheHasCollision w.2} ∪ ⋃ i : Fin N,
            {w | ∃ ρ ∈ w.1.1.2.2, ρ.1 = i ∧ Bad w.1.2 w.2 ρ ∧ ¬CacheHasCollision w.2}) := by
          refine MeasureTheory.measure_mono fun w ⟨ρ, hρ, hbad⟩ ↦ ?_
          by_cases hc : CacheHasCollision w.2
          · exact Or.inl hc
          · exact Or.inr (Set.mem_iUnion.2 ⟨ρ.1, ρ, hρ, rfl, hbad, hc⟩)
      _ ≤ (lawSt G ∅).toOuterMeasure {w | CacheHasCollision w.2} + ∑ i : Fin N,
            (lawSt G ∅).toOuterMeasure
              {w | ∃ ρ ∈ w.1.1.2.2, ρ.1 = i ∧ Bad w.1.2 w.2 ρ ∧ ¬CacheHasCollision w.2} :=
          (MeasureTheory.measure_union_le _ _).trans
            (add_le_add le_rfl (MeasureTheory.measure_iUnion_fintype_le _ _))
      _ ≤ ((t * (t - 1) : ℕ) : ℝ≥0∞) / (2 * 2 ^ k)
            + ∑ _i : Fin N, ((t : ℝ≥0∞) * (2 ^ k : ℝ≥0∞)⁻¹) := by
          gcongr with i
          · exact lawSt_collision_le G t hG
          · exact preCheck_hit_le A t i _ _ _ (List.nodup_finRange N) hG (inv_init A.init)
              (fun ρ hρ ↦ absurd hρ List.not_mem_nil)
      _ = ((t * (t - 1) : ℕ) : ℝ≥0∞) / (2 * 2 ^ k) + N * (t * (2 ^ k)⁻¹) := by simp
  -- the arithmetic
  refine (h1.trans (add_le_add h2 le_rfl)).trans ?_
  have hb : ((t * (t - 1) : ℕ) : ℝ≥0∞) / 2 + N ≤ (t : ℝ≥0∞) ^ 2 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), add_mul,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    exact_mod_cast mul_pred_add_le h
  calc ((t * (t - 1) : ℕ) : ℝ≥0∞) / (2 * 2 ^ k) + N * (t * (2 ^ k)⁻¹) + N * (2 ^ k)⁻¹
      = (((t * (t - 1) : ℕ) : ℝ≥0∞) / 2 + N) * (2 ^ k)⁻¹ + N * t * (2 ^ k)⁻¹ := by
        rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
          div_eq_mul_inv]
        ring
    _ ≤ (t : ℝ≥0∞) ^ 2 / 2 * (2 ^ k)⁻¹ + N * t * (2 ^ k)⁻¹ := by gcongr
    _ = 1 / 2 * ((t : ℝ≥0∞) ^ 2 / 2 ^ k) + N * t / 2 ^ k := by
        simp only [div_eq_mul_inv]
        ring

/-- **The `wp` obligation.**  For a `t`-query adversary `A` with `t ≥ 2N`, the game against
`cmMultiExtractor`, run from the empty cache, ends with a won bit whose law puts mass at most
`½ · t² / 2^λ + N · t / 2^λ` on `true`.  The game has the law `lawSt` from the empty cache
(`WP_HASH_LAW`), the won bit has its first marginal (`DIST_FUN`), and that marginal is
bounded by `cm_multiExtractGame_law`. -/
theorem cm_multiExtractGame_wp {N : ℕ} {σ : Type} (A : Adversary k ℓ s N σ) (t : ℕ)
    (hA : IsTotalQueryBound A.run t) (h : 2 * N ≤ t) :
    ⊢ wp (lowerState ∅ (simulateQ (hashImpl k) (multiExtractGame A (cmMultiExtractor k ℓ s))))
        ⦃X, ∃ μ : PMF Bool,
          ⌜μ (true : Bool) ≤ 1 / 2 * ((t : ℝ≥0∞) ^ 2 / 2 ^ k) + N * t / 2 ^ k⌝ ∗
          (Prod.fst ∘ X) ~ μ⦄ := by
  refine entails_trans (WP_HASH_LAW _ ∅) (WP_CONS (m := BernoulliM) fun X ↦ ?_)
  iintro H
  iexists PMF.map Prod.fst (lawSt (multiExtractGame A (cmMultiExtractor k ℓ s)) ∅)
  isplitl []
  · ipureintro
    exact cm_multiExtractGame_law k ℓ s A t hA h
  · iapply DIST_FUN
    iexact H

/-- **The game's own run** (via adequacy, `ADEQUACY_EXISTS_MAP`).  Interpreted on coin flips
from the empty cache, the game reports `true` with probability at most
`½ · t² / 2^λ + N · t / 2^λ`, by Foxglove's adequacy theorem. -/
theorem cm_multiExtractGame_run {N : ℕ} {σ : Type} (A : Adversary k ℓ s N σ) (t : ℕ)
    (hA : IsTotalQueryBound A.run t) (h : 2 * N ≤ t) :
    ProbTree.lawOf (Prod.fst <$> lowerState ∅
        (simulateQ (hashImpl k) (multiExtractGame A (cmMultiExtractor k ℓ s)))) true
      ≤ 1 / 2 * ((t : ℝ≥0∞) ^ 2 / 2 ^ k) + N * t / 2 ^ k := by
  obtain ⟨μ, hμ, hlaw⟩ := ADEQUACY_EXISTS_MAP (m := BernoulliM) Prod.fst
    (cm_multiExtractGame_wp k ℓ s A t hA h)
  rw [interp_bernoulliM] at hlaw
  rwa [hlaw]

/-- **The game under VCVio's random oracle.**  Run through `(hashSpec k).randomOracle` from
the empty cache, the game against `cmMultiExtractor` is won with probability at most
`½ · t² / 2^λ + N · t / 2^λ`.  This is the triple `cm_multiExtractGame_wp`, read in VCVio's
probability semantics by `map_lawSt_of_wp` and `prEvent_randomOracle_run_map_eq`. -/
theorem cm_multiExtractGame_prEvent {N : ℕ} {σ : Type} (A : Adversary k ℓ s N σ) (t : ℕ)
    (hA : IsTotalQueryBound A.run t) (h : 2 * N ≤ t) :
    Pr{let v ← (simulateQ (hashSpec k).randomOracle
        (multiExtractGame A (cmMultiExtractor k ℓ s))).run ∅}[v.1 = true]
      ≤ 1 / 2 * ((t : ℝ≥0∞) ^ 2 / 2 ^ k) + N * t / 2 ^ k := by
  rw [prEvent_randomOracle_run_map_eq _ _ Prod.fst]
  exact map_lawSt_of_wp Prod.fst
    (φ := fun μ ↦ μ true ≤ 1 / 2 * ((t : ℝ≥0∞) ^ 2 / 2 ^ k) + N * t / 2 ^ k)
    (cm_multiExtractGame_wp k ℓ s A t hA h)

/-- **Adversaries with private coins.**  The adversary of `cm_multiExtractGame_prEvent` is
deterministic apart from its hash queries.  An adversary that first draws private coins `r`
from `coins` is the family `A r`, and the bound holds for it whenever every `A r` with `r` in
the support of `coins` makes at most `t` queries. -/
theorem cm_multiExtractGame_prEvent_of_coins {N : ℕ} {σ ρ : Type} (coins : ProbComp ρ)
    (A : ρ → Adversary k ℓ s N σ) (t : ℕ)
    (hA : ∀ r ∈ support coins, IsTotalQueryBound (A r).run t) (h : 2 * N ≤ t) :
    Pr{let v ← coins >>= fun r ↦ (simulateQ (hashSpec k).randomOracle
        (multiExtractGame (A r) (cmMultiExtractor k ℓ s))).run ∅}[v.1 = true]
      ≤ 1 / 2 * ((t : ℝ≥0∞) ^ 2 / 2 ^ k) + N * t / 2 ^ k :=
  prEvent_bind_le_of_forall_le_of_support coins _ _ fun r hr ↦
    cm_multiExtractGame_prEvent k ℓ s (A r) t (hA r hr) h

/-- **`CM` is multi-extractable** (Chiesa–Yogev, `lemma:cm-multi-extractability`).  For every
query bound `t` and number of commitments `N` with `t ≥ 2N`, `cmMultiExtractor` has
multi-extraction error at most `½ · t² / 2^λ + N · t / 2^λ`.  This is the triple
`cm_multiExtractGame_wp`, for every adversary.

The book also bounds the extractor's running time, by `O(N · t · (ℓ + s + λ))`.  That is not
stated here. -/
theorem cm_multiExtractable (N t : ℕ) (h : 2 * N ≤ t) :
    MultiExtractionBound (cmMultiExtractor k ℓ s) N t
      (1 / 2 * ((t : ℝ≥0∞) ^ 2 / 2 ^ k) + N * t / 2 ^ k) :=
  fun _ A hA ↦ cm_multiExtractGame_wp k ℓ s A t hA h

end Lemma

end Examples.MultiExtractability

end Foxglove
