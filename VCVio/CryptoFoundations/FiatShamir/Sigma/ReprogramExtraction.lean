/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.CryptoFoundations.FiatShamir.Sigma.KnowledgeExtraction
public import VCVio.CryptoFoundations.CoordinateFork.SpecialSoundness
public import VCVio.CryptoFoundations.Rewinding.FixedTape
public import VCVio.CryptoFoundations.Rewinding.Instances
public import VCVio.CryptoFoundations.Rewinding.TapeOracle
public import VCVio.CryptoFoundations.Rewinding.SamplingGame
import VCVio.CryptoFoundations.Rewinding.Laws
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
import VCVio.OracleComp.QueryTracking.RandomOracle.FiniteSupport

/-!
# Fiat–Shamir extraction by reprogramming one random-oracle entry

The prover, followed by the verifier's random-oracle query at its proof's index, is run once
against its frozen private tape and a lazy random oracle. If the proof verifies, the answer at
the index `(msg, a)` is reprogrammed to each challenge other than the first, drawn without
replacement, and the prover is rerun; every other random-oracle answer and the private tape stay
frozen across runs. The search stops when `k` accepting transcripts with commitment `a` and
pairwise distinct challenges have been found, or the challenges are exhausted
(`FiatShamir.reprogramFinder`). A `k`-ary special-soundness extractor turns them into a witness
(`FiatShamir.reprogramExtractor`).

For a prover making at most `Q` random-oracle queries and `N` challenges, the acceptance
probability is at most `(Q + 1)(k − 1)/N + (1 − (k − 1)/N)·Pr[k transcripts found]`, and the
expected number of complete prover runs is at most `k + Q(k − 1)`. The bound is linear in the
acceptance probability, unlike the forking-lemma bound of `FiatShamir.knowledgeExtractor_success`.

These statements are fixed-statement and extensional: they bound success probability and the
expected number of prover runs, not running time.

## Implementation notes

The proofs replace the lazy private tape and the lazy random oracle by uniform tables on a finite
set of tape positions and hash keys containing everything a run can query
(`Rewinding.TapeOracle.run_eager`). A rerun after reprogramming the key `(msg, a)` is then a run
against the tables updated at that key, so for each fixed private tape the finder is the sampling
game `Rewinding.samplingGame` of the function returning the verdict and the key of the proof's
index. The game's bounds hold for every tape, and `Rewinding.hitMass_le` applies with the keys the
prover queries; the bounds are affine, so they survive averaging over the tape.

## References

* T. Attema, S. Fehr, M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive Proofs*,
  TCC 2022, ePrint 2021/1377, Section 4.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace FiatShamir

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
variable (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (M : Type)

/-- The prover followed by the verifier's random-oracle query at its proof's index. It returns
the transcript `(a, c, z)` and the verifier's verdict. -/
@[expose] def proverWithVerdict (prover : KnowledgeProver Stmt Commit Chal Resp M)
    (pk : Stmt) (msg : M) :
    OracleComp (unifSpec + (M × Commit →ₒ Chal)) ((Commit × Chal × Resp) × Bool) := do
  let proof ← prover pk msg
  let c ← liftM ((unifSpec + (M × Commit →ₒ Chal)).query (.inr (msg, proof.1)))
  pure ((proof.1, c, proof.2), σ.verify pk proof.1 c proof.2)

section

variable [DecidableEq M] [DecidableEq Commit] [SampleableType Chal]

/-- Reprogram the attempt's random-oracle answer at `(msg, a)` to `c`, leaving the private tape
and the run count unchanged. -/
@[expose] def reprogramAt (msg : M) (a : Commit) (c : Chal) :
    StateT ((Rewinding.TapeOracle.policy (M × Commit) Chal).World × ℕ) ProbComp Unit :=
  StateT.mk fun s => (fun z => ((), ((s.1.1, z.2), s.2))) <$>
    (modify (·.cacheQuery (msg, a) c) :
      StateT (M × Commit →ₒ Chal).QueryCache ProbComp Unit).run s.1.2

/-- Search for `k` accepting transcripts with a common commitment and pairwise distinct
challenges by reprogramming the random-oracle answer at the first proof's index. It returns the
commitment and the transcripts, and the number of complete prover runs. -/
@[expose] def reprogramFinder [DecidableEq Chal] (k : ℕ)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M) (pk : Stmt) :
    ProbComp (Option (Commit × List (Chal × Resp)) × ℕ) :=
  let run := (Rewinding.TapeOracle.policy (M × Commit) Chal).rerun
    (fun _ : Unit => proverWithVerdict σ M prover pk msg)
  (fun z => (z.1, z.2.2)) <$> (do
    let ((a, c, z), v) ← run ()
    if v then
      let found ← Rewinding.collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
        (fun c' => do
          reprogramAt M msg a c'
          let ((a', c'', z'), v') ← run ()
          pure (if v' && decide (a' = a) then some (c'', z') else none))
        (k - 1) ((Rewinding.challengePool Chal).erase c)
      pure (if found.length = k - 1 then some (a, (c, z) :: found) else none)
    else pure none :
      StateT ((Rewinding.TapeOracle.policy (M × Commit) Chal).World × ℕ) ProbComp _).run
      ((Rewinding.TapeOracle.policy (M × Commit) Chal).empty, 0)

/-- Apply a `k`-ary extractor to the transcripts found by `FiatShamir.reprogramFinder`. -/
@[expose] def reprogramExtractor [DecidableEq Chal] (k : ℕ)
    (ext : Stmt → Commit → List (Chal × Resp) → ProbComp Wit)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M) (pk : Stmt) :
    ProbComp (Option Wit × ℕ) := do
  let z ← reprogramFinder σ M k prover msg pk
  match z.1 with
  | none => pure (none, z.2)
  | some (a, T) => do
      let w ← ext pk a T
      pure (some w, z.2)

end

/-! ### Runs against complete tables -/

open Rewinding Rewinding.TapeOracle

/-- A computation has the law of itself after unused draws of the tables. -/
private theorem eqd_bind_tables {D R γ : Type} (B : ℕ) (KR : Finset D)
    [SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1))] [SampleableType (KR → R)]
    (y : ProbComp γ) : y =ᵈ (do
      let _ ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let _ ← $ᵗ (KR → R)
      y) :=
  ((EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_const _ _).trans
    (OracleComp.EvalDistEq.bind_const _ _)).symm

/-- The prover with its verdict has a bound on its queries and its uniform-query sizes, and a
finite set containing every hash key it can query. -/
private theorem exists_keys [SampleableType Chal]
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M) :
    ∃ (B : ℕ) (KR : Finset (M × Commit)),
      IsTotalQueryBound (proverWithVerdict σ M prover pk msg) B ∧
        AllQueriesSatisfy (proverWithVerdict σ M prover pk msg) (Sum.elim (· ≤ B) (· ∈ KR)) := by
  classical
  obtain ⟨B, hB, hB'⟩ := exists_box (proverWithVerdict σ M prover pk msg)
  refine ⟨B, possibleRandomOracleKeys (proverWithVerdict σ M prover pk msg), hB,
    (hB'.and (allQueriesSatisfy_possibleRandomOracleKeys _)).mono fun t ht => ?_⟩
  rcases t with q | x
  · exact ht.1
  · exact ht.2

private theorem evalOn_proverWithVerdict (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : M × Commit → Chal)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M)
    (c : FixedTape.Cursor) :
    evalOn Tf Gf (proverWithVerdict σ M prover pk msg) c =
      (((evalOn Tf Gf (prover pk msg) c).1, Gf (msg, (evalOn Tf Gf (prover pk msg) c).1),
          (evalOn Tf Gf (prover pk msg) c).2),
        σ.verify pk (evalOn Tf Gf (prover pk msg) c).1
          (Gf (msg, (evalOn Tf Gf (prover pk msg) c).1)) (evalOn Tf Gf (prover pk msg) c).2) := by
  simp [evalOn, proverWithVerdict, tableImpl, StateT.run']
  rfl

/-- The key of the proof's index lies in every key set containing the program's hash queries. -/
private theorem mem_keys_evalOn (B : ℕ) (KR : Finset (M × Commit))
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M)
    (hq : AllQueriesSatisfy (proverWithVerdict σ M prover pk msg) (Sum.elim (· ≤ B) (· ∈ KR)))
    (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : M × Commit → Chal) (c : FixedTape.Cursor) :
    (msg, (evalOn Tf Gf (prover pk msg) c).1) ∈ KR := by
  have h := AllQueriesSatisfy.of_bind_right hq _ (evalOn_mem_support Tf Gf (prover pk msg) c)
  exact ((allQueriesSatisfy_query_bind_iff _ _ _).mp h).1

private theorem length_queriedKeys (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : M × Commit → Chal)
    {α : Type}
    (oa : OracleComp (unifSpec + (M × Commit →ₒ Chal)) α) :
    ∀ c l n, nmaHashQueryBound (M := M) (oa := oa) n →
      (queriedKeys Tf Gf oa c l).length ≤ l.length + n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro c l n _
      change l.length ≤ l.length + n
      omega
  | query_bind t k ih =>
      intro c l n hn
      have hn' := (nmaHashQueryBound_query_bind_iff M t k n).mp hn
      simp only [queriedKeys, simulateQ_bind, simulateQ_spec_query]
      rcases t with q | x
      · rw [keyLogImpl_inl_bind_run]
        exact ih _ (FixedTape.advance c q) l n (hn'.2 _)
      · rw [keyLogImpl_inr_bind_run]
        have := ih (Gf x) c (x :: l) (n - 1) (hn'.2 (Gf x))
        simp only [List.length_cons] at this
        have h0 : 0 < n := hn'.1
        change (queriedKeys Tf Gf (k (Gf x)) c (x :: l)).length ≤ l.length + n
        omega

/-- Every output of the prover-with-verdict carries the verifier's verdict on its transcript. -/
private theorem verdict_of_mem_support (prover : KnowledgeProver Stmt Commit Chal Resp M)
    (pk : Stmt)
    (msg : M) (y : (Commit × Chal × Resp) × Bool)
    (hy : y ∈ support (proverWithVerdict σ M prover pk msg)) :
    y.2 = σ.verify pk y.1.1 y.1.2.1 y.1.2.2 := by
  simp only [proverWithVerdict, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hy
  obtain ⟨proof, -, c, -, rfl⟩ := hy
  rfl

section

variable [DecidableEq M] [DecidableEq Commit]

/-- The transcript a rerun contributes when it accepts with commitment `a`. -/
private def hitOf (a : Commit) (y : (Commit × Chal × Resp) × Bool) : Option (Chal × Resp) :=
  if y.2 && decide (y.1.1 = a) then some (y.1.2.1, y.1.2.2) else none

/-- One child of the finder against complete tables: charge one run and evaluate the prover with
the table updated at `(msg, a)`. -/
private def eagerChild (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M) (pk : Stmt)
    (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : M × Commit → Chal) (a : Commit) (c' : Chal) :
    StateT ℕ ProbComp (Option (Chal × Resp)) := do
  modify (· + 1)
  pure (hitOf a (evalOn Tf (Function.update Gf (msg, a) c')
    (proverWithVerdict σ M prover pk msg) (fun _ => 0)))

private theorem eagerChild_run (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M)
    (pk : Stmt)
    (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : M × Commit → Chal) (a : Commit) (c' : Chal)
    (n : ℕ) :
    (eagerChild σ M prover msg pk Tf Gf a c').run n =
      pure (hitOf a (evalOn Tf (Function.update Gf (msg, a) c')
        (proverWithVerdict σ M prover pk msg) (fun _ => 0)), n + 1) :=
  rfl

private theorem eagerChild_update (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M)
    (pk : Stmt) (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : M × Commit → Chal) (a : Commit)
    (x : Chal) :
    eagerChild σ M prover msg pk Tf (Function.update Gf (msg, a) x) a =
      eagerChild σ M prover msg pk Tf Gf a := by
  funext c'
  simp [eagerChild, Function.update_idem]

private theorem hitOf_eq_some {a : Commit} {y : (Commit × Chal × Resp) × Bool} {w : Chal × Resp}
    (h : hitOf a y = some w) : y.2 = true ∧ y.1.1 = a ∧ w = (y.1.2.1, y.1.2.2) := by
  unfold hitOf at h
  split at h
  · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Option.some.injEq] at h
      exact ⟨hc.1, hc.2, h.symm⟩
  · simp at h

private theorem kvr_eq (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M) :
    knowledgeVerifyRun σ hr M prover pk msg =
      (fun z => z.2) <$> (simulateQ (Fork.unifForward M Commit Chal + Fork.roImpl M Commit Chal)
        (proverWithVerdict σ M prover pk msg)).run' (∅, []) := by
  unfold knowledgeVerifyRun proverWithVerdict
  simp only [FiatShamir, simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind,
    map_bind, StateT.run_pure, map_pure]
  simp [HasQuery.query, QueryImpl.simulateQ_add_liftM_query_right]

section

variable [SampleableType Chal]

/-- One child of the finder: reprogram the answer at `(msg, a)` to `c'` and rerun. -/
private def lazyChild (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M) (pk : Stmt)
    (a : Commit) (c' : Chal) :
    StateT ((policy (M × Commit) Chal).World × ℕ) ProbComp (Option (Chal × Resp)) := do
  reprogramAt M msg a c'
  let y ← (policy (M × Commit) Chal).rerun
    (fun _ : Unit => proverWithVerdict σ M prover pk msg) ()
  pure (hitOf a y)

private theorem lazyChild_run (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M)
    (pk : Stmt)
    (a : Commit) (c' : Chal) (w : (policy (M × Commit) Chal).World) (n : ℕ) :
    (lazyChild σ M prover msg pk a c').run (w, n) =
      ((fun z => (z.1, (z.2.1, n + 1))) <$>
        (simulateQ (policy (M × Commit) Chal).answer
            (proverWithVerdict σ M prover pk msg)).run
          (mkWorld (worldTape w) ((worldRO w).cacheQuery (msg, a) c'),
            cursorOf (fun _ => 0))) >>= fun p => pure (hitOf a p.1, p.2) :=
  rfl

/-- A child followed by a continuation, against the lazy world, has the law of the child against
complete tables followed by the continuation's law against the same tables. -/
private theorem child_eager (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M) (pk : Stmt)
    (a : Commit) (c' : Chal) (B : ℕ) (KR : Finset (M × Commit))
    [SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1))] [SampleableType (KR → Chal)]
    (hB : IsTotalQueryBound (proverWithVerdict σ M prover pk msg) B)
    (hq : AllQueriesSatisfy (proverWithVerdict σ M prover pk msg) (Sum.elim (· ≤ B) (· ∈ KR)))
    {X γ : Type}
    (restL : Option (Chal × Resp) →
      StateT ((policy (M × Commit) Chal).World × ℕ) ProbComp X)
    (restE : ((p : ℕ × ℕ) → Fin (p.1 + 1)) → (M × Commit → Chal) → Option (Chal × Resp) →
      StateT ℕ ProbComp X)
    (K : X × ℕ → ProbComp γ)
    (hrest : ∀ o w m, ((restL o).run (w, m) >>= fun z => K (z.1, z.2.2)) =ᵈ (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let g ← $ᵗ (KR → Chal)
      (restE (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g) o).run m >>= K))
    (hupd : ∀ Tf Gf x o, restE Tf (Function.update Gf (msg, a) x) o = restE Tf Gf o)
    (w : (policy (M × Commit) Chal).World) (n : ℕ) :
    ((lazyChild σ M prover msg pk a c').run (w, n) >>= fun p =>
        (restL p.1).run p.2 >>= fun z => K (z.1, z.2.2)) =ᵈ (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let g ← $ᵗ (KR → Chal)
      (eagerChild σ M prover msg pk (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g) a
          c').run n >>= fun p =>
        (restE (tapeTable B (worldTape w) T) (roTable KR (worldRO w) g) p.1).run p.2 >>= K) := by
  rw [lazyChild_run]
  simp only [bind_map_left, bind_assoc, pure_bind]
  refine (run_eager B KR
    (fun y Tf Gf => (restE Tf Gf (hitOf a y)).run (n + 1) >>= K)
    (fun y w' => (restL (hitOf a y)).run (w', n + 1) >>= fun z => K (z.1, z.2.2))
    (fun y w' => hrest _ _ _) _ B hB hq (fun _ => 0) (fun _ => by omega) _).trans
      (EvalDistEq.bind_right _ fun T => EvalDistEq.bind_right _ fun g => ?_)
  simp only [worldTape_mkWorld, worldRO_mkWorld, roTable_cacheQuery, eagerChild_run, pure_bind,
    hupd]
  exact EvalDistEq.refl _

/-- The finder's search for further transcripts, against the lazy world, has the law of the same
search against complete tables extending the world's caches. -/
private theorem collect_eager (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M)
    (pk : Stmt)
    (a : Commit) (B : ℕ) (KR : Finset (M × Commit))
    [SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1))] [SampleableType (KR → Chal)]
    (hB : IsTotalQueryBound (proverWithVerdict σ M prover pk msg) B)
    (hq : AllQueriesSatisfy (proverWithVerdict σ M prover pk msg) (Sum.elim (· ≤ B) (· ∈ KR)))
    {γ : Type} (len : ℕ) :
    ∀ (r : ℕ) (pool : List Chal), pool.length = len →
    ∀ (K : List (Chal × Resp) × ℕ → ProbComp γ) (w : (policy (M × Commit) Chal).World)
      (n : ℕ),
      ((collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
          (lazyChild σ M prover msg pk a) r pool).run (w, n) >>= fun z => K (z.1, z.2.2)) =ᵈ
        (do
          let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
          let g ← $ᵗ (KR → Chal)
          (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
            (eagerChild σ M prover msg pk (tapeTable B (worldTape w) T)
              (roTable KR (worldRO w) g) a) r pool).run n >>= K) := by
  induction len with
  | zero =>
      intro r pool hp K w n
      obtain rfl := List.length_eq_zero_iff.mp hp
      simp only [collectChildren_nil, StateT.run_pure, pure_bind]
      exact eqd_bind_tables B KR _
  | succ len ih =>
      intro r pool hp K w n
      cases r with
      | zero =>
          simp only [collectChildren_zero, StateT.run_pure, pure_bind]
          exact eqd_bind_tables B KR _
      | succ r =>
          cases pool with
          | nil => simp at hp
          | cons c₀ cs =>
              simp only [collectChildren_cons_elim, StateT.run_bind, StateT.run_lift, bind_assoc,
                pure_bind]
              refine EvalDistEq.trans ?_ ((EvalDistEq.bind_right _ fun _ =>
                OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
                  (OracleComp.EvalDistEq.bind_bind_swap _ _ _)).symm
              refine EvalDistEq.bind_right _ fun i => ?_
              have hi : (i : ℕ) < (c₀ :: cs).length := by simpa using i.isLt
              have hlen : ((c₀ :: cs).eraseIdx i).length = len := by
                rw [List.length_eraseIdx_of_lt hi]
                simp only [List.length_cons] at hp ⊢
                omega
              exact child_eager σ M prover msg pk a _ B KR hB hq
                (fun o => Option.elim o
                  (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
                    (lazyChild σ M prover msg pk a) (r + 1) ((c₀ :: cs).eraseIdx i))
                  fun x => (x :: ·) <$> collectChildren
                    (fun n => StateT.lift (ProbComp.uniformFin n))
                    (lazyChild σ M prover msg pk a) r ((c₀ :: cs).eraseIdx i))
                (fun Tf Gf o => Option.elim o
                  (collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
                    (eagerChild σ M prover msg pk Tf Gf a) (r + 1) ((c₀ :: cs).eraseIdx i))
                  fun x => (x :: ·) <$> collectChildren
                    (fun n => StateT.lift (ProbComp.uniformFin n))
                    (eagerChild σ M prover msg pk Tf Gf a) r ((c₀ :: cs).eraseIdx i))
                K
                (fun o w' m => by
                  cases o with
                  | none => exact ih (r + 1) _ hlen K w' m
                  | some x =>
                      simp only [Option.elim, StateT.run_map, bind_map_left]
                      exact ih r _ hlen (fun z => K (x :: z.1, z.2)) w' m)
                (fun Tf Gf x o => by cases o <;> simp only [Option.elim, eagerChild_update])
                w n

/-- The finder's body, with projections in place of pattern matching. -/
private def finderBody [DecidableEq Chal] (k : ℕ)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M) (pk : Stmt) :
    StateT ((policy (M × Commit) Chal).World × ℕ) ProbComp
      (Option (Commit × List (Chal × Resp))) := do
  let y ← (policy (M × Commit) Chal).rerun
    (fun _ : Unit => proverWithVerdict σ M prover pk msg) ()
  if y.2 then
    let found ← Rewinding.collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
      (lazyChild σ M prover msg pk y.1.1) (k - 1) ((Rewinding.challengePool Chal).erase y.1.2.1)
    pure (if found.length = k - 1 then some (y.1.1, (y.1.2.1, y.1.2.2) :: found) else none)
  else pure none

/-- The finder against complete tables. -/
private def eagerFinder [DecidableEq Chal] (k : ℕ)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M) (pk : Stmt)
    (Tf : (p : ℕ × ℕ) → Fin (p.1 + 1)) (Gf : M × Commit → Chal) :
    ProbComp (Option (Commit × List (Chal × Resp)) × ℕ) :=
  let y := evalOn Tf Gf (proverWithVerdict σ M prover pk msg) (fun _ => 0)
  if y.2 then
    (fun z => (if z.1.length = k - 1 then some (y.1.1, (y.1.2.1, y.1.2.2) :: z.1) else none,
      z.2)) <$>
      (Rewinding.collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
        (eagerChild σ M prover msg pk Tf Gf y.1.1) (k - 1)
        ((Rewinding.challengePool Chal).erase y.1.2.1)).run 1
  else pure (none, 1)

private theorem reprogramFinder_eq [DecidableEq Chal] (k : ℕ)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M) (pk : Stmt) :
    reprogramFinder σ M k prover msg pk =
      (fun z => (z.1, z.2.2)) <$> (finderBody σ M k prover msg pk).run
        ((policy (M × Commit) Chal).empty, 0) := by
  unfold reprogramFinder finderBody
  congr 2

/-- The finder, followed by any continuation, has the law of the finder against uniform tables
on the key sets. -/
private theorem finder_eager [DecidableEq Chal] (k : ℕ)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M) (pk : Stmt)
    (B : ℕ) (KR : Finset (M × Commit))
    [SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1))] [SampleableType (KR → Chal)]
    (hB : IsTotalQueryBound (proverWithVerdict σ M prover pk msg) B)
    (hq : AllQueriesSatisfy (proverWithVerdict σ M prover pk msg) (Sum.elim (· ≤ B) (· ∈ KR)))
    {γ : Type} (K0 : Option (Commit × List (Chal × Resp)) × ℕ → ProbComp γ) :
    (reprogramFinder σ M k prover msg pk >>= K0) =ᵈ (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let g ← $ᵗ (KR → Chal)
      eagerFinder σ M k prover msg pk (tapeTable B ∅ T) (roTable KR ∅ g) >>= K0) := by
  rw [reprogramFinder_eq, bind_map_left]
  simp only [finderBody, StateT.run_bind, ResetPolicy.rerun_apply, StateT.run_mk, bind_assoc,
    bind_map_left]
  refine (run_eager B KR
    (fun y Tf Gf => if y.2 then
        (Rewinding.collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
          (eagerChild σ M prover msg pk Tf Gf y.1.1) (k - 1)
          ((Rewinding.challengePool Chal).erase y.1.2.1)).run 1 >>= fun z =>
            K0 (if z.1.length = k - 1 then some (y.1.1, (y.1.2.1, y.1.2.2) :: z.1) else none, z.2)
      else K0 (none, 1))
    (fun y w => (if y.2 then
        Rewinding.collectChildren (fun n => StateT.lift (ProbComp.uniformFin n))
          (lazyChild σ M prover msg pk y.1.1) (k - 1)
          ((Rewinding.challengePool Chal).erase y.1.2.1) >>= fun found =>
            pure (if found.length = k - 1 then some (y.1.1, (y.1.2.1, y.1.2.2) :: found)
              else none)
      else pure none).run (w, 0 + 1) >>= fun z => K0 (z.1, z.2.2))
    (fun y w => ?_) _ B hB hq (fun _ => 0) (fun _ => by omega)
    (policy (M × Commit) Chal).empty).trans
      (EvalDistEq.bind_right _ fun T => EvalDistEq.bind_right _ fun g => ?_)
  · cases hy : y.2
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
      exact eqd_bind_tables B KR _
    · simp only [↓reduceIte, StateT.run_bind, bind_assoc, StateT.run_pure, pure_bind]
      exact collect_eager σ M prover msg pk y.1.1 B KR hB hq _ (k - 1) _ rfl
        (fun z => K0 (if z.1.length = k - 1 then some (y.1.1, (y.1.2.1, y.1.2.2) :: z.1)
          else none, z.2)) w (0 + 1)
  · simp only [eagerFinder, worldTape_empty, worldRO_empty]
    by_cases hy : (evalOn (tapeTable B ∅ T) (roTable KR ∅ g)
      (proverWithVerdict σ M prover pk msg) (fun _ => 0)).2 = true
    · simp only [hy, ↓reduceIte, bind_map_left]
      exact EvalDistEq.refl _
    · simp only [hy, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact EvalDistEq.refl _

/-- The verdict and the key of the proof's index, for a run against a fixed tape and a table on
the key set. -/
private noncomputable def roundM (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt)
    (msg : M) (B : ℕ) (KR : Finset (M × Commit)) (d : KR)
    (T : (p : boxKeys B) → Fin (p.1.1 + 1)) (j : KR → Chal) : Bool × KR :=
  let y := evalOn (tapeTable B ∅ T) (roTable KR ∅ j) (proverWithVerdict σ M prover pk msg)
    (fun _ => 0)
  (y.2, if h : (msg, y.1.1) ∈ KR then ⟨(msg, y.1.1), h⟩ else d)

/-- Against a fixed tape, the eager finder's success and run count are those of the sampling
game of the round function. -/
private theorem eagerFinder_eq_game [DecidableEq Chal] {k : ℕ} (hk : 1 ≤ k)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M)
    (B : ℕ) (KR : Finset (M × Commit)) (d : KR)
    (hq : AllQueriesSatisfy (proverWithVerdict σ M prover pk msg) (Sum.elim (· ≤ B) (· ∈ KR)))
    (T : (p : boxKeys B) → Fin (p.1.1 + 1)) :
    ($ᵗ (KR → Chal) >>= fun j =>
        eagerFinder σ M k prover msg pk (tapeTable B ∅ T) (roTable KR ∅ j) >>= fun z =>
          pure (z.1.isSome, z.2)) =
      (samplingGame (roundM σ M prover pk msg B KR d T) k >>= fun z =>
        pure (decide (z.1 = k), z.2)) := by
  rw [samplingGame_eq_drawUntil, bind_assoc]
  refine bind_congr fun j => ?_
  have ha := mem_keys_evalOn σ M B KR prover pk msg hq (tapeTable B ∅ T) (roTable KR ∅ j)
    (fun _ => 0)
  have hround : roundM σ M prover pk msg B KR d T j =
      ((evalOn (tapeTable B ∅ T) (roTable KR ∅ j) (proverWithVerdict σ M prover pk msg)
        (fun _ => 0)).2, ⟨_, ha⟩) := by
    simp only [roundM, evalOn_proverWithVerdict, ha, ↓reduceDIte]
  -- the hit predicate of the game is the finder's acceptance test
  have hP : (fun c => decide (roundM σ M prover pk msg B KR d T
      (Function.update j ⟨_, ha⟩ c) = (true, ⟨_, ha⟩))) = fun c =>
      (evalOn (tapeTable B ∅ T) (Function.update (roTable KR ∅ j)
        (msg, (evalOn (tapeTable B ∅ T) (roTable KR ∅ j) (prover pk msg) fun _ => 0).1) c)
        (proverWithVerdict σ M prover pk msg) (fun _ => 0)).2 &&
      decide ((evalOn (tapeTable B ∅ T) (Function.update (roTable KR ∅ j)
        (msg, (evalOn (tapeTable B ∅ T) (roTable KR ∅ j) (prover pk msg) fun _ => 0).1) c)
        (proverWithVerdict σ M prover pk msg) (fun _ => 0)).1.1 =
          (evalOn (tapeTable B ∅ T) (roTable KR ∅ j) (prover pk msg) fun _ => 0).1) := by
    funext c
    have hc := mem_keys_evalOn σ M B KR prover pk msg hq (tapeTable B ∅ T)
      (Function.update (roTable KR ∅ j)
        (msg, (evalOn (tapeTable B ∅ T) (roTable KR ∅ j) (prover pk msg) fun _ => 0).1) c)
      (fun _ => 0)
    have key : ∀ (v : Bool) (a' a : Commit) (h' : (msg, a') ∈ KR) (h : (msg, a) ∈ KR),
        decide ((v, (⟨(msg, a'), h'⟩ : KR)) = (true, ⟨(msg, a), h⟩)) = (v && decide (a' = a)) := by
      intro v a' a h' h
      cases v <;> simp
    simp only [roundM, roTable_update_key KR j _ ha, hc, ↓reduceDIte, evalOn_proverWithVerdict]
    exact key _ _ _ _ _
  have hj : j ⟨_, ha⟩ = roTable KR ∅ j
      (msg, (evalOn (tapeTable B ∅ T) (roTable KR ∅ j) (prover pk msg) fun _ => 0).1) := by
    simp [roTable, tableExtending, keyTable, ha]
  rw [hround, hP, hj]
  simp only [eagerFinder]
  have h11 : (evalOn (tapeTable B ∅ T) (roTable KR ∅ j) (proverWithVerdict σ M prover pk msg)
      (fun _ => 0)).1.1 = (evalOn (tapeTable B ∅ T) (roTable KR ∅ j)
        (prover pk msg) fun _ => 0).1 := by
    rw [evalOn_proverWithVerdict]
  have h121 : (evalOn (tapeTable B ∅ T) (roTable KR ∅ j) (proverWithVerdict σ M prover pk msg)
      (fun _ => 0)).1.2.1 = roTable KR ∅ j
        (msg, (evalOn (tapeTable B ∅ T) (roTable KR ∅ j) (prover pk msg) fun _ => 0).1) := by
    rw [evalOn_proverWithVerdict]
  rw [h11, h121]
  by_cases hv : (evalOn (tapeTable B ∅ T) (roTable KR ∅ j) (proverWithVerdict σ M prover pk msg)
      (fun _ => 0)).2 = true
  · simp only [hv, ↓reduceIte]
    rw [collectChildren_run_eq_drawUntil _ _ _
      (fun c n => eagerChild_run σ M prover msg pk _ _ _ c n)
      _ _ _ rfl]
    simp only [Functor.map_map, bind_map_left]
    refine bind_congr fun dl => ?_
    simp only [List.length_map]
    split <;> simp <;> omega
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, pure_bind]
    simp
    omega

section acceptance

private theorem sim_eq {α : Type} (oa : OracleComp (unifSpec + (M × Commit →ₒ Chal)) α) :
    ∀ (cache : (M × Commit →ₒ Chal).QueryCache) (log : List (M × Commit)),
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + uniformSampleImpl (spec := (Unit →ₒ Chal)))
        ((simulateQ (Fork.unifForward M Commit Chal + Fork.roImpl M Commit Chal) oa).run'
          (cache, log)) =
      (simulateQ (QueryImpl.parallelStateT (coins (S := Unit))
        (M × Commit →ₒ Chal).randomOracle) oa).run' ((), cache) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro cache log; simp
  | query_bind t k ih =>
      intro cache log
      rcases t with n | mc
      · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
          QueryImpl.add_apply_inl, Fork.unifForward_apply, QueryImpl.parallelStateT_apply,
          StateT.run_lift, StateT.run_mk, coins, QueryImpl.liftTarget_apply_run,
          QueryImpl.ofLift_apply, bind_assoc, pure_bind, map_bind, bind_map_left, simulateQ_map,
          Fork.wrappedUniformQuery]
        refine bind_congr fun u => ?_
        have h := ih u cache log
        simp only [StateT.run'_eq, simulateQ_map, coins] at h
        simpa [Prod.map] using h
      · cases hc : cache mc with
        | some v =>
            simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
              QueryImpl.add_apply_inr, QueryImpl.parallelStateT_apply, StateT.run_mk,
              Fork.roImpl_run_some M mc cache log v hc, randomOracle.run_eq, hc, pure_bind,
              map_pure, Prod.map]
            simpa [StateT.run'_eq] using ih v cache log
        | none =>
            simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
              QueryImpl.add_apply_inr, QueryImpl.parallelStateT_apply, StateT.run_mk,
              Fork.roImpl_run_none M mc cache log hc, randomOracle.run_eq, hc, bind_assoc,
              pure_bind, map_bind, Fork.wrappedChallengeQuery, simulateQ_map,
                uniformSampleImpl_apply]
            refine bind_congr fun v => ?_
            simp only [map_pure, pure_bind, Prod.map, id]
            simpa [StateT.run'_eq] using ih v (cache.cacheQuery mc v) (log ++ [mc])

/-- The acceptance probability of the actual verifier is the average verdict of one run against
complete tables. -/
private theorem acceptance_eager (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt)
    (msg : M) (B : ℕ) (KR : Finset (M × Commit))
    [SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1))] [SampleableType (KR → Chal)]
    (hB : IsTotalQueryBound (proverWithVerdict σ M prover pk msg) B)
    (hq : AllQueriesSatisfy (proverWithVerdict σ M prover pk msg) (Sum.elim (· ≤ B) (· ∈ KR))) :
    knowledgeAcceptance σ hr M prover pk msg = prEvent (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let g ← $ᵗ (KR → Chal)
      pure ((evalOn (tapeTable B ∅ T) (roTable KR ∅ g) (proverWithVerdict σ M prover pk msg)
        (fun _ => 0)).2 = true)) := by
  let : UniformAnswerMeasure (Unit →ₒ Chal) := UniformAnswerMeasure.ofFiniteNonempty _
  have hfirst := run_eager B KR (fun y _ _ => (pure y.2 : ProbComp Bool))
    (fun y _ => pure y.2) (fun _ _ => eqd_bind_tables B KR _)
    (proverWithVerdict σ M prover pk msg) B hB hq (fun _ => 0) (fun _ => by omega)
    (policy (M × Commit) Chal).empty
  have hfaith :=
    (policy (M × Commit) Chal).faithful (proverWithVerdict σ M prover pk msg)
  have hU := Fork.simulateQ_uniformImpl_evalDistEq
    ((simulateQ (Fork.unifForward M Commit Chal + Fork.roImpl M Commit Chal)
      (proverWithVerdict σ M prover pk msg)).run' (∅, []))
  rw [sim_eq] at hU
  unfold knowledgeAcceptance
  rw [kvr_eq, prEvent_map, ← hU.prEvent_eq]
  simp only [pure_bind] at hfaith
  rw [← hfaith.prEvent_eq]
  have e1 : prEvent ((fun x => x.2 = true) <$>
      (simulateQ (policy (M × Commit) Chal).answer
          (proverWithVerdict σ M prover pk msg)).run'
        ((policy (M × Commit) Chal).empty,
          (policy (M × Commit) Chal).begin)) =
      prEvent ((fun b => b = true) <$>
        ((simulateQ (policy (M × Commit) Chal).answer
          (proverWithVerdict σ M prover pk msg)).run
            ((policy (M × Commit) Chal).empty, cursorOf fun _ => 0) >>= fun z =>
              (pure z.1.2 : ProbComp Bool))) := by
    rw [StateT.run'_eq, prEvent_map, bind_pure_comp, prEvent_map]
    rfl
  rw [e1, hfirst.prEvent_eq]
  simp only [worldTape_empty, worldRO_empty, map_bind, map_pure]

end acceptance

private theorem hitMass_round_le [Fintype Chal]
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M)
    (B : ℕ) (KR : Finset (M × Commit)) (d : KR)
    (hq : AllQueriesSatisfy (proverWithVerdict σ M prover pk msg) (Sum.elim (· ≤ B) (· ∈ KR)))
    (Q : ℕ) (hQ : nmaHashQueryBound (M := M) (oa := prover pk msg) Q)
    (T : (p : boxKeys B) → Fin (p.1.1 + 1)) :
    hitMass (roundM σ M prover pk msg B KR d T) ≤ Q + 1 := by
  classical
  have hqP : AllQueriesSatisfy (prover pk msg) (Sum.elim (· ≤ B) (· ∈ KR)) :=
    AllQueriesSatisfy.of_bind_left hq
  refine hitMass_le _ Q (fun j => (queriedKeys (tapeTable B ∅ T) (roTable KR ∅ j) (prover pk msg)
    (fun _ => 0) []).toFinset.subtype (· ∈ KR)) (fun j => ?_) (fun j j' hj => ?_)
  · rw [Finset.card_subtype]
    refine (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_)
    simpa using length_queriedKeys M (tapeTable B ∅ T) (roTable KR ∅ j) (prover pk msg) _ [] Q hQ
  · have he : evalOn (tapeTable B ∅ T) (roTable KR ∅ j') (prover pk msg) (fun _ => 0) =
        evalOn (tapeTable B ∅ T) (roTable KR ∅ j) (prover pk msg) (fun _ => 0) := by
      refine evalOn_congr_queriedKeys _ _ _ _ _ [] fun t ht => ?_
      rcases mem_queriedKeys _ _ KR B _ hqP _ [] t ht with h | h
      · simp at h
      · have hm : (⟨t, h⟩ : KR) ∈ (queriedKeys (tapeTable B ∅ T) (roTable KR ∅ j) (prover pk msg)
            (fun _ => 0) []).toFinset.subtype (· ∈ KR) := by
          simpa [Finset.mem_subtype] using ht
        simp [roTable, tableExtending, keyTable, h, hj _ hm]
    simp only [roundM, evalOn_proverWithVerdict, he]

/-- After the answer at `(msg, a)` is fixed in the world, a rerun whose proof has commitment
`a` reads that answer. -/
private theorem challenge_of_cached (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt)
    (msg : M) (a : Commit) (c' : Chal) (w : (policy (M × Commit) Chal).World)
    (cur : (policy (M × Commit) Chal).Cursor) (h : worldRO w (msg, a) = some c')
    (z) (hz : z ∈ support ((simulateQ (policy (M × Commit) Chal).answer
      (proverWithVerdict σ M prover pk msg)).run (w, cur)))
    (ha : z.1.1.1 = a) : z.1.1.2.1 = c' := by
  simp only [proverWithVerdict, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨x, hx, y, hy, hz⟩ := hz
  have hle := (policy (M × Commit) Chal).grows_run (prover pk msg) w cur x hx
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have ha' : x.1.1 = a := ha
  have hro : worldRO x.2.1 (msg, a) = some c' := hle.2 h
  rw [simulateQ_spec_query, ha', answer_inr_of_cached (msg, a) x.2.1 x.2.2 c' hro] at hy
  rw [support_pure, Set.mem_singleton_iff] at hy
  subst hy
  rfl

/-- Every output of the finder consists of `k` accepting transcripts with the returned
commitment and pairwise distinct challenges. -/
theorem reprogramFinder_sound [DecidableEq Chal] {k : ℕ} (hk : 1 ≤ k)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (msg : M) (pk : Stmt)
    (z : Option (Commit × List (Chal × Resp)) × ℕ)
    (hz : z ∈ support (reprogramFinder σ M k prover msg pk))
    (a : Commit) (T : List (Chal × Resp)) (hT : z.1 = some (a, T)) :
    (∀ p ∈ T, σ.verify pk a p.1 p.2 = true) ∧ (T.map Prod.fst).Nodup ∧ T.length = k := by
  rw [reprogramFinder_eq, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  simp only [finderBody, StateT.run_bind, mem_support_bind_iff, ResetPolicy.rerun_apply,
    StateT.run_mk, support_map, Set.mem_image] at hy
  obtain ⟨p, ⟨x, hx, rfl⟩, hy⟩ := hy
  have hv := verdict_of_mem_support σ M prover pk msg x.1
    (mem_support_of_mem_support_simulateQ_run _ _ _ hx)
  simp only at hy hT
  cases hb : x.1.2 with
  | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hy
      subst hy
      simp at hT
  | true =>
      simp only [hb, ↓reduceIte, StateT.run_bind, mem_support_bind_iff, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨⟨found, s'⟩, hfound, rfl⟩ := hy
      simp only at hT
      split at hT
      · next hlen =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hT
          obtain ⟨rfl, rfl⟩ := hT
          have hchild : ∀ c' s w s', (some w, s') ∈ support
              ((lazyChild σ M prover msg pk x.1.1.1 c').run s) →
              w.1 = c' ∧ σ.verify pk x.1.1.1 w.1 w.2 = true := by
            intro c' s w s' hw
            obtain ⟨ws, n⟩ := s
            rw [lazyChild_run, bind_map_left, mem_support_bind_iff] at hw
            obtain ⟨zz, hzz, hw⟩ := hw
            rw [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
            obtain ⟨h1, h2, h3⟩ := hitOf_eq_some hw.1.symm
            have hc := challenge_of_cached σ M prover pk msg x.1.1.1 c' _ _
              (by simp [worldRO_mkWorld]) zz hzz h2
            have hvz := verdict_of_mem_support σ M prover pk msg zz.1
              (mem_support_of_mem_support_simulateQ_run _ _ _ hzz)
            subst h3
            refine ⟨hc, ?_⟩
            rw [← h2, ← hvz, h1]
          obtain ⟨hnd, hmem⟩ := sound_collectChildren_run _ _ Prod.fst
            (fun w => σ.verify pk x.1.1.1 w.1 w.2 = true) hchild _ (k - 1) _ rfl
            ((nodup_challengePool Chal).erase _) _ found s' hfound
          refine ⟨?_, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · rw [← hv, hb]
            · exact (hmem q hq).2
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hc => ?_, hnd⟩
            obtain ⟨v, hv', hv''⟩ := List.mem_map.mp hc
            have := (hmem v hv').1
            rw [hv''] at this
            exact (nodup_challengePool Chal).not_mem_erase this
          · rw [List.length_cons, hlen]
            omega
      · simp at hT

/-- The finder's success probability for a prover making at most `Q` random-oracle queries. -/
theorem reprogramFinder_success [Fintype Chal] [DecidableEq Chal] {k : ℕ} (hk : 1 ≤ k)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M) (Q : ℕ)
    (hQ : nmaHashQueryBound (M := M) (oa := prover pk msg) Q) :
    knowledgeAcceptance σ hr M prover pk msg ≤
      (Q + 1 : ℝ≥0∞) * (((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card Chal) +
        (1 - ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card Chal) *
          Pr{let z ← reprogramFinder σ M k prover msg pk}[z.1.isSome] := by
  classical
  obtain ⟨B, KR, hB, hq⟩ := exists_keys σ M prover pk msg
  let d : KR := ⟨_, mem_keys_evalOn σ M B KR prover pk msg hq (fun _ => 0)
    (fun _ => Classical.arbitrary Chal) (fun _ => 0)⟩
  let : SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1)) := SampleableType.piOfFintype _
  let : MeasurableSpace ((p : boxKeys B) → Fin (p.1.1 + 1)) := ⊤
  rw [acceptance_eager σ hr M prover pk msg B KR hB hq]
  have hfind := (finder_eager σ M k prover msg pk B KR hB hq
    (fun z => (pure z.1.isSome : ProbComp Bool))).prEvent_eq (· = true)
  have hgame := eagerFinder_eq_game σ M hk prover pk msg B KR d hq
  have hPr : Pr{let z ← reprogramFinder σ M k prover msg pk}[z.1.isSome] =
      ∫⁻ T, Pr{let z ← samplingGame (roundM σ M prover pk msg B KR d T) k}[z.1 = k]
        ∂𝒟[$ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))] := by
    have e1 : Pr{let z ← reprogramFinder σ M k prover msg pk}[z.1.isSome] =
        prEvent ((· = true) <$> (reprogramFinder σ M k prover msg pk >>= fun z =>
          (pure z.1.isSome : ProbComp Bool))) := by
      simp
    rw [e1, hfind, prEvent_bind_eq_lintegral_of_discrete]
    refine lintegral_congr fun T => ?_
    have h3 := congrArg (fun mx => prEvent ((fun p => p.1 = true) <$> mx)) (hgame T)
    simp only [map_bind, map_pure] at h3 ⊢
    simpa [bind_assoc] using h3
  have hacc : prEvent (do
      let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
      let g ← $ᵗ (KR → Chal)
      pure ((evalOn (tapeTable B ∅ T) (roTable KR ∅ g) (proverWithVerdict σ M prover pk msg)
        (fun _ => 0)).2 = true)) =
      ∫⁻ T, Pr{let g ← $ᵗ (KR → Chal)}[(roundM σ M prover pk msg B KR d T g).1 = true]
        ∂𝒟[$ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))] := by
    rw [prEvent_bind_of_discrete]
    refine lintegral_congr fun T => ?_
    simp only [bind_pure_comp]
    rfl
  rw [hacc, hPr]
  calc ∫⁻ T, Pr{let g ← $ᵗ (KR → Chal)}[(roundM σ M prover pk msg B KR d T g).1 = true]
        ∂𝒟[$ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))]
      ≤ ∫⁻ T, ((Q + 1 : ℝ≥0∞) * (((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card Chal) +
          (1 - ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card Chal) *
            Pr{let z ← samplingGame (roundM σ M prover pk msg B KR d T) k}[z.1 = k])
        ∂𝒟[$ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))] := by
        refine lintegral_mono fun T => (samplingGame_success _ hk).trans ?_
        gcongr
        exact hitMass_round_le σ M prover pk msg B KR d hq Q hQ T
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ Measurable.of_discrete]

/-- The finder's expected number of complete prover runs for a prover making at most `Q`
random-oracle queries. -/
theorem reprogramFinder_expectedCalls_le [DecidableEq Chal] {k : ℕ} (hk : 1 ≤ k)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M) (Q : ℕ)
    (hQ : nmaHashQueryBound (M := M) (oa := prover pk msg) Q) :
    Rewinding.expectedCalls (reprogramFinder σ M k prover msg pk) ≤
      ((k + Q * (k - 1) : ℕ) : ℝ≥0∞) := by
  classical
  let : Fintype Chal := Fintype.ofFinite Chal
  obtain ⟨B, KR, hB, hq⟩ := exists_keys σ M prover pk msg
  let d : KR := ⟨_, mem_keys_evalOn σ M B KR prover pk msg hq (fun _ => 0)
    (fun _ => Classical.arbitrary Chal) (fun _ => 0)⟩
  let : SampleableType ((p : boxKeys B) → Fin (p.1.1 + 1)) := SampleableType.piOfFintype _
  let : MeasurableSpace ((p : boxKeys B) → Fin (p.1.1 + 1)) := ⊤
  have hfind := finder_eager σ M k prover msg pk B KR hB hq (fun z => (pure z.2 : ProbComp ℕ))
  have hgame := eagerFinder_eq_game σ M hk prover pk msg B KR d hq
  calc Rewinding.expectedCalls (reprogramFinder σ M k prover msg pk)
      = Rewinding.expectedCalls (do
          let T ← $ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))
          let g ← $ᵗ (KR → Chal)
          eagerFinder σ M k prover msg pk (tapeTable B ∅ T) (roTable KR ∅ g)) := by
        refine expectedCalls_congr_snd ?_
        simpa only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def] using hfind
    _ = ∫⁻ T, Rewinding.expectedCalls (do
          let g ← $ᵗ (KR → Chal)
          eagerFinder σ M k prover msg pk (tapeTable B ∅ T) (roTable KR ∅ g))
          ∂𝒟[$ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))] := expectedCalls_bind _ _
    _ = ∫⁻ T, Rewinding.expectedCalls (samplingGame (roundM σ M prover pk msg B KR d T) k)
          ∂𝒟[$ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))] := by
        refine lintegral_congr fun T => expectedCalls_congr_snd ?_
        have h3 := congrArg (fun mx => Prod.snd <$> mx) (hgame T)
        simp only [map_bind, map_pure] at h3
        rw [map_bind, map_eq_bind_pure_comp (f := Prod.snd) (x := samplingGame _ k)]
        simp only [map_eq_bind_pure_comp, Function.comp_def] at h3 ⊢
        rw [h3]
    _ ≤ ∫⁻ _, (1 + ((k - 1 : ℕ) : ℝ≥0∞) * (Q + 1))
          ∂𝒟[$ᵗ ((p : boxKeys B) → Fin (p.1.1 + 1))] := by
        refine lintegral_mono fun T => (samplingGame_expectedCalls_le _ k).trans ?_
        gcongr
        exact hitMass_round_le σ M prover pk msg B KR d hq Q hQ T
    _ = ((k + Q * (k - 1) : ℕ) : ℝ≥0∞) := by
        rw [lintegral_const, measure_univ, mul_one]
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        push_cast
        ring

/-- Knowledge soundness of the Fiat–Shamir transform of a `k`-special-sound Σ-protocol, with
knowledge error `(Q + 1)(k − 1)/N`, in affine form. -/
theorem reprogramExtractor_success [Fintype Chal] [DecidableEq Chal] {k : ℕ} (hk : 1 ≤ k)
    (ext : Stmt → Commit → List (Chal × Resp) → ProbComp Wit)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M) (Q : ℕ)
    (hss : σ.TranscriptsSpeciallySoundAt k ext pk)
    (hQ : nmaHashQueryBound (M := M) (oa := prover pk msg) Q) :
    knowledgeAcceptance σ hr M prover pk msg ≤
      (Q + 1 : ℝ≥0∞) * (((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card Chal) +
        (1 - ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card Chal) *
          Pr{let z ← reprogramExtractor σ M k ext prover msg pk}[z.1.any (rel pk) = true] := by
  refine (reprogramFinder_success σ hr M hk prover pk msg Q hQ).trans ?_
  gcongr
  let : MeasurableSpace (Option (Commit × List (Chal × Resp)) × ℕ) := ⊤
  have h1 := prEvent_bind_eq_lintegral_of_discrete (reprogramFinder σ M k prover msg pk) pure
    (fun z => z.1.isSome = true)
  simp only [bind_pure] at h1
  rw [h1, reprogramExtractor, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete
    fun z hz => ?_)
  rcases z with ⟨_ | ⟨a, T⟩, n⟩
  · simp
  · have hsound := reprogramFinder_sound σ M hk prover msg pk _ hz a T rfl
    have hall : ∀ w ∈ support (ext pk a T), rel pk w = true :=
      hss a T hsound.1 hsound.2.1 hsound.2.2
    have h2 : Pr{let y ← (ext pk a T >>= fun w => (pure (some w, n) : ProbComp _))}[
        y.1.any (rel pk) = true] = 1 := by
      rw [bind_pure_comp, prEvent_map,
        prEvent_congr_of_support _ _ (fun _ => True) fun w hw => by simp [hall w hw]]
      simp
    simp only [prEvent_pure, Option.isSome_some, ↓reduceIte]
    simp only [h2, le_refl]

/-- The extractor's expected number of complete prover runs for a prover making at most `Q`
random-oracle queries. -/
theorem reprogramExtractor_expectedCalls_le [DecidableEq Chal] {k : ℕ} (hk : 1 ≤ k)
    (ext : Stmt → Commit → List (Chal × Resp) → ProbComp Wit)
    (prover : KnowledgeProver Stmt Commit Chal Resp M) (pk : Stmt) (msg : M) (Q : ℕ)
    (hQ : nmaHashQueryBound (M := M) (oa := prover pk msg) Q) :
    Rewinding.expectedCalls (reprogramExtractor σ M k ext prover msg pk) ≤
      ((k + Q * (k - 1) : ℕ) : ℝ≥0∞) := by
  refine (expectedCalls_bind_le_add _ _ 0 fun z _ y hy => ?_).trans ?_
  · rcases z with ⟨_ | ⟨a, T⟩, n⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact le_rfl
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨w, -, rfl⟩ := hy
      exact le_rfl
  · simpa using reprogramFinder_expectedCalls_le σ M hk prover pk msg Q hQ

end

end

end FiatShamir
