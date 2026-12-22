/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.Reductions
public import VCVio.OracleComp.QueryTracking.SubSpec

/-!
# Query budget of the OW-PCVA reduction for the U-transform

`owPcaReduction` makes one coin-oracle query and one plaintext-checking query per hash query of the
IND-CCA adversary and no validity queries, so its OW-PCVA budget is `(qH₁ + qH₂, qH₁ + qH₂, 0)`.
-/

public section

open OracleComp OracleSpec ENNReal
open KEMScheme PRFScheme

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

omit [DecidableEq M] [SampleableType M] [SampleableType R] in
/-- A probabilistic computation lifted into the OW-PCVA oracle monad makes no query to any oracle
except uniform sampling, so every predicate false on uniform indices has bound `0`. -/
theorem isQueryBoundP_liftM_prob {α : Type} (p : (OwSpec (pke := pke)).Domain → Prop)
    [DecidablePred p] (hp : ∀ n, ¬ p (.inl (.inl n))) (oa : ProbComp α) :
    IsQueryBoundP (liftM oa : OracleComp (OwSpec (pke := pke)) α) p 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind n k ih =>
    simp only [liftM_bind]
    exact isQueryBoundP_bind_zero _ _
      ((isQueryBoundP_query_iff (spec := OwSpec (pke := pke)) _ (.inl (.inl n)) 0).2
        fun h => absurd h (hp n)) ih

open scoped Classical in
/-- Bounds of a logged-state computation: at most `n` coin queries, no plaintext-checking or
validity queries, and the logged message list grows by at most `k`. -/
@[expose]
def LogBound {α : Type} (x : StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) α)
    (n k : ℕ) : Prop :=
  ∀ s : OwState M C K,
    IsQueryBoundP (x.run s) (fun t => t matches .inl (.inr _)) n ∧
    IsQueryBoundP (x.run s) (fun t => t matches .inr _) 0 ∧
    ∀ z ∈ support (x.run s), z.2.2.length ≤ s.2.length + k

open scoped Classical in
omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem LogBound.pure' {α : Type} (a : α) (n : ℕ) :
    LogBound (pure a : StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) α) n n := by
  intro s
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · intro z hz
    simp only [StateT.run_pure, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp

open scoped Classical in
omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem LogBound.bind {α β : Type}
    {x : StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) α}
    {f : α → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) β}
    {n m k j : ℕ} (hx : LogBound x n k) (hf : ∀ a, LogBound (f a) m j) :
    LogBound (x >>= f) (n + m) (k + j) := by
  intro s
  obtain ⟨h1, h2, h3⟩ := hx s
  refine ⟨?_, ?_, ?_⟩
  · rw [StateT.run_bind]
    exact isQueryBoundP_bind h1 fun p _ => ((hf p.1) p.2).1
  · rw [StateT.run_bind]
    exact isQueryBoundP_bind h2 fun p _ => ((hf p.1) p.2).2.1
  · intro z hz
    rw [StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    have h4 := ((hf p.1) p.2).2.2 z hz
    have h5 := h3 p hp
    omega

open scoped Classical in
omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem LogBound.mono {α : Type}
    {x : StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) α}
    {n k n' k' : ℕ} (hx : LogBound x n k) (hn : n ≤ n') (hk : k ≤ k') :
    LogBound x n' k' := by
  intro s
  obtain ⟨h1, h2, h3⟩ := hx s
  refine ⟨h1.mono hn, h2, ?_⟩
  intro z hz
  have := h3 z hz
  omega


open scoped Classical in
omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem LogBound.lazyLog (x : StateT (C →ₒ K).QueryCache ProbComp K) :
    LogBound (FujisakiOkamoto.UTransformSecurity.lazyLog pke x) 0 0 := by
  intro s
  have hrun : (FujisakiOkamoto.UTransformSecurity.lazyLog pke x).run s =
      (fun r => (r.1, (r.2, s.2))) <$>
        (liftM (x.run s.1) : OracleComp (OwSpec (pke := pke)) (K × (C →ₒ K).QueryCache)) := rfl
  rw [hrun]
  refine ⟨?_, ?_, ?_⟩
  · rw [isQueryBoundP_map_iff]
    exact isQueryBoundP_liftM_prob _ (fun n h => by simp at h) _
  · rw [isQueryBoundP_map_iff]
    exact isQueryBoundP_liftM_prob _ (fun n h => by simp at h) _
  · intro z hz
    rw [support_map] at hz
    obtain ⟨r, _, rfl⟩ := hz
    simp

open scoped Classical in
omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem LogBound.map {α β : Type}
    {x : StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) α}
    {n k : ℕ} (f : α → β) (hx : LogBound x n k) : LogBound (f <$> x) n k := by
  intro s
  obtain ⟨h1, h2, h3⟩ := hx s
  rw [StateT.run_map]
  refine ⟨(isQueryBoundP_map_iff _ _ _).2 h1, (isQueryBoundP_map_iff _ _ _).2 h2, ?_⟩
  intro z hz
  rw [support_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  exact h3 p hp

open scoped Classical in
omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem LogBound.logMsg (msg : M) :
    LogBound (FujisakiOkamoto.UTransformSecurity.logMsg pke msg :
      StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) Unit) 0 1 := by
  intro s
  have hrun : (FujisakiOkamoto.UTransformSecurity.logMsg pke msg).run s =
      pure ((), (s.1, s.2 ++ [msg])) := rfl
  rw [hrun]
  refine ⟨by simp, by simp, ?_⟩
  intro z hz
  simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hz
  subst hz
  simp

open scoped Classical in
omit [DecidableEq M] [SampleableType M] [SampleableType R] in
theorem coinQuery_isCoin (msg : M) :
    IsQueryBoundP (FujisakiOkamoto.UTransformSecurity.coinQuery pke msg)
      (fun t => t matches .inl (.inr _)) 1 := by
  unfold FujisakiOkamoto.UTransformSecurity.coinQuery
  exact OracleComp.IsQueryBoundP.liftComp_subSpec
    (p := fun t : (TTransform.oracleSpec M R).Domain => t matches Sum.inr _)
    (hoa := (isQueryBoundP_query_iff (spec := TTransform.oracleSpec M R)
      (p := fun t : (TTransform.oracleSpec M R).Domain => t matches Sum.inr _)
      (Sum.inr msg) 1).2 fun _ => Nat.one_pos)
    (hpq := fun t => by rcases t with _ | _ <;> simp [SubSpec.onQuery])

open scoped Classical in
omit [DecidableEq M] [SampleableType M] [SampleableType R] in
theorem coinQuery_isRej (msg : M) :
    IsQueryBoundP (FujisakiOkamoto.UTransformSecurity.coinQuery pke msg)
      (fun t => t matches .inr _) 0 := by
  unfold FujisakiOkamoto.UTransformSecurity.coinQuery
  exact OracleComp.IsQueryBoundP.liftComp_subSpec (p := fun _ => False)
    (hoa := (isQueryBoundP_query_iff (spec := TTransform.oracleSpec M R) (p := fun _ => False)
      (.inr msg) 0).2 fun h => h.elim)
    (hpq := fun t => by simp [SubSpec.onQuery])

open scoped Classical in
omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem LogBound.liftCoin (msg : M) :
    LogBound (liftM (FujisakiOkamoto.UTransformSecurity.coinQuery pke msg) :
      StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) R) 1 0 := by
  intro s
  have hrun : (liftM (FujisakiOkamoto.UTransformSecurity.coinQuery pke msg) :
      StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) R).run s =
      FujisakiOkamoto.UTransformSecurity.coinQuery pke msg >>= fun a => pure (a, s) := rfl
  rw [hrun]
  refine ⟨?_, ?_, ?_⟩
  · exact (isQueryBoundP_bind (n := 1) (m := 0) (ob := fun a => pure (a, s))
      (coinQuery_isCoin (pke := pke) msg) fun a _ => by simp).mono (by omega)
  · exact isQueryBoundP_bind_zero _ _ (coinQuery_isRej msg) fun a => by simp
  · intro z hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨a, _, hz⟩ := hz
    simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp

open scoped Classical in
omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem LogBound.liftProb {α : Type} (oa : ProbComp α) :
    LogBound (liftM oa : StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) α) 0 0 := by
  intro s
  have hrun : (liftM oa : StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) α).run s =
      (liftM oa : OracleComp (OwSpec (pke := pke)) α) >>= fun a => pure (a, s) := by
    change liftComp (liftComp (oa >>= fun a => pure (a, s)) (TTransform.oracleSpec M R)) _ = _
    simp only [liftComp_bind, liftComp_pure]
    rfl
  rw [hrun]
  refine ⟨?_, ?_, ?_⟩
  · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_prob _ (fun n h => by simp at h) oa)
      fun a => by simp
  · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_prob _ (fun n h => by simp at h) oa)
      fun a => by simp
  · intro z hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨a, _, hz⟩ := hz
    simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp

open scoped Classical in
omit [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K] in
theorem logBound_step {α β : Type}
    {x : StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) β}
    {f : β → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) α}
    {c m n : ℕ} (hx : LogBound x c c) (hf : ∀ a, LogBound (f a) m m) (hn : c + m ≤ n) :
    LogBound (x >>= f) n n :=
  (LogBound.bind hx hf).mono hn hn

open scoped Classical in
theorem simulateQ_ccaHandler_logBound {α : Type}
    (coin : M → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) R)
    (hk : M → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) K)
    (dec : C → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) (Option K))
    (hcoin : ∀ msg, LogBound (coin msg) 1 1) (hkey : ∀ msg, LogBound (hk msg) 1 1)
    (hdec : ∀ c, LogBound (dec c) 0 0) (oa : OracleComp (IND_CCA_oracleSpec (uKEM pke prf)) α) :
    ∀ n : ℕ, IsQueryBoundP oa (· matches .inl (.inr _)) n →
      LogBound (simulateQ (ccaHandler coin hk dec) oa) n n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _
    rw [simulateQ_pure]
    exact LogBound.pure' a n
  | query_bind t k ih =>
    intro n hn
    have hn' := (OracleComp.isQueryBoundP_query_bind_iff _ _ _ _).1 hn
    rw [simulateQ_query_bind]
    rcases t with (u | (msg | msg)) | c
    · exact logBound_step (m := n) (LogBound.liftProb (unifSpec.query u))
        (fun a => ih a n (by simpa using hn'.2 a)) (by omega)
    · have hpos : 0 < n := by simpa using hn'.1
      exact logBound_step (m := n - 1) (hcoin msg)
        (fun a => ih a (n - 1) (by simpa using hn'.2 a)) (by omega)
    · have hpos : 0 < n := by simpa using hn'.1
      exact logBound_step (m := n - 1) (hkey msg)
        (fun a => ih a (n - 1) (by simpa using hn'.2 a)) (by omega)
    · exact logBound_step (m := n) (hdec c) (fun a => ih a n (by simpa using hn'.2 a)) (by omega)

open scoped Classical in
theorem ccaExp_logBound
    (coin : M → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) R)
    (hk : M → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) K)
    (dec : C → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) (Option K))
    (chal : StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) (C × K))
    (hcoin : ∀ msg, LogBound (coin msg) 1 1) (hkey : ∀ msg, LogBound (hk msg) 1 1)
    (hdec : ∀ c, LogBound (dec c) 0 0) (hchal : LogBound chal 0 0)
    (pk : PK) (adv : IND_CCA_Adversary (uKEM pke prf)) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    LogBound (ccaExp (m := StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))))
      pk coin hk dec chal adv) (qH₁ + qH₂) (qH₁ + qH₂) := by
  obtain ⟨hpre, hpost⟩ := hq
  have hpostDec : ∀ cStar c : C, LogBound
      (if c = cStar then (pure none : StateT (OwState M C K) (OracleComp (OwSpec (pke := pke)))
        (Option K)) else dec c) 0 0 := by
    intro cStar c
    split_ifs
    · exact LogBound.pure' _ 0
    · exact hdec c
  unfold ccaExp
  refine logBound_step (m := qH₂)
    (simulateQ_ccaHandler_logBound coin hk dec hcoin hkey hdec _ qH₁ (hpre pk).1)
    (fun st => ?_) (by omega)
  refine logBound_step (m := qH₂) (LogBound.liftProb _) (fun b => ?_) (by omega)
  refine logBound_step (m := qH₂) hchal (fun p => ?_) (by omega)
  obtain ⟨cStar, kReal⟩ := p
  refine logBound_step (m := qH₂) (LogBound.liftProb _) (fun kRand => ?_) (by omega)
  refine logBound_step (m := 0)
    (simulateQ_ccaHandler_logBound coin hk _ hcoin hkey (hpostDec cStar) _ qH₂
      (hpost st cStar (if b then kReal else kRand)).1)
    (fun b' => LogBound.pure' _ 0) (by omega)

omit [DecidableEq M] [SampleableType M] [SampleableType R] in
theorem isQueryBoundP_findM (p : (OwSpec (pke := pke)).Domain → Prop) [DecidablePred p] {c : ℕ}
    (f : M → OracleComp (OwSpec (pke := pke)) Bool)
    (hf : ∀ msg, IsQueryBoundP (f msg) p c) (l : List M) :
    IsQueryBoundP (l.findM? f) p (c * l.length) := by
  rw [List.findM?_eq_findSomeM?]
  induction l with
  | nil =>
    rw [List.findSomeM?_nil]
    exact (show IsQueryBoundP (pure none : OracleComp (OwSpec (pke := pke)) (Option M)) p 0
      by simp).mono (Nat.zero_le _)
  | cons a l ih =>
    rw [List.findSomeM?_cons]
    refine (isQueryBoundP_bind (m := c * l.length)
      (isQueryBoundP_bind (m := 0) (hf a) fun b _ =>
        (show IsQueryBoundP (pure (if b then some a else none) :
          OracleComp (OwSpec (pke := pke)) (Option M)) p 0 by simp).mono (Nat.zero_le _))
      fun x _ => ?_).mono (by simp [List.length_cons, Nat.mul_add, Nat.add_comm])
    cases x with
    | none => exact ih
    | some b => exact (show IsQueryBoundP (pure (some b) :
        OracleComp (OwSpec (pke := pke)) (Option M)) p 0 by simp).mono (Nat.zero_le _)

open scoped Classical in
omit [DecidableEq M] [SampleableType R] in
/-- A `findM?` over a list of messages, where each query is `p`-bounded by `c`, makes at most
`c` times the list length `p`-queries, then the final uniform sample or the accepted message. -/
theorem isQueryBoundP_owTail (p : (OwSpec (pke := pke)).Domain → Prop) [DecidablePred p] {c : ℕ}
    (hpU : ∀ n, ¬ p (.inl (.inl n))) (f : M → OracleComp (OwSpec (pke := pke)) Bool)
    (hf : ∀ msg, IsQueryBoundP (f msg) p c) (l : List M) :
    IsQueryBoundP (do
      let accepted ← l.findM? f
      match accepted with
      | some msg => return msg
      | none => liftM ($ᵗ M : ProbComp M) : OracleComp (OwSpec (pke := pke)) M)
      p (c * l.length) := by
  have hfind : ∀ l : List M, IsQueryBoundP (l.findM? f) p (c * l.length) :=
    fun l => isQueryBoundP_findM p f hf l
  refine (isQueryBoundP_bind (m := 0) (hfind l) fun accepted _ => ?_).mono
    (le_of_eq (Nat.add_zero _))
  rcases accepted with _ | msg
  · exact isQueryBoundP_liftM_prob p hpU _
  · simp

/-- The body of the OW-PCVA reduction, with its coin, key, decapsulation and challenge handlers
given as parameters. It is definitionally the body of `owPcaReduction`. -/
@[expose]
noncomputable def owPcaBody (adv : IND_CCA_Adversary (uKEM pke prf)) (pk : PK) (cStar : C)
    (coin : M → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) R)
    (hk : M → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) K)
    (dec : C → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) (Option K))
    (chal : StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) (C × K)) :
    OracleComp (OwSpec pke) M := do
  let (_, s) ← (ccaExp (m := StateT (OwState M C K) (OracleComp (OwSpec pke)))
    pk coin hk dec chal adv).run ((∅ : (C →ₒ K).QueryCache), ([] : List M))
  let accepted ← s.2.findM? fun msg => (OwSpec pke).query (.inr (.inl (cStar, msg)))
  match accepted with
  | some msg => return msg
  | none => liftM ($ᵗ M : ProbComp M)

open scoped Classical in
theorem owPcaBody_bounds (adv : IND_CCA_Adversary (uKEM pke prf)) {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) (pk : PK) (cStar : C)
    {coin : M → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) R}
    {hk : M → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) K}
    {dec : C → StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) (Option K)}
    {chal : StateT (OwState M C K) (OracleComp (OwSpec (pke := pke))) (C × K)}
    (hcoin : ∀ msg, LogBound (coin msg) 1 1) (hkey : ∀ msg, LogBound (hk msg) 1 1)
    (hdec : ∀ c, LogBound (dec c) 0 0) (hchal : LogBound chal 0 0) :
    IsQueryBoundP (owPcaBody adv pk cStar coin hk dec chal) (· matches .inl (.inr _))
        (qH₁ + qH₂) ∧
    IsQueryBoundP (owPcaBody adv pk cStar coin hk dec chal) (· matches .inr (.inl _))
        (qH₁ + qH₂) ∧
    IsQueryBoundP (owPcaBody adv pk cStar coin hk dec chal) (· matches .inr (.inr _)) 0 := by
  have hX := ccaExp_logBound coin hk dec chal hcoin hkey hdec hchal pk adv hq
  obtain ⟨hA, hB, hC⟩ := hX ((∅ : (C →ₒ K).QueryCache), ([] : List M))
  unfold owPcaBody
  refine ⟨?_, ?_, ?_⟩
  · refine (isQueryBoundP_bind (m := 0) hA fun z _ => ?_).mono (le_of_eq (Nat.add_zero _))
    obtain ⟨_, s⟩ := z
    dsimp only
    refine IsQueryBoundP.of_imp
      (p' := fun t : (OwSpec (pke := pke)).Domain => t matches .inl (.inr _))
      (fun t ht => by rcases t with (n | m) | (cm | c) <;> simp_all) ?_
    exact (isQueryBoundP_owTail (fun t : (OwSpec (pke := pke)).Domain => t matches .inl (.inr _))
      (fun n h => by simp at h) _
      (fun msg => (isQueryBoundP_query_iff (spec := OwSpec (pke := pke)) _
        (.inr (.inl (cStar, msg))) 0).2 fun h => by simp at h)
      s.2).mono (show 0 * s.2.length ≤ 0 by simp)
  · refine (isQueryBoundP_bind (m := qH₁ + qH₂) ?hpco fun z hz => ?cont).mono
      (le_of_eq (Nat.zero_add _))
    · refine IsQueryBoundP.of_imp (p' := fun t => t matches .inr _)
        (fun t ht => by cases t with
          | inl a => simp at ht
          | inr x => cases x <;> simp_all) ?_
      convert hB; rfl
    · obtain ⟨_, s⟩ := z
      have hlen := hC _ hz
      dsimp only
      refine IsQueryBoundP.of_imp
        (p' := fun t : (OwSpec (pke := pke)).Domain => t matches .inr (.inl _))
        (fun t ht => by rcases t with (n | m) | (cm | c) <;> simp_all) ?_
      exact (isQueryBoundP_owTail (fun t : (OwSpec (pke := pke)).Domain => t matches .inr (.inl _))
        (fun n h => by simp at h) _
        (fun msg => (isQueryBoundP_query_iff (spec := OwSpec (pke := pke)) _
          (.inr (.inl (cStar, msg))) 1).2
          fun _ => Nat.one_pos) s.2).mono (show 1 * s.2.length ≤ qH₁ + qH₂ by simpa using hlen)
  · refine (isQueryBoundP_bind (m := 0) ?hval fun z _ => ?cv).mono
      (le_of_eq (Nat.add_zero _))
    · refine IsQueryBoundP.of_imp (p' := fun t => t matches .inr _)
        (fun t ht => by cases t with
          | inl a => simp at ht
          | inr x => cases x <;> simp_all) ?_
      convert hB; rfl
    · obtain ⟨_, s⟩ := z
      dsimp only
      refine IsQueryBoundP.of_imp
        (p' := fun t : (OwSpec (pke := pke)).Domain => t matches .inr (.inr _))
        (fun t ht => by rcases t with (n | m) | (cm | c) <;> simp_all) ?_
      exact (isQueryBoundP_owTail (fun t : (OwSpec (pke := pke)).Domain => t matches .inr (.inr _))
        (fun n h => by simp at h) _
        (fun msg => (isQueryBoundP_query_iff (spec := OwSpec (pke := pke)) _
          (.inr (.inl (cStar, msg))) 0).2 fun h => by simp at h)
      s.2).mono (show 0 * s.2.length ≤ 0 by simp)

/-- The OW-PCVA reduction uses one coin-oracle query per hash query of the IND-CCA adversary, and
one plaintext-checking query per hash query, with no validity queries. -/
theorem owPcaReduction_makesAtMostQueries {qH₁ qD₁ qH₂ qD₂ : ℕ}
    (adv : IND_CCA_Adversary (uKEM pke prf))
    (hq : IND_CCA_MakesAtMostQueries adv qH₁ qD₁ qH₂ qD₂) :
    TTransform.OW_PCVA_Adversary.MakesAtMostQueries (owPcaReduction adv)
      (qH₁ + qH₂) (qH₁ + qH₂) 0 := by
  unfold TTransform.OW_PCVA_Adversary.MakesAtMostQueries
  intro pk cStar
  refine owPcaBody_bounds adv hq pk cStar ?_ ?_ ?_ ?_
  · intro msg
    exact (LogBound.bind (LogBound.logMsg (pke := pke) msg)
      fun _ => LogBound.liftCoin (pke := pke) msg).mono (by omega) (by omega)
  · intro msg
    exact (LogBound.bind (LogBound.logMsg (pke := pke) msg) fun _ =>
      LogBound.bind (LogBound.liftCoin (pke := pke) msg) fun _ => LogBound.lazyLog _).mono
      (by omega) (by omega)
  · intro c
    exact LogBound.map _ (LogBound.lazyLog _)
  · exact LogBound.bind (LogBound.lazyLog _) fun _ => LogBound.pure' _ 0

end FujisakiOkamoto.UTransformSecurity

end
