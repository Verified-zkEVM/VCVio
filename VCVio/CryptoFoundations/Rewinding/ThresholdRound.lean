/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import ToMathlib.Data.List.Count
public import VCVio.CryptoFoundations.Rewinding.Finder
public import VCVio.OracleComp.Constructions.WithoutReplacement

/-!
# Threshold extraction in one round

A threshold attempt samples its first child uniformly and stops immediately when that child
fails. After a successful first child it samples without replacement until it has enough
successful children or the challenge pool is exhausted.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Rewinding

variable {C W : Type} {m : Type → Type} [Monad m]

/-- Collect `r` successful children, sampling their challenges without replacement. The returned
list contains every successful child encountered, including when the pool is exhausted. -/
@[expose] def collectChildren (sample : (n : ℕ) → m (Fin (n + 1)))
    (child : C → m (Option W)) : ℕ → List C → m (List W)
  | 0, _ => pure []
  | _ + 1, [] => pure []
  | r + 1, c :: cs => do
      let i ← sample cs.length
      let w ← child ((c :: cs)[(i : ℕ)]'(by simpa using i.isLt))
      match w with
      | none => collectChildren sample child (r + 1) ((c :: cs).eraseIdx i)
      | some w => (w :: ·) <$> collectChildren sample child r ((c :: cs).eraseIdx i)
  termination_by _ l => l.length
  decreasing_by all_goals grind

/-- A threshold attempt aborts after an unsuccessful first child. Otherwise it collects the
remaining successful children without replacement and returns them only when all are found. -/
@[expose] def thresholdChildren (sample : (n : ℕ) → m (Fin (n + 1)))
    (child : C → m (Option W)) (k : ℕ) (pool : List C) : m (Option (List W)) := do
  match k, pool with
  | 0, _ => pure (some [])
  | _ + 1, [] => pure none
  | r + 1, c :: cs =>
      let i ← sample cs.length
      let w ← child ((c :: cs)[(i : ℕ)]'(by simpa using i.isLt))
      match w with
      | none => pure none
      | some w =>
          let ws ← collectChildren sample child r ((c :: cs).eraseIdx i)
          pure (if ws.length = r then some (w :: ws) else none)

/-- A Boolean oracle child returns its challenge exactly when the oracle accepts it. -/
@[expose] def acceptanceChild (c : C) :
    OracleComp (unifSpec + rerunSpec C Bool) (Option C) := do
  let b ← (rerunSpec C Bool).query c
  pure (if b then some c else none)

/-- The computable one-round threshold finder, with a finite list of distinct challenges. -/
@[expose] def thresholdRound (k : ℕ) (pool : List C) :
    OracleComp (unifSpec + rerunSpec C Bool) (Option (List C)) :=
  thresholdChildren (fun n => (unifSpec.query n)) acceptanceChild k pool

@[simp] theorem collectChildren_zero (sample : (n : ℕ) → m (Fin (n + 1)))
    (child : C → m (Option W)) (pool : List C) :
    collectChildren sample child 0 pool = pure [] := by rw [collectChildren]

@[simp] theorem collectChildren_nil (sample : (n : ℕ) → m (Fin (n + 1)))
    (child : C → m (Option W)) (r : ℕ) :
    collectChildren sample child r [] = pure [] := by cases r <;> rw [collectChildren]

theorem collectChildren_cons (sample : (n : ℕ) → m (Fin (n + 1)))
    (child : C → m (Option W)) (r : ℕ) (c : C) (cs : List C) :
    collectChildren sample child (r + 1) (c :: cs) = (do
      let i ← sample cs.length
      let w ← child ((c :: cs)[(i : ℕ)]'(by simpa using i.isLt))
      match w with
      | none => collectChildren sample child (r + 1) ((c :: cs).eraseIdx i)
      | some w => (w :: ·) <$> collectChildren sample child r ((c :: cs).eraseIdx i)) := by
  rw [collectChildren]

/-- One step of `collectChildren`, with the child's result eliminated by `Option.elim`. -/
theorem collectChildren_cons_elim (sample : (n : ℕ) → m (Fin (n + 1)))
    (child : C → m (Option W)) (r : ℕ) (c : C) (cs : List C) :
    collectChildren sample child (r + 1) (c :: cs) = (do
      let i ← sample cs.length
      let w ← child ((c :: cs)[(i : ℕ)]'(by simpa using i.isLt))
      Option.elim w (collectChildren sample child (r + 1) ((c :: cs).eraseIdx i))
        fun w => (w :: ·) <$> collectChildren sample child r ((c :: cs).eraseIdx i)) := by
  rw [collectChildren_cons]
  congr 1
  funext i
  congr 1
  funext w
  cases w <;> rfl

/-- A map between monads that preserves `pure` and `>>=`, applied to the collected list with a map
`g` of the children's outputs, commutes with `collectChildren`: the search in the target monad uses
the images of the sampler and the children, with `g` applied to their outputs. -/
theorem collectChildren_hom_map [LawfulMonad m] {n : Type → Type} [Monad n] [LawfulMonad n]
    (φ : {α : Type} → m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    {V : Type} (g : V → W) (sample : (n : ℕ) → m (Fin (n + 1))) (child : C → m (Option V))
    (k : ℕ) : ∀ (r : ℕ) (pool : List C), pool.length = k →
      φ (List.map g <$> collectChildren sample child r pool) =
        collectChildren (fun n => φ (sample n)) (fun c => Option.map g <$> φ (child c)) r pool := by
  have hmap : ∀ {α β : Type} (h : α → β) (x : m α), φ (h <$> x) = h <$> φ x := by
    intro α β h x
    rw [map_eq_bind_pure_comp, hbind, map_eq_bind_pure_comp]
    simp only [Function.comp_def, hpure]
  induction k with
  | zero =>
      intro r pool hp
      obtain rfl := List.length_eq_zero_iff.mp hp
      simp [hpure]
  | succ k ih =>
      intro r pool hp
      cases r with
      | zero => simp [hpure]
      | succ r =>
          cases pool with
          | nil => simp at hp
          | cons c cs =>
              have hlen : ∀ i : Fin (cs.length + 1), ((c :: cs).eraseIdx i).length = k := by
                intro i
                rw [List.length_eraseIdx_of_lt (by simpa using i.isLt)]
                simp only [List.length_cons] at hp ⊢
                omega
              rw [collectChildren_cons_elim, collectChildren_cons_elim, map_bind, hbind]
              refine bind_congr fun i => ?_
              rw [map_bind, hbind, bind_map_left]
              refine bind_congr fun w => ?_
              cases w with
              | none => exact ih _ _ (hlen i)
              | some w =>
                  change φ (List.map g <$> ((w :: ·) <$> _)) = (g w :: ·) <$> _
                  rw [← ih _ _ (hlen i), ← hmap, Functor.map_map, Functor.map_map]
                  rfl

/-- A map between monads that preserves `pure` and `>>=` commutes with `collectChildren`: the
search in the target monad uses the images of the sampler and the children. -/
theorem collectChildren_hom [LawfulMonad m] {n : Type → Type} [Monad n] [LawfulMonad n]
    (φ : {α : Type} → m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    (sample : (n : ℕ) → m (Fin (n + 1))) (child : C → m (Option W)) (k : ℕ) :
    ∀ (r : ℕ) (pool : List C), pool.length = k →
      φ (collectChildren sample child r pool) =
        collectChildren (fun n => φ (sample n)) (fun c => φ (child c)) r pool := by
  intro r pool hp
  simpa using collectChildren_hom_map φ hpure hbind id sample child k r pool hp

/-- Mapping the successful children's outputs maps the collected list. -/
theorem collectChildren_map_output [LawfulMonad m] {X W' : Type}
    (sample : (n : ℕ) → m (Fin (n + 1))) (child : X → m (Option W'))
    (f : W' → W) (N : ℕ) : ∀ (r : ℕ) (pool : List X), pool.length = N →
      collectChildren sample (fun c => Option.map f <$> child c) r pool =
        List.map f <$> collectChildren sample child r pool := fun r pool hp =>
  (collectChildren_hom_map (n := m) (fun x => x) (fun _ => rfl) (fun _ _ => rfl) f sample child N
    r pool hp).symm

section Support

variable {ι : Type} {spec : OracleSpec ι}

/-- At most the requested number of successful children is returned. -/
theorem length_collectChildren_le
    (sample : (n : ℕ) → OracleComp spec (Fin (n + 1)))
    (child : C → OracleComp spec (Option W)) (n : ℕ) :
    ∀ (r : ℕ) (pool : List C), pool.length = n →
      ∀ ws ∈ support (collectChildren sample child r pool), ws.length ≤ r := by
  induction n with
  | zero =>
      intro r pool hp ws hw
      obtain rfl := List.length_eq_zero_iff.mp hp
      simp only [collectChildren_nil, support_pure, Set.mem_singleton_iff] at hw
      subst ws
      exact Nat.zero_le _
  | succ n ih =>
      intro r pool hp ws hw
      cases r with
      | zero => simpa using hw
      | succ r =>
          cases pool with
          | nil => simp at hp
          | cons c cs =>
              simp only [collectChildren_cons, mem_support_bind_iff] at hw
              obtain ⟨i, -, w, -, hw⟩ := hw
              have hi : (i : ℕ) < (c :: cs).length := by simpa using i.isLt
              have hlen : ((c :: cs).eraseIdx i).length = n := by
                rw [List.length_eraseIdx_of_lt hi]; omega
              cases w with
              | none => exact ih _ _ hlen ws hw
              | some w =>
                  rw [support_map] at hw
                  obtain ⟨tail, ht, rfl⟩ := hw
                  simp only [List.length_cons]
                  exact Nat.succ_le_succ (ih _ _ hlen tail ht)

/-- A successful threshold attempt returns exactly the requested number of children. -/
theorem length_of_mem_support_thresholdChildren
    (sample : (n : ℕ) → OracleComp spec (Fin (n + 1)))
    (child : C → OracleComp spec (Option W)) (k : ℕ) (pool : List C)
    (ws : List W) (hw : some ws ∈ support (thresholdChildren sample child k pool)) :
    ws.length = k := by
  cases k with
  | zero => simpa [thresholdChildren] using hw
  | succ r =>
      cases pool with
      | nil => simp [thresholdChildren] at hw
      | cons c cs =>
          simp only [thresholdChildren, mem_support_bind_iff] at hw
          obtain ⟨i, -, w, -, hw⟩ := hw
          cases w with
          | none => simp at hw
          | some w => grind

/-- Soundness of `collectChildren` in a state monad over `OracleComp`: distinct challenges give
distinct keys, and every returned witness satisfies the child's soundness predicate. -/
theorem sound_collectChildren_run {S X : Type}
    (sample : (n : ℕ) → StateT S (OracleComp spec) (Fin (n + 1)))
    (child : X → StateT S (OracleComp spec) (Option W)) (key : W → X) (P : W → Prop)
    (hchild : ∀ c s w s', (some w, s') ∈ support ((child c).run s) → key w = c ∧ P w)
    (n : ℕ) : ∀ (r : ℕ) (pool : List X), pool.length = n → pool.Nodup →
      ∀ s ws s', (ws, s') ∈ support ((collectChildren sample child r pool).run s) →
        (ws.map key).Nodup ∧ ∀ w ∈ ws, key w ∈ pool ∧ P w := by
  induction n with
  | zero =>
      intro r pool hp hn s ws s' hw
      obtain rfl := List.length_eq_zero_iff.mp hp
      simp only [collectChildren_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hw
      obtain ⟨rfl, -⟩ := hw
      simp
  | succ n ih =>
      intro r pool hp hn s ws s' hw
      cases r with
      | zero =>
          simp only [collectChildren_zero, StateT.run_pure, support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq] at hw
          obtain ⟨rfl, -⟩ := hw
          simp
      | succ r =>
          cases pool with
          | nil => simp at hp
          | cons c cs =>
              rw [collectChildren_cons_elim, StateT.run_bind, mem_support_bind_iff] at hw
              obtain ⟨⟨i, s₁⟩, -, hw⟩ := hw
              rw [StateT.run_bind, mem_support_bind_iff] at hw
              obtain ⟨⟨w, s₂⟩, hc, hw⟩ := hw
              have hi : (i : ℕ) < (c :: cs).length := by simpa using i.isLt
              have hlen : ((c :: cs).eraseIdx i).length = n := by
                rw [List.length_eraseIdx_of_lt hi]
                simp only [List.length_cons] at hp ⊢
                omega
              cases w with
              | none =>
                  obtain ⟨hnd, hmem⟩ := ih _ _ hlen (hn.eraseIdx i) _ ws s' hw
                  exact ⟨hnd, fun w hw => ⟨List.mem_of_mem_eraseIdx (hmem w hw).1,
                    (hmem w hw).2⟩⟩
              | some w =>
                  simp only [Option.elim, StateT.run_map, support_map, Set.mem_image] at hw
                  obtain ⟨⟨tail, s₃⟩, ht, htail⟩ := hw
                  simp only [Prod.mk.injEq] at htail
                  obtain ⟨rfl, -⟩ := htail
                  obtain ⟨hnd, hmem⟩ := ih _ _ hlen (hn.eraseIdx i) _ tail s₃ ht
                  obtain ⟨hkey, hP⟩ := hchild _ _ _ _ hc
                  constructor
                  · simp only [List.map_cons, List.nodup_cons]
                    refine ⟨?_, hnd⟩
                    intro hm
                    obtain ⟨v, hv, heq⟩ := List.mem_map.mp hm
                    have hh := (hmem v hv).1
                    rw [heq, hkey] at hh
                    exact List.getElem_notMem_eraseIdx hn hi hh
                  · intro v hv
                    rcases List.mem_cons.mp hv with rfl | hv
                    · exact ⟨hkey ▸ List.getElem_mem hi, hP⟩
                    · exact ⟨List.mem_of_mem_eraseIdx (hmem v hv).1, (hmem v hv).2⟩

/-- Distinct challenges give distinct keys, and every returned witness satisfies the child's
soundness predicate. -/
theorem sound_collectChildren
    (sample : (n : ℕ) → OracleComp spec (Fin (n + 1)))
    (child : C → OracleComp spec (Option W)) (key : W → C) (P : W → Prop)
    (hchild : ∀ c w, some w ∈ support (child c) → key w = c ∧ P w) (n : ℕ) :
    ∀ (r : ℕ) (pool : List C), pool.length = n → pool.Nodup →
      ∀ ws ∈ support (collectChildren sample child r pool),
        (ws.map key).Nodup ∧ ∀ w ∈ ws, key w ∈ pool ∧ P w := by
  intro r pool hp hn ws hw
  have hlift := collectChildren_hom (n := StateT Unit (OracleComp spec))
    (fun x => StateT.lift x) (fun a => by ext; simp)
    (fun x g => by ext; simp) sample child n r pool hp
  refine sound_collectChildren_run (S := Unit) (fun n => StateT.lift (sample n))
    (fun c => StateT.lift (child c)) key P (fun c s w s' hc => hchild c w ?_)
    n r pool hp hn () ws () ?_
  · simp only [StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff, Prod.mk.injEq] at hc
    obtain ⟨a, ha, rfl, -⟩ := hc
    exact ha
  · rw [← hlift]
    simp only [StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff]
    exact ⟨ws, hw, rfl⟩

/-- Every successful threshold attempt has distinct challenge keys and sound child witnesses. -/
theorem sound_thresholdChildren
    (sample : (n : ℕ) → OracleComp spec (Fin (n + 1)))
    (child : C → OracleComp spec (Option W)) (key : W → C) (P : W → Prop)
    (hchild : ∀ c w, some w ∈ support (child c) → key w = c ∧ P w)
    (k : ℕ) (pool : List C) (hn : pool.Nodup)
    (ws : List W) (hw : some ws ∈ support (thresholdChildren sample child k pool)) :
    (ws.map key).Nodup ∧ ∀ w ∈ ws, key w ∈ pool ∧ P w := by
  cases k with
  | zero =>
      simp only [thresholdChildren, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hw
      subst ws
      simp
  | succ r =>
      cases pool with
      | nil => simp [thresholdChildren] at hw
      | cons c cs =>
          simp only [thresholdChildren, mem_support_bind_iff] at hw
          obtain ⟨i, -, w, hc, hw⟩ := hw
          cases w with
          | none => simp at hw
          | some w =>
              dsimp only at hw
              rw [mem_support_bind_iff] at hw
              obtain ⟨tail, ht, hw⟩ := hw
              split at hw
              next h =>
                simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hw
                subst ws
                have hi : (i : ℕ) < (c :: cs).length := by simpa using i.isLt
                obtain ⟨hnd, hmem⟩ := sound_collectChildren sample child key P hchild
                  _ r _ rfl (hn.eraseIdx i) tail ht
                obtain ⟨hkey, hP⟩ := hchild _ _ hc
                constructor
                · simp only [List.map_cons, List.nodup_cons]
                  refine ⟨?_, hnd⟩
                  intro hm
                  obtain ⟨v, hv, heq⟩ := List.mem_map.mp hm
                  have hh := (hmem v hv).1
                  rw [heq, hkey] at hh
                  exact List.getElem_notMem_eraseIdx hn hi hh
                · intro v hv
                  rcases List.mem_cons.mp hv with rfl | hv
                  · exact ⟨hkey ▸ List.getElem_mem hi, hP⟩
                  · exact ⟨List.mem_of_mem_eraseIdx (hmem v hv).1, (hmem v hv).2⟩
              next h => simp at hw

end Support

/-- A search whose children deterministically return `out c` and add `cost c` to a counter draws
without replacement until it has kept `r` children or exhausted the pool. It keeps the outputs of
the children drawn, and adds their costs. -/
theorem collectChildren_run_eq_drawUntil {X : Type}
    (sample : (n : ℕ) → StateT ℕ ProbComp (Fin (n + 1)))
    (hsample : ∀ n s, (sample n).run s = (fun i => (i, s)) <$> ProbComp.uniformFin n)
    (child : X → StateT ℕ ProbComp (Option W)) (out : X → Option W) (cost : X → ℕ)
    (hchild : ∀ c s, (child c).run s = pure (out c, s + cost c)) (k : ℕ) :
    ∀ (r : ℕ) (pool : List X), pool.length = k → ∀ count : ℕ,
      (collectChildren sample child r pool).run count =
        (fun d => (d.filterMap out, count + (d.map cost).sum)) <$>
          ProbComp.drawUntil (fun c => (out c).isSome) r pool := by
  induction k with
  | zero =>
      intro r pool hp count
      obtain rfl := List.length_eq_zero_iff.mp hp
      simp
  | succ k ih =>
      intro r pool hp count
      cases r with
      | zero => simp
      | succ r =>
          cases pool with
          | nil => simp at hp
          | cons c cs =>
              rw [collectChildren_cons, ProbComp.drawUntil_cons]
              simp only [StateT.run_bind, hsample, bind_map_left, map_bind]
              refine bind_congr fun i => ?_
              have hlen : ((c :: cs).eraseIdx i).length = k := by
                rw [List.length_eraseIdx_of_lt (by simpa using i.isLt)]
                simp only [List.length_cons] at hp ⊢
                omega
              rw [hchild, pure_bind]
              cases hout : out (c :: cs)[(i : ℕ)] with
              | none =>
                  simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
                  rw [ih _ _ hlen, Functor.map_map]
                  congr 1
                  funext d
                  simp [hout, Nat.add_assoc]
              | some w =>
                  simp only [Option.isSome_some, ite_true]
                  rw [StateT.run_map, ih _ _ hlen, Functor.map_map, Functor.map_map]
                  congr 1
                  funext d
                  simp [hout, Nat.add_assoc]

/-- Against a fixed Boolean table, collecting children returns exactly the accepting draws,
and its run counter is the number of draws made, including rejected draws. -/
theorem collectChildren_counted (f : C → Bool) (n : ℕ) :
    ∀ (r : ℕ) (pool : List C), pool.length = n → ∀ count : ℕ,
    (simulateQ (coins (S := ℕ) + counted f)
      (collectChildren (fun n => (unifSpec.query n)) acceptanceChild r pool)).run count =
      (fun d => (d.filter f, count + d.length)) <$> ProbComp.drawUntil f r pool := by
  intro r pool hp count
  rw [collectChildren_hom (fun x => simulateQ (coins (S := ℕ) + counted f) x)
    (fun a => simulateQ_pure _ a) (fun x g => simulateQ_bind _ x g) _ _ n r pool hp,
    collectChildren_run_eq_drawUntil _ (fun n s => ?_) _ (fun c => if f c then some c else none)
      (fun _ => 1) (fun c s => ?_) n r pool hp count]
  · have hf : (fun c => (if f c then some c else none).isSome) = f := by
      funext c
      cases f c <;> rfl
    rw [hf]
    congr 1
    funext d
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, Prod.mk.injEq,
      and_true]
    induction d with
    | nil => rfl
    | cons x xs ih => cases hx : f x <;> simp [hx, ih]
  · simp only [QueryImpl.simulateQ_add_liftM_query_left, coins, QueryImpl.liftTarget_apply_run,
      QueryImpl.ofLift_apply, ProbComp.uniformFin]
  · simp only [acceptanceChild, simulateQ_bind, simulateQ_pure,
      QueryImpl.simulateQ_add_liftM_query_right, counted_apply, StateT.run_bind,
      StateT.run_pure, StateT.run_modify, pure_bind]

/-- The counted law of a positive threshold attempt on a nonempty challenge pool. -/
theorem thresholdRound_counted (f : C → Bool) (r : ℕ) (c : C) (cs : List C)
    (count : ℕ) :
    (simulateQ (coins (S := ℕ) + counted f) (thresholdRound (r + 1) (c :: cs))).run count =
      (do
        let i ← ProbComp.uniformFin cs.length
        let y := (c :: cs)[(i : ℕ)]'(by simpa using i.isLt)
        if f y then
          (fun d : List C => (if (d.filter f).length = r then some (y :: d.filter f) else none,
            count + 1 + d.length)) <$>
              ProbComp.drawUntil f r ((c :: cs).eraseIdx i)
        else pure (none, count + 1)) := by
  have hcol := collectChildren_counted f
  simp only [coins] at hcol
  simp only [thresholdRound, thresholdChildren, simulateQ_bind, StateT.run_bind,
    QueryImpl.simulateQ_add_liftM_query_left, coins, QueryImpl.liftTarget_apply_run,
    QueryImpl.ofLift_apply, bind_map_left, acceptanceChild, simulateQ_pure,
    QueryImpl.simulateQ_add_liftM_query_right, counted_apply, StateT.run_modify,
    StateT.run_pure, pure_bind]
  congr 1
  funext i
  cases hacc : f ((c :: cs)[(i : ℕ)]) with
  | false => simp
  | true =>
      simp only [ite_true, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
      rw [hcol _ _ _ rfl]
      simp only [bind_pure_comp, Functor.map_map]

private theorem sum_acceptIndicators (f : C → Bool) (pool : List C) :
    (∑ i : Fin pool.length, if f pool[(i : ℕ)] then (1 : ℝ≥0∞) else 0) = pool.countP f := by
  exact_mod_cast List.countP_eq_sum_fin_ite pool f

/-- The acceptance probability of one uniform challenge in a nonempty pool. -/
theorem prEvent_uniformPool (f : C → Bool) (c : C) (cs : List C) :
    Pr{let i ← ProbComp.uniformFin cs.length}[f (c :: cs)[(i : ℕ)] = true] =
      ((c :: cs).countP f : ℝ≥0∞) / (cs.length + 1) := by
  rw [prEvent_eq_evalDist_of_discrete]
  rw [← MeasureTheory.lintegral_indicator_one
    (s := {i : Fin (cs.length + 1) | f (c :: cs)[(i : ℕ)] = true}) (by measurability)]
  rw [ProbComp.lintegral_evalDist_uniformFin]
  congr 1
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  convert sum_acceptIndicators f (c :: cs) using 1

/-- Without-replacement collection reaches its target precisely when enough accepting
challenges occur in the pool. -/
theorem prEvent_drawUntil_enough (f : C → Bool) (r : ℕ) (pool : List C) :
    Pr{let d ← ProbComp.drawUntil f r pool}[(d.filter f).length = r] =
      if r ≤ pool.countP f then 1 else 0 := by
  calc
    _ = Pr{let _ ← ProbComp.drawUntil f r pool}[r ≤ pool.countP f] := by
      apply prEvent_congr_of_support
      intro d hd
      have hc := ProbComp.countP_of_mem_support_drawUntil f pool.length r pool rfl d hd
      rw [← List.countP_eq_length_filter]
      omega
    _ = _ := by by_cases h : r ≤ pool.countP f <;> simp [h]

/-- Exact success probability of a one-round threshold attempt. -/
theorem prEvent_thresholdRound (f : C → Bool) (r : ℕ) (c : C) (cs : List C) :
    Pr{let z ← (simulateQ (coins (S := ℕ) + counted f)
      (thresholdRound (r + 1) (c :: cs))).run 0}[z.1.isSome] =
      if r + 1 ≤ (c :: cs).countP f then
        ((c :: cs).countP f : ℝ≥0∞) / (cs.length + 1) else 0 := by
  rw [thresholdRound_counted]
  have hh :
      Pr{let z ← (do
        let i ← ProbComp.uniformFin cs.length
        let y := (c :: cs)[(i : ℕ)]'(by simpa using i.isLt)
        if f y then
          (fun d : List C => (if (d.filter f).length = r then some (y :: d.filter f) else none,
            0 + 1 + d.length)) <$>
              ProbComp.drawUntil f r ((c :: cs).eraseIdx i)
        else pure (none, 0 + 1))}[z.1.isSome] =
      Pr{let i ← ProbComp.uniformFin cs.length}[
        f (c :: cs)[(i : ℕ)] = true ∧ r + 1 ≤ (c :: cs).countP f] := by
    apply prEvent_bind_congr _ _ (fun i => pure i)
    intro i
    have hi : (i : ℕ) < (c :: cs).length := by simpa using i.isLt
    cases hacc : f (c :: cs)[(i : ℕ)] with
    | false => simp [hacc]
    | true =>
        simp only [ite_true, prEvent_map, prEvent_pure, hacc, true_and]
        have hc := List.countP_eraseIdx_of_pos hi hacc
        rw [show (Pr{let d ← ProbComp.drawUntil f r ((c :: cs).eraseIdx i)}[
          (if (d.filter f).length = r then some ((c :: cs)[(i : ℕ)] :: d.filter f)
            else none).isSome]) =
          Pr{let d ← ProbComp.drawUntil f r ((c :: cs).eraseIdx i)}[
            (d.filter f).length = r] from by
              apply prEvent_congr
              intro d
              split <;> simp_all]
        rw [prEvent_drawUntil_enough]
        congr 1
        exact propext (by omega)
  rw [hh]
  by_cases hk : r + 1 ≤ (c :: cs).countP f
  · simpa only [hk, and_true, ite_true] using prEvent_uniformPool f c cs
  · simp [hk]

/-- The expected count of a column search charged one evaluation for its first entry and one for
each draw. -/
theorem expectedCalls_drawUntil {B : Type} (out : List C → B)
    (f : C → Bool) (r : ℕ) (pool : List C) :
    expectedCalls ((fun d => (out d, 1 + d.length)) <$> ProbComp.drawUntil f r pool) =
      NegHypergeom.expectedDraws pool.length (pool.countP f) r + 1 := by
  rw [expectedCalls, AddWriterT.expectedCostNat, AddWriterT.expectedCost,
    AddWriterT.costs_def]
  simp only [WriterT.run_mk, Functor.map_map]
  have h := ProbComp.lintegral_evalDist_length_cons_map ()
    ((fun d => d.map (fun _ => ())) <$> ProbComp.drawUntil f r pool)
  simp only [Functor.map_map, List.length_map, List.length_cons] at h
  simp only [toAdd_ofAdd, Nat.add_comm 1]
  rw [h]
  simpa only [Functor.map_map, List.length_map] using
    congrArg (· + 1) (ProbComp.lintegral_evalDist_length_drawUntil f pool.length r pool rfl)

/-- A one-round threshold attempt succeeds with probability at least the acceptance rate minus
`(k - 1)/N`. The estimate holds for every Boolean oracle table. -/
theorem thresholdRound_success (f : C → Bool) (r : ℕ) (c : C) (cs : List C) :
    ((c :: cs).countP f : ℝ≥0∞) / (cs.length + 1) -
        (r : ℝ≥0∞) / (cs.length + 1) ≤
      Pr{let z ← (simulateQ (coins (S := ℕ) + counted f)
        (thresholdRound (r + 1) (c :: cs))).run 0}[z.1.isSome] := by
  rw [prEvent_thresholdRound]
  split
  · exact tsub_le_self
  next h =>
    have hm : (c :: cs).countP f ≤ r := by omega
    have hle : ((c :: cs).countP f : ℝ≥0∞) / (cs.length + 1) ≤
        (r : ℝ≥0∞) / (cs.length + 1) := by gcongr
    rw [tsub_eq_zero_of_le hle]

/-- The unconditional expected number of calls in one threshold attempt, including unsuccessful
attempts, is at most the requested threshold. -/
theorem expectedCalls_thresholdRound (f : C → Bool) (r : ℕ) (c : C) (cs : List C) :
    expectedCalls ((simulateQ (coins (S := ℕ) + counted f)
      (thresholdRound (r + 1) (c :: cs))).run 0) ≤ r + 1 := by
  rw [thresholdRound_counted, expectedCalls_bind]
  let M := (c :: cs).countP f
  let E := NegHypergeom.expectedDraws cs.length (M - 1) r
  have hstep : ∀ i : Fin (cs.length + 1),
      expectedCalls (if f (c :: cs)[(i : ℕ)] then
          (fun d : List C =>
            (if (d.filter f).length = r then some ((c :: cs)[(i : ℕ)] :: d.filter f)
              else none, 0 + 1 + d.length)) <$>
                ProbComp.drawUntil f r ((c :: cs).eraseIdx i)
        else pure (none, 0 + 1)) =
        1 + if f (c :: cs)[(i : ℕ)] then E else 0 := by
    intro i
    have hi : (i : ℕ) < (c :: cs).length := by simpa using i.isLt
    by_cases hacc : f (c :: cs)[(i : ℕ)] = true
    · simp only [hacc, ite_true, zero_add]
      rw [expectedCalls_drawUntil]
      have hlen : ((c :: cs).eraseIdx i).length = cs.length := by
        rw [List.length_eraseIdx_of_lt hi]; simp
      have hcount : ((c :: cs).eraseIdx i).countP f = M - 1 := by
        have hc := List.countP_eraseIdx_of_pos hi hacc
        dsimp only [M]
        omega
      rw [hlen, hcount]
      exact add_comm _ _
    · simp only [hacc]
      rw [expectedCalls, AddWriterT.expectedCostNat, AddWriterT.expectedCost,
        AddWriterT.costs_def]
      simp
  simp only [hstep]
  rw [ProbComp.lintegral_evalDist_uniformFin]
  have hsum : (∑ i : Fin (cs.length + 1),
      if f (c :: cs)[(i : ℕ)] then E else 0) = (M : ℝ≥0∞) * E := by
    calc
      _ = ∑ i : Fin (cs.length + 1),
          (if f (c :: cs)[(i : ℕ)] then (1 : ℝ≥0∞) else 0) * E :=
        Finset.sum_congr rfl fun _ _ => by split <;> simp
      _ = (∑ i : Fin (cs.length + 1),
          if f (c :: cs)[(i : ℕ)] then (1 : ℝ≥0∞) else 0) * E :=
        (Finset.sum_mul ..).symm
      _ = _ := by
        convert congrArg (· * E) (sum_acceptIndicators f (c :: cs)) using 1
  rw [Finset.sum_add_distrib, hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hN0 : (cs.length : ℝ≥0∞) + 1 ≠ 0 := by positivity
  have hNtop : (cs.length : ℝ≥0∞) + 1 ≠ ⊤ := by finiteness
  simp only [Nat.cast_add, Nat.cast_one]
  rw [ENNReal.add_div, ENNReal.div_self hN0 hNtop, add_comm (r : ℝ≥0∞) 1]
  apply add_le_add_right
  by_cases hM : M = 0
  · simp [hM]
  · have hM0 : 0 < M := Nat.pos_of_ne_zero hM
    have hMle : M ≤ cs.length + 1 := by
      simpa [M] using (List.countP_le_length (p := f) (l := c :: cs))
    have hE : E ≤ (r : ℝ≥0∞) * (cs.length + 1) / M := by
      have h := NegHypergeom.expectedDraws_resample_le (N := cs.length + 1)
        (l := M) (r := r) hM0 hMle
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, E] using h
    calc
      (M : ℝ≥0∞) * E / (cs.length + 1) ≤
          (M : ℝ≥0∞) * ((r : ℝ≥0∞) * (cs.length + 1) / M) / (cs.length + 1) := by gcongr
      _ = r := by
        have hM0' : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM
        have hMtop : (M : ℝ≥0∞) ≠ ⊤ := by finiteness
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc
          _ = (r : ℝ≥0∞) * ((M : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹) *
              (((cs.length : ℝ≥0∞) + 1) * ((cs.length : ℝ≥0∞) + 1)⁻¹) := by ring
          _ = r := by rw [ENNReal.mul_inv_cancel hM0' hMtop,
            ENNReal.mul_inv_cancel hN0 hNtop, mul_one, mul_one]

/-- The strengthened one-round success estimate keeps the multiplicative factor needed when
threshold attempts are nested over several rounds. -/
theorem thresholdRound_success_scaled (f : C → Bool) (r : ℕ) (c : C) (cs : List C) :
    ((c :: cs).countP f : ℝ≥0∞) / (cs.length + 1) -
        (r : ℝ≥0∞) / (cs.length + 1) ≤
      (1 - (r : ℝ≥0∞) / (cs.length + 1)) *
        Pr{let z ← (simulateQ (coins (S := ℕ) + counted f)
          (thresholdRound (r + 1) (c :: cs))).run 0}[z.1.isSome] := by
  rw [prEvent_thresholdRound]
  split
  next hk =>
    let ε : ℝ≥0∞ := ((c :: cs).countP f : ℝ≥0∞) / (cs.length + 1)
    let a : ℝ≥0∞ := (r : ℝ≥0∞) / (cs.length + 1)
    have hN : (cs.length : ℝ≥0∞) + 1 ≠ 0 := by positivity
    have hNt : (cs.length : ℝ≥0∞) + 1 ≠ ⊤ := by finiteness
    have hcl := List.countP_le_length (p := f) (l := c :: cs)
    simp only [List.length_cons] at hcl
    have hε : ε ≤ 1 := by
      calc
        ε ≤ ((cs.length : ℝ≥0∞) + 1) / (cs.length + 1) := by
          dsimp only [ε]
          gcongr
          exact_mod_cast hcl
        _ = 1 := ENNReal.div_self hN hNt
    have ha : a ≤ 1 := by
      calc
        a ≤ ((cs.length : ℝ≥0∞) + 1) / (cs.length + 1) := by
          dsimp only [a]
          gcongr
          exact_mod_cast (show r ≤ cs.length + 1 from by omega)
        _ = 1 := ENNReal.div_self hN hNt
    apply tsub_le_iff_right.mpr
    change ε ≤ (1 - a) * ε + a
    calc
      ε = ε * ((1 - a) + a) := by rw [tsub_add_cancel_of_le ha, mul_one]
      _ = (1 - a) * ε + ε * a := by ring
      _ ≤ (1 - a) * ε + a :=
        add_le_add le_rfl ((mul_le_mul' hε (le_refl a)).trans_eq (one_mul a))
  next hk =>
    have hm : (c :: cs).countP f ≤ r := by omega
    have hle : ((c :: cs).countP f : ℝ≥0∞) / (cs.length + 1) ≤
        (r : ℝ≥0∞) / (cs.length + 1) := by gcongr
    rw [tsub_eq_zero_of_le hle, mul_zero]

end Rewinding
